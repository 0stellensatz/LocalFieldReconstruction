# Architecture of a topic repo

These rules govern a topic repo as a Lake package: how its modules are laid out, imported, named, and built. Two companion documents carry what is not repeated here: `./convention-documentation.md` (docstrings and citations) and `./convention-comments.md` (the prose inside a comment).

## The package

A topic repo is a standalone Lake package in a git repository with a remote, one per topic (`LocalFieldReconstruction`, the anabelian reconstruction of local fields), holding formal statements and proofs on that topic—the answers to questions, and the results of sources—with the definitions they share. Its layout:

```
<Repo>/
├── README.md            what the repo is about; layout; building; Comparator. What is stated and proved,
│                        informally and with citations, only once the targets have stabilized
├── AGENTS.md            one line pointing to docs/, for agents that read that file and no other
├── CLAUDE.md            `@AGENTS.md`: the same pointer, for Claude Code
├── LICENSE              Apache-2.0, as Mathlib uses, so anything here can be upstreamed without relicensing
├── formalization.yaml   https://github.com/mathlib-initiative/formalization.yaml
├── comparator.json      Comparator's configuration (*Comparator*)
├── .github/workflows/   CI: `build.yml` builds every module, `comparator.yml` runs Comparator (*Building*)
├── docs/                the conventions the repo is written to, this file among them
├── lakefile.toml        builds every module on its own, Challenge included
├── lean-toolchain
├── lake-manifest.json
├── <Repo>.lean          root module: imports Main and the subject modules, never Challenge
└── <Repo>/
    ├── Challenge.lean   Mathlib (+ Tau Ceti) only; every target `sorry`; no docstrings
    ├── Main.lean        the targets, proved (or still `sorry` while a draft), with their docstrings
    ├── <Subject>.lean   what Main draws on, by subject; definitions shared across questions included
    └── <Subject>/       a subject grown past one file, in modules of its own, nested as deep as it needs
```

- **`Challenge.lean`** states every target: for each question, the answer it conjectures, part by part (*Question targets*), for each source, the statements formalized, together with the definitions they are made over. It is the specification a reader checks against the literature, and the file that is reviewed line by line. It carries no docstrings: its statements are restated in `Main.lean` and the subject modules, and documented there (`./convention-documentation.md` § *In a topic repo*); Comparator compares kernel declarations, which a docstring is not part of.
- **`Main.lean`** proves the targets, drawing on the subject modules, and is checked against `Challenge.lean` by Comparator (*Comparator*).

A new repo copies `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `LICENSE`, `.gitignore`, `AGENTS.md`, and `CLAUDE.md` from an existing one, renaming the package and the library.

## Comparator

Comparator—`lake comparator`, part of Lake since Lean v4.35, which superseded the standalone https://github.com/leanprover/comparator—elaborates `Challenge.lean` and `Main.lean` in two separate environments, and checks that each target `Main.lean` proves has the same statement as in the Challenge—every constant the statement mentions, matched by its full name, being the same declaration in both—and uses no axiom beyond `propext`, `Classical.choice`, and `Quot.sound`. Its configuration is `comparator.json` at the repo's root, which `lake comparator` reads by default:

```json
{
    "challenge_module": "<Repo>.Challenge",
    "solution_module": "<Repo>.Main",
    "theorem_names": ["<Repo>.<Namespace>.<target>"],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
}
```

`theorem_names` lists, fully qualified, the targets `Main.lean` proves; a target still `sorry` there is left out until it is proved, so the file is updated with the proof.

A target proved by a second route keeps its first proof under the target's name. The second proof is a target of its own, named as Mathlib names a variant of a statement, with a prime (`<target>'`, then `<target>''`), its docstring saying which route it takes. It is stated in both files as `theorem <target>' : type_of% @<target>`, so its statement is the target's by construction and its Challenge line needs no further review. It is listed in `theorem_names` once proved; Comparator then checks its statement and axioms, not that the two proofs differ.

## Import discipline

`Challenge.lean` and `Main.lean` declare the same names in the same namespaces, so **no environment may hold both**. Lean rejects a co-imported `def`, but merges two `theorem`s of syntactically equal type without a word, so a `sorry`ed Challenge target could silently replace its proved twin. Hence:

- **`Challenge.lean` imports `Mathlib` and modules of `TauCeti`, and nothing else.** What its statements are made over and neither library has, it defines itself, ahead of the targets. This is the comparator trust model (everything a Challenge imports is trusted), and the practice of the Lean FRO's lean-eval, whose statements may import Mathlib and Tau Ceti and no other library.
- **`Main.lean` and the subject modules import `Mathlib`, `TauCeti`, and each other**, never `Challenge.lean`. A definition the Challenge states is restated identically, under the same full name, in a subject module, so that Comparator sees the same constant; a lemma about it lives beside it.
- The root module imports `Main.lean` and every subject module, never `Challenge.lean`; `lakefile.toml` builds every module on its own (`globs = ["<Repo>.*"]`), so a plain `lake build` type-checks the Challenge too.

## Dependencies

Every topic repo requires two libraries, Mathlib and Tau Ceti (https://github.com/TauCetiProject/TauCeti), **at one pin shared by all the repos**, since each `.lake` costs several GB. Tau Ceti carries what Mathlib lacks for these subjects: the upper ramification filtration on the absolute Galois group of a local field (`TauCeti.localAbsoluteUpperRamificationGroup`), local class field theory, Herbrand's functions. It is written and reviewed by AI agents to Mathlib's design, so a Tau Ceti definition a Challenge rests on is read, against the source the statement cites, before the Challenge is accepted.

- **Tau Ceti is pinned to a release tag**, `vX.Y.Z` or `vX.Y.Z-rcN`, never a branch: `rev` in `lakefile.toml`, which `lake-manifest.json` resolves to a commit. **Mathlib and the toolchain are the ones that tag pins**: `lean-toolchain` is Tau Ceti's at the tag, and Mathlib's commit in `lake-manifest.json` is the one in Tau Ceti's own manifest there. The package requires nothing else.
- **Tau Ceti is never compiled locally.** Its build outputs come from the cache its own `lakefile.toml` declares (`downloadCacheService`), which Lake reads with no configuration here: `lake cache get --package=TauCeti` downloads every output of the pinned commit, about 3 GB, into Lake's artifact cache in the toolchain's directory, shared by every repo on that toolchain; `lake build` then restores each imported module from there instead of compiling it, including modules a file starts importing later. A transfer can hang with no timeout; stopping the command and running it again fetches only what is missing.
- **For now, this repo pins a fork of Tau Ceti's `v4.38.0-rc2` instead**: https://github.com/0stellensatz/TauCeti at tag `v4.38.0-rc2+lfr2`, the release with one proof changed, so that Comparator's kernel check fits on a 16 GB runner (https://github.com/TauCetiProject/TauCeti/issues/75050). It departs from the two rules above: the pin is not a Tau Ceti tag, and since the cache holds only the release's outputs, `lake build` compiles the Tau Ceti modules that depend on the changed file, about 20 of those imported here. The pin goes back to TauCetiProject/TauCeti at the first release that fixes the issue.
- **A bump moves both pins at once, in every repo**, in a branch of each: set both `rev`s to the new tag and `lean-toolchain` to Tau Ceti's, `lake update`, `lake exe cache get`, `lake cache get --package=TauCeti`, `lake build`, and repair what the new libraries break. A bump that must touch `Challenge.lean` changes the specification, and is reviewed again like any other change to it; a definition whose meaning changes behind its name is a finding, which for a question is a sharpening.

## Namespaces and naming

- Each question lives in a namespace of its own under the repo's, named for its subject (`LocalFieldReconstruction.FilteredWitnessEqualChar`). A source gets no namespace: its results go where their mathematics belongs, by subject, and the source is cited in their docstrings (`./convention-documentation.md` § *Citing other works*).
- Declarations are named as Mathlib names them (https://leanprover-community.github.io/contribute/naming.html), by what they state, whether they formalize a source's result or a question's conjecture—never after a source's labels (`thm_1`) or a question's parts (`question_a`).
- A definition shared by several questions lives once, in the subject module (and in the Challenge) under the repo's namespace, not cloned per question.
- Modeling decisions (how a mathematical object is encoded) are recorded once, in the `## Implementation notes` of the module that introduces the definition, and stay consistent across modules.
- When a declaration's natural name collides with the Mathlib lemma it mirrors, the Mathlib one is reachable as `_root_.<name>`; prefer a distinct descriptive name when the collision would confuse.

## Question targets

Each part of a question is stated as one theorem, the answer it is conjectured to have: `theorem … : P` for a yes, `theorem … : ¬ P` for a no, `sorry` in the Challenge as every theorem there is. Its negation is not stated beside it. A part whose answer is a construction rather than a yes or a no is stated as the existence of the construction.

When the answer turns out to be the other one, the target is restated as what was proved. That changes the Challenge, which is then reviewed again.

## `sorry`

- **In `Challenge.lean`, every `theorem` is `sorry`**, always: the file states what is wanted and proves none of it.
- **Elsewhere, `sorry` on a `theorem` is the backlog**: a claim recorded ahead of its proof, reported by every build. On a question's target, `sorry` is the open question.
- **Under a `def`, never**, in any file: a definition with a hole is not a definition.
- A proof is not enough for a target to count as proved, since an `axiom`, or `native_decide`'s `Lean.ofReduceBool`, proves a target as silently as a `sorry` would. It counts as proved when Comparator passes, with the three permitted axioms, against the reviewed `Challenge.lean`.

## File layout

Every `.lean` file is a module of the module system, as Mathlib's and Tau Ceti's are: it starts with `module`, then `public import Mathlib`, then its Tau Ceti imports, then the repo-local imports (each on its own line; never in the Challenge), then the module docstring, then `@[expose] public section`, which makes every declaration of the file public and the bodies of its definitions visible to the files importing it:

```lean
module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import LocalFieldReconstruction.Basic

/-!
# <title>
...
-/

@[expose] public section
```

The Challenge, which carries no docstring, opens the section right after its imports.

## Building

From the repo's root:

```bash
lake exe cache get                                # once on a fresh clone, before the first build
lake cache get --package=TauCeti                  # Tau Ceti's outputs, once per pin
lake build                                        # every module, Challenge included; Tau Ceti's from the cache
lake env lean <Repo>/Challenge.lean               # type-check a single file
```

Without `lake exe cache get`, Lean compiles Mathlib from source, which takes hours, and without `lake cache get --package=TauCeti` it compiles Tau Ceti. A file importing Mathlib takes 2 to 3 GB of memory to elaborate.

Comparator runs on Linux only (it sandboxes the build with `bwrap`, which needs Linux namespaces). CI runs `lake comparator` on every push to `main` and every pull request (`.github/workflows/comparator.yml`), as a check of its own beside the build, so a change that breaks a target or brings in an axiom shows on its pull request. On Linux it can also be run by hand from the repo's root. It builds the Challenge and Main itself. What Comparator trusts, `Challenge.lean`, `comparator.json`, the Lake files and the workflows, CI does not check: a pull request changing one of them is read by hand.
