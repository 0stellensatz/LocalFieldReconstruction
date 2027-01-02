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
├── formalization.yaml   the project's metadata (*`formalization.yaml`*)
├── comparator.json      Comparator's configuration (*Comparator*)
├── .github/             CI (*Building*): `build.yml`, `comparator.yml`, `checks.yml`; `dependabot.yml`
├── scripts/             what CI runs beside Lake: the metadata and source checks, the API documentation
├── docs/                the conventions the repo is written to, this file among them
├── lakefile.toml        builds the library, the Challenge, and the Solution
├── lean-toolchain
├── lake-manifest.json
├── Challenge.lean       Mathlib (+ Tau Ceti) only; every target `sorry`; no docstrings
├── Solution.lean        the targets, proved (or still `sorry` while a draft), with their docstrings
├── <Repo>.lean          root module of the library: imports every subject module
└── <Repo>/
    ├── <Subject>.lean   what the Solution draws on, by subject; definitions shared across questions included
    └── <Subject>/       a subject grown past one file, in modules of its own, nested as deep as it needs
```

- **`Challenge.lean`** states every target: for each question, the answer it conjectures, part by part (*Question targets*), for each source, the statements formalized, together with the definitions they are made over. It is the specification a reader checks against the literature, and the file that is reviewed line by line. It carries no docstrings: its statements are restated in `Solution.lean` and the subject modules, and documented there (`./convention-documentation.md` § *In a topic repo*); Comparator compares kernel declarations, which a docstring is not part of.
- **`Solution.lean`** proves the targets, drawing on the subject modules, and is checked against `Challenge.lean` by Comparator (*Comparator*).

A new repo starts from the template these documents belong to, https://github.com/0stellensatz/LeanTemplate, whose README says what to rename and what to fill in.

**`docs/` is the same in every repo**, a verbatim copy of the template's. A convention is changed in the template and copied from there. What holds for one repo only, such as a temporary pin, is recorded in that repo's README and in a comment beside the setting it concerns, never in `docs/`.

## Comparator

Comparator—`lake comparator`, part of Lake since Lean v4.35, which superseded the standalone https://github.com/leanprover/comparator—elaborates `Challenge.lean` and `Solution.lean` in two separate environments, and checks that each target `Solution.lean` proves has the same statement as in the Challenge—every constant the statement mentions, matched by its full name, being the same declaration in both—and uses no axiom beyond `propext`, `Classical.choice`, and `Quot.sound`. Its configuration is `comparator.json` at the repo's root, which `lake comparator` reads by default:

```json
{
    "challenge_module": "Challenge",
    "solution_module": "Solution",
    "theorem_names": ["<Repo>.<Namespace>.<target>"],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
}
```

`theorem_names` lists, fully qualified, the targets `Solution.lean` proves; a target still `sorry` there is left out until it is proved, so the file is updated with the proof, and `formalization.yaml` and the README's status with it.

A target proved by a second route keeps its first proof under the target's name. The second proof is a target of its own, named as Mathlib names a variant of a statement, with a prime (`<target>'`, then `<target>''`), its docstring saying which route it takes. It is stated in both files as `theorem <target>' : type_of% @<target>`, so its statement is the target's by construction and its Challenge line needs no further review. It is listed in `theorem_names` once proved; Comparator then checks its statement and axioms, not that the two proofs differ.

## Import discipline

`Challenge.lean` and `Solution.lean` declare the same names in the same namespaces, so **no environment may hold both**. Lean rejects a co-imported `def`, but merges two `theorem`s of syntactically equal type without a word, so a `sorry`ed Challenge target could silently replace its proved twin. Hence:

- **`Challenge.lean` imports `Mathlib` and modules of `TauCeti`, and nothing else.** What its statements are made over and neither library has, it defines itself, ahead of the targets. This is the comparator trust model (everything a Challenge imports is trusted), and the practice of the Lean FRO's lean-eval, whose statements may import Mathlib and Tau Ceti and no other library.
- **`Solution.lean` imports `Mathlib`, `TauCeti`, and the subject modules; these import `Mathlib`, `TauCeti`, and each other.** None imports `Challenge.lean`, and no subject module imports `Solution.lean`. A definition the Challenge states is restated identically, under the same full name, in a subject module, so that Comparator sees the same constant; a lemma about it lives beside it.
- The root module imports every subject module, and neither `Challenge.lean` nor `Solution.lean`. These two are libraries of their own in `lakefile.toml`, listed in `defaultTargets`, so a plain `lake build` type-checks them too. A dependency may not have a top-level module named `Challenge` or `Solution`, since Lake would find that one first.

## Dependencies

Every topic repo requires two libraries, Mathlib and Tau Ceti (https://github.com/TauCetiProject/TauCeti), **at one pin shared by all the repos, the template included**, since each `.lake` costs several GB. Tau Ceti carries what Mathlib lacks for these subjects: the upper ramification filtration on the absolute Galois group of a local field (`TauCeti.localAbsoluteUpperRamificationGroup`), local class field theory, Herbrand's functions. It is written and reviewed by AI agents to Mathlib's design, so a Tau Ceti definition a Challenge rests on is read, against the source the statement cites, before the Challenge is accepted.

- **Tau Ceti is pinned to a release tag**, `vX.Y.Z` or `vX.Y.Z-rcN`, never a branch: `rev` in `lakefile.toml`, which `lake-manifest.json` resolves to a commit. **Mathlib and the toolchain are the ones that tag pins**: `lean-toolchain` is Tau Ceti's at the tag, and Mathlib's commit in `lake-manifest.json` is the one in Tau Ceti's own manifest there. The package requires nothing else.
- **Tau Ceti is never compiled locally.** Its build outputs come from the cache its own `lakefile.toml` declares (`downloadCacheService`), which Lake reads with no configuration here: `lake cache get --package=TauCeti` downloads every output of the pinned commit, about 3 GB, into Lake's artifact cache in the toolchain's directory, shared by every repo on that toolchain; `lake build` then restores each imported module from there instead of compiling it, including modules a file starts importing later. A transfer can hang with no timeout; stopping the command and running it again fetches only what is missing.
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

The Challenge, which carries no module docstring, opens the section right after its imports.

## `formalization.yaml`

`formalization.yaml` says what is formalized, from which sources, how it was produced, and how far it was reviewed, in the format of https://github.com/mathlib-initiative/formalization.yaml, whose own comments explain the fields. The format leaves optional some of what a registry requires, so here these are always filled in:

- **`project.responsible_maintainers`**: the people answerable for the repo, listed even when they are its `authors`. Both lists name people only; a model or an agent is credited under `automation.methods`.
- **`project.description`** and **`classification`**: a short account of the results for a mathematical reader, and one to eight arXiv categories and at most eight MSC2020 codes.
- **A `title` and a `relationship` for every source**: `formalizes`, `adapts`, `independently-proves`, `background`, or `other`, the last explained in `note`. `type`, when given, is `paper`, `book`, `web discussion`, `folklore`, `original-proof`, or `other`.

**A file has one origin, source-based or original, never both:**

| Origin | `type: original-proof` | Relationships allowed |
|---|---|---|
| source-based: the results are presented elsewhere | on no source | at least one `formalizes`, `adapts`, or `independently-proves` |
| original: first presented by this formalization | on the source naming the result, with `relationship: other` | `background` and `other` only, on every source |

A new proof of a published theorem is source-based, `independently-proves`. A question that is posed but not proved is no `original-proof`. A repo that proves published theorems and new ones keeps its root file source-based, with the new results as a source of `type: other` and `relationship: other` whose `note` says they are new; to register them on Palomar, it splits them off (*Registering on Palomar*).

`status.sorry_count` counts the `sorry`s outside `Challenge.lean`, and `status.main_results` lists the targets proved. Both change in the commit that proves a target.

## Registering on Palomar

Palomar (https://palomar-registry.org) registers a public GitHub repository at one commit. Its policy is https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md, which is read before a submission, since it changes. Beyond a passing Comparator and the fields above, it asks for the following:

- **One entry is one Comparator configuration**, covering every target its `theorem_names` lists, **and one metadata file**. Published and new results therefore go in as separate entries, each with a configuration and a metadata file of its own, under `palomar/<entry>/`, whose paths are given on the submission form. Each metadata file has the one origin its targets have. The root `comparator.json` still lists every proved target, and is the one CI runs.
- **The Challenge imports only Mathlib and Tau Ceti from their canonical repositories**, Tau Ceti at a commit one of its tags names. A Challenge that reaches Tau Ceti through a fork is refused.
- **Every compared theorem has an account in words**, with its departures from the source, in the README or `formalization.yaml`, since here the Challenge has no docstrings. The policy also asks for a docstring on each definition in the Challenge; it is read by the reviewer and not checked mechanically, so the same account gives the meaning of each definition and names the module that documents it.
- **Every `.lean` file is a module of at most 10,000 lines**, and the Challenge has at most 1,000 lines and 100 KiB, preferably under 300 lines and 32 KiB.

## Building

From the repo's root:

```bash
lake exe cache get                                # once on a fresh clone, before the first build
lake cache get --package=TauCeti                  # Tau Ceti's outputs, once per pin
lake build                                        # every module, Challenge included; Tau Ceti's from the cache
lake env lean Challenge.lean                      # type-check a single file
```

Without `lake exe cache get`, Lean compiles Mathlib from source, which takes hours, and without `lake cache get --package=TauCeti` it compiles Tau Ceti. A file importing Mathlib takes 2 to 3 GB of memory to elaborate.

Comparator runs on Linux only (it sandboxes the build with `bwrap`, which needs Linux namespaces). CI runs `lake comparator` on every push to `main` and every pull request (`.github/workflows/comparator.yml`), as a check of its own beside the build, so a change that breaks a target or brings in an axiom shows on its pull request. On Linux it can also be run by hand from the repo's root. It builds the Challenge and the Solution itself. CI also has the proofs checked by the independent kernels that come with the toolchain, con-ron and, when it has it, NanoDa, as Palomar does; they are added in the workflow, never in `comparator.json`, since Palomar rejects a configuration that names them. What Comparator trusts, `Challenge.lean`, `comparator.json`, the Lake files and the workflows, CI does not check: a pull request changing one of them is read by hand.

CI runs three more things, which can be run by hand too:

```bash
uv run scripts/check-metadata.py                  # the metadata
python3 scripts/check-sources.py                  # the Lean files: form, length, imports
scripts/build-docs.sh                             # the API documentation, after `lake build`
```

The documentation covers the library and the Solution, and is an artifact of each run of `build.yml`. The actions in the workflows are pinned to commits, which Dependabot updates once a month.
