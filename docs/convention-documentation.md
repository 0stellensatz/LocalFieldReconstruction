# Editing conventions for documentation in Lean source files

What a file and a declaration carry as documentation, and the form it takes. (How the prose inside a comment is formatted—line breaking, how mathematics is set, Markdown usage—is a separate matter, governed by `./convention-comments.md`.)

**Nothing below is mandatory.** A docstring is written where it saves a re-reading, and what the conventions fix is the shape documentation takes *once written*, so that it stays consistent and greppable.

The forms follow the Mathlib documentation guidelines (https://leanprover-community.github.io/contribute/doc.html), with citations resolving against the project's own bibliography rather than Mathlib's `docs/references.bib`.

## The four comment forms

Each has one job, and the choice is not stylistic:

- `/-! ... -/` — **module docstrings** and sectioning comments. Documentation-generator visible.
- `/-- ... -/` — **declaration docstrings**. They attach to the following `def` / `theorem` / `lemma` / `structure` / `class` / `instance` and surface as editor hover text.
- `/- ... -/` — **technical comments**: TODOs, implementation notes, comments inside proofs. Not documentation.
- `--` — short or end-of-line comments.

A block of prose that documents the file must therefore be `/-! ... -/`, not `/- ... -/`.

**The delimiters are laid out differently for the two documentation forms**, and the difference is what distinguishes prose from a caption at a glance:

- **`/-- ... -/` hugs its text.** The docstring starts on the same line as `/--` and ends on the same line as `-/`, however many lines it runs to. A one-liner is `/-- Sentence -/`—spaced, never broken across three lines.

  ```lean
  /-- `c L = 0` if and only if `n` is prime to `p`, in other words if and only if the extension
  `L` / `K` is tamely ramified. -/
  ```

- **`/-! ... -/` puts its delimiters on their own lines** whenever it carries prose, which is what a module docstring always does.
- **A one-line sectioning comment is the exception, and is spaced like a docstring**: `/-! ## The first mass formula -/`, on a single line. Only when a sectioning comment grows past a heading into prose does it take the broken form.

## Module docstring

A module docstring goes after the file's `import` block, before its `public section`. A title and a sentence is a complete one, and that is what most entries want. When there is more to say, these are the headings to say it under, in this order:

- `# <title>` — the file's title, first-level.
- A summary paragraph of what the file contains.
- `## Main definitions` — the principal `def`s introduced here (may be folded into the summary).
- `## Main statements` — the principal theorems (may be folded into the summary).
- `## Notation` — where the file introduces notation.
- `## Implementation notes` — design decisions: how a source object is encoded, type-class choices, junk-value conventions, `simp`-normal forms.
- `## References` — the works the file cites, where it transcribes a source; see *Citing other works*.
- `## Tags` — a comma-separated keyword list.

This is a menu, not a checklist: take the headings that apply and leave the rest out rather than writing them empty. Prose about what the entry is doing belongs here, under the summary or `## Implementation notes`, rather than in a bare `/- ... -/` block.

## Declaration docstrings

- **A docstring is worth writing wherever the name alone will not recall what the declaration is a month later**—which is most `def`s and most theorems carrying mathematical content. A local helper rarely needs one. Nothing forces the issue.
- The docstring conveys the **mathematical meaning**. It may lie slightly about the implementation—say what the object *is*, not how it is encoded—but it must not lie about the statement.
- A docstring that is a complete sentence ends with a period.
- A theorem with a **name of its own** may be bold on first introduction—`**the mean value theorem**`, `**Hensel's lemma**`. A *source item* is not: never open a docstring with a bold marker announcing it (`**Theorem 1.**`, `**Proposition 1.7** (p.5):`). Say what the declaration states, and cite the item at the end—see *Citing other works*.
- The docstring says what the statement **means**, in the vocabulary of `./convention-comments.md`: Lean in code spans, English where Lean will not carry it, LaTeX math only as a fallback.
- Refer to Lean declarations in backticks, and prefer the **fully-qualified** name (`Finset.card_pos`, not `card_pos`): the documentation generator turns a fully-qualified name into a link, and the reader can grep it either way.
- Prefer a `[text](url)` link for an external reference; when a bare URL must appear inside a doc comment, enclose it in angle brackets `<...>` so it stays clickable in the rendered docs. The brackets are deliberate, and stay even where a project's Markdown conventions forbid the autolink form elsewhere: a doc comment is rendered by the editor and by `doc-gen`, where an unwrapped URL is not a link at all. Do not "correct" it back.

## Citing other works

**Every claim taken from the literature carries its source.** This is the rule that matters most here: a reading-note formalization whose statements do not say where they come from is unusable a month later.

- A reference is cited by its **cite key**, enclosed in square brackets: `[Pagano2022]`, `[Serre1978]`. The bracketed-key form is Mathlib's citation syntax, which is where it comes from.
- Custom link text goes ahead of the key in its own brackets: `[Corps Locaux][Serre1968]`. A closing `]` inside the link text breaks the syntax, so do not write `[Euclid's *Elements* [Prop. 1]][heath1956a]`.
- A pinpoint follows the key inside the brackets, abbreviated `Chap.`, `§` / `§§`, `p.` / `pp.` (no space before the number), and `Thm.` / `Prop.` / `Cor.` / `Lem.` / `Def.` / `Rem.`: `[Serre1968, Chap. III, §3]`, `[AtiyahMacDonald1969, p.8]`, `[Pagano2022, Prop. 2.3]`.
- **A declaration transcribing a source item cites it at the end of its docstring, parenthesized**, in the custom-link-text form—author, year, and pinpoint as the text, the key as the target:

  ```lean
  /-- The sum of `1 / (q K : ℝ≥0∞) ^ c L.1` over all `L` in `sigma K n` equals `n`
  ([Serre 1978, Theorem 1][Serre1978]). -/
  ```

  This replaces the older habit of opening the docstring with a bold marker. The content of the statement comes first and the provenance last, so the hover text reads as mathematics rather than as a catalog entry. An unnumbered claim taken from running text cites the page in the same slot—`([Serre 1978, p.5][Serre1978])`.
- The file's `## References` section lists every work cited in it, **spelled out in full** and not only by key—`doc-gen` is given no bibliography here, so a bare key resolves to nothing for a reader who does not have the bibliography at hand:

  ```lean
  /-!
  ## References

  * [Serre1978] J-P. Serre, *Une «formule de masse» pour les extensions totalement ramifiées de
    degré donné d'un corps local*, C. R. Acad. Sci. Paris **286** (1978), Série A, 1031–1036.
  -/
  ```

- **Mathlib is cited by declaration name**, never by bibliography key: name the lemma in backticks (`Ideal.exists_maximal`). A proof that is really Mathlib's says so this way, and becomes self-documenting.

## What documentation is *not* for

Do not record in a docstring what the code already says (the binder list, the `simp` set used), nor progress state ("proved on 2026-07-12", "TODO: finish"). Progress belongs in a `/- ... -/` technical comment or in the issue tracking it.

## In a topic repo

- **Declarations are named by what they state**, as Mathlib names them, not after a source's labels or a question's parts (`./convention-formalization-project.md` § *Namespaces and naming*); a declaration formalizing a source's result cites it instead (*Citing other works*).
- **A question's target** states the conjectured answer to one part of the question; its docstring says so in one sentence, with its citation when the question comes from the literature (`./convention-formalization-project.md` § *Question targets*).
- **Docstrings live in `Solution.lean` and the subject modules, never in `Challenge.lean`**: a target is documented where it is proved, and the Challenge is its bare statement.
- The informal proof a body follows is its blueprint, not documentation: the body's structure follows its steps, and a `-- step 3` comment at each is enough to keep them aligned. The comment names the step, never where the informal proof is written.
