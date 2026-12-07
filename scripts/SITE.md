# The pages of linglib.io

The home page and `/bibliography/` are written by `gen_home_page.py` and `gen_bibliography_page.py`.
They share one chrome: `site.css` for the look, and `site_shell.py` for the header, menu and
footer, which it fills into the placeholders of each template. A new page uses
`site_shell.render` and adds itself to `MENU`; it does not copy the header or bring its own
stylesheet. The API docs under `/docs/` are doc-gen4's, except the landing page and the study and
theory pages, which `gen_docs_pages.py` writes over doc-gen4's.

The look is that of Hugo's PaperMod theme, which the site began on:

- System fonts, and no web fonts.
- Prose in the 720px column. Content wider than that, such as a table, takes the header's width
  (`.wide`) and scrolls inside it.
- Headings, links and code as `site.css` sets them. Color only where it carries data, such as a
  verdict mark or a bibliography role, defined as a variable with a dark-mode value.
- A page's text is its title and at most a line under it. No paragraphs on how the page is built,
  no uppercase or eyebrow labels, badges, pills, cards or rows of counts.
- The build date and commit in the footer only.

Selecting a passage of any page's main column sets an *Open an issue* link under it
(`site_shell.SCRIPT`). The link leads to the repository's new-issue form with the passage quoted,
the address of the nearest item, declaration or heading, and the commit the page was built from;
the reader writes the title and submits it under their own account. On a page that is one Lean
file, which is a page whose links include *Source*, an *Edit this file* link beside it opens the
file in GitHub's editor on `main`, at the declaration's lines where the page gives them. A
source's page has no *Source* link and so no edit link: a claim of a check record is its author's
text, and a reader's correction to it is an issue. A page gets this from the shared script and
adds nothing for it.

Mockups are read for structure and copy, not for type or color. Check a page at 1440px and 390px
wide, in light and dark mode, before opening a PR.

## The text pages

A file that has a text is read at its address in the API docs, in place of the page there:
`/docs/Linglib/Semantics/Dynamic/State.html`. `gen_checks_pages.py` runs after
`gen_docs_pages.py` and writes one for each source with a record in `checks/`, at the address of
the study that formalizes it (`/docs/Studies/Elliott2023.html`), and one for each file the items
of those sources rest on and each file those lead to in turn. The texts grow a cone at a time: a
topic, a record or a name after `--texts` brings in every file its statements reach, so that
nothing a text links to is without one, and its docstrings are written to be read as a text
before it is named. What no cone reaches is not listed. `Core/` is left out: like mathlib it is
the bar a chart stands on, and a link to one of its declarations lands in the API docs. `/docs/` lists the topics and the
papers and links the list of files at `/docs/files/`; a topic's pages are under
`/docs/topics/`. The addresses these pages had under `/wiki/` forward to them. A file without a
text keeps the page `gen_docs_pages.py` or doc-gen4 wrote. A topic is a file of `topics/`: its
articles in an order to read them in, each drawing on files or on sections of files, and its
categories, each a list of declarations of one type with a page of everything stated about each.
The generator refuses an order in which an article states something in terms of a later one. A
directory outside any topic gets pages by naming it after `--texts` in the docs workflow's
`checks.py status` step. Everything a page shows comes from the Lean and the data: prose is
docstrings, read in order, so a declaration with no docstring is not in an article; a docstring
line `Examples [key]: (14a); (15b)` or `Inferences [key]: (5); (6)` sets those rows of the
work's data, numbered with the definitions and theorems. Only the order and the one-line framing
of a topic are written by hand. The pages carry `noindex`.

Each page is read as a text, and departs from the rules above to that end:

- The page and its header are up to 1300px wide. The text is in the system serif, in the larger
  column, 660px at the left; the Lean has up to 584px beside it, which holds most lines of source
  and scrolls for the longest. A source's is
  its sections, and under each its items: the kind and the source's own number in bold, then the
  claim. A file's is its module docstring, its section headings and its documented declarations
  in the order of the source: the kind and a number in bold, then the docstring; its
  implementation notes and references close it. A term written `**so**` is bold. Nothing else is
  in the column, and a declaration with no docstring is not in a text.
- Example data and its schema (`Linglib/Data/`) have no page and no mark in a chart. A source's
  page ends with its examples, each as the paper sets it, and one that an item is about leads to
  the item. An example is also set where it is used: above the claim of an item about it, and
  under a Lean statement that mentions it.
- The prose links itself. A declaration named in code links to where it is shown: an item of the
  page, an item of another text, or its file's page. The first mention on a page of a term that
  another text defines, written `**so**` there, links to that definition, but only where the
  page's own statements name the declaration that defines it, or a declaration of the file whose
  text does: the word then has that sense on the page. A term two such places define is left
  alone, and so is anything inside mathematics, code, emphasis or another link.
- A source and the study file that formalizes it are one page, the source's: the study's header
  opens it, the study's notes and references close it, and the two are one mark in a chart. A
  study file has a text of its own only when its source has no record.
- Choosing an item shows its Lean beside it: for a source's item how the Lean departs from it,
  then the declarations, then the sign-off or the items of sources a declaration states. A definition is shown as its file writes
  it and a theorem as its statement without the proof. What a statement uses is behind one
  toggle, and opens in place; what Lean generated is left out. On a narrow screen the Lean opens
  under the item.
- Until an item is chosen the side holds a chart of what the page rests on, drawn from what its
  statements reach and not from imports: files as squares under their titles, a source as a
  circle, mathlib and `Core/` as the bar at the top, the page at the bottom, and under a file what rests on
  it. A link is drawn where a statement of the lower file mentions a declaration of the upper and
  no longer path says so. Top to bottom is an order to read in. Under a source's chart the same
  pages are listed in that order, the route to the source; a page opened from that list says
  where it stands on the route and links the next page, at its head and at its foot.
- A file's declarations without a docstring are listed by name under its text, closed until
  opened, so that a link to one lands on it.
- An item a person has checked carries a mark after its number. An unchecked item says nothing
  in the text.
- Credit is to people, and at the grain of the item. A file's authors stand under its title; a
  source's page names who formalized it and who wrote its record on the line where the restated
  items begin; and beside a chosen item stand who wrote its claim and, after each declaration's
  name, who wrote that. The names are those of who committed the lines (`checks.py`), never a
  tool's.

## The docs pages

`gen_docs_pages.py` rebuilds doc-gen4's study and theory pages from its output (read by
`docgen_index.py`) and writes them over doc-gen4's at the same addresses, `/docs/Studies/` and
`/docs/Linglib/{Semantics,Syntax,Pragmatics,Morphology,Phonology,Processing,Discourse,Logic}/`, so
links to a page keep landing. Core, Data and Languages stay doc-gen4's. `/docs-new/`, where the study
pages were previewed, forwards to them. They depart from the rules above where a reference page
needs it:

- Three columns up to 1340px wide, prose still at 720px: the file's map at left, the declarations
  in the middle, where the file sits in the library at right. Readers scan and jump.
- A page's headline declarations are open cards. Every other declaration is a one-line row that
  opens in place. A study's headlines are its theorems with a docstring. A theory file's are the
  declarations its module docstring links to outside `Implementation notes`, `TODO`,
  `Notation` and `References`, as a mathlib header names a file's main definitions and results; a
  docstring linking to none falls back on the theorems with a docstring.
- A theory page's title is its docstring's first heading, with the `import` and the namespace under
  it, and its names print without that namespace. Its crumbs fold open the page's directory on the
  landing page.
- The graph has the same nodes on both kinds of page. On a study page, theory above, papers on a year
  axis with the study among them, languages below. On a theory page the file is in the middle,
  with the theory it builds on above it and what uses it below, down through the theory, the papers
  on their axis and the languages. Its right column lists the same, with the names each one uses,
  then the rest of the file's directory, then every import and importer.
- A study's right column has the theorems whose statements name another paper's definitions, with
  their sentences: this page's about other papers, and other pages' about this one. Say "about",
  never "uses" or "cites": a theorem may name a definition to argue against it.
- Color for the kind of node (study, theory, language) and solid against dashed for formalized
  or proved against not yet, the same vocabulary as the bibliography's roles.
- Every entry of a References list links to its bibliography entry, the study's own paper too;
  a paper another study formalizes adds a "formalized" link to that study.
- A study's definition's docstring that opens with a paper locator shows it as a tag naming the paper
  on hover. A bare number is a numbered example; any other display names its kind (`Eq. (12)`).
- A declaration that states an item of a source, in `checks/`, says under its statement who checked
  it against the item and when, or that its statement has changed since, or which unchecked item
  the check relies on. Unchecked items say nothing. It is a line of prose, like "Used by".
- The page's own styles and script are the shared files `docs_page/docs.css` and `docs.js`, since
  two thousand pages carry them.

Addresses are per page, relative to its depth under `/docs/`. A docstring's path to a file, which
doc-gen4 links from the site's root, is resolved to the file if there is one and left as text if
not; a page's links to mathlib and its dependencies, which the site does not carry, go to mathlib's
docs.

`/docs/random.html`, reached by address, opens a study page at a theorem, a paper first so that
long files do not dominate. The page shows that theorem's sentence under the citation, labelled as
one result from the paper, with a link to the Lean statement. Don't call a sentence proved: Lean
checks the statement, not that the sentence says the same thing.

The landing page at `/docs/` (`docs_page/index.html`, where `/docs/Studies/` forwards) is the
page's title, one box that filters the page as you type and sends Enter to doc-gen4's search, and
every module in folds: theory by area, studies by decade, then languages, data and core.

Every declaration doc-gen4 indexes keeps its anchor on the rebuilt page, so search and `find/`
links still land. `--check` confirms it, and that every relative link on a rebuilt page lands on a
file; either failing fails the deploy.
