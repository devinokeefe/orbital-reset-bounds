# Manuscript sources

**Quadratic reset bounds via directed orbital graphs** by Devin O’Keefe

* **paper.tex** is the full journal manuscript. It uses the standard article class for initial review, with no assertion of acceptance, publication or licence.
* **dlt.tex** is a shorter, self-contained LNCS version for DLT 2027. Its three proof appendices follow the references. The title is capitalized to suit the template. The versions share the same proofs of the main results. Equation and theorem numbers differ.
* **references.bib** is the common BibTeX database. The main article cites every entry. The LNCS version omits citations for results it omits.
* **body.tex** controls the order of the sections. **notation.tex** defines shared notation, **abstract.tex** the abstract and keywords, **disclosure.tex** the description of AI contributions. The other TeX files contain the proofs and applications. Keep the sources in one directory.

## Local build

Use Python 3.10+ and a recent TeX distribution with pdfLaTeX and BibTeX on PATH. The build driver has no third-party Python dependencies. The proofs and PDFs can be built independently. From the project root run

~~~sh
python manuscript/build.py --target all --strict
~~~

For one version use **--target paper** or **--target dlt**. From the manuscript directory use **python build.py** instead. On Windows **py** can substitute for **python**, and on Linux the command may be **python3**. The default destination is the sibling directory **output/pdf** under the project root. Supply **--output DIR** for a different destination, or **--keep DIR** to save the TeX log, BBL and other intermediate files in a subdirectory per target. Use an empty, separate directory for intermediates.

The driver runs the jobs in new temporary directories, disables shell escape, runs BibTeX, and repeats pdfLaTeX to settle references. **--strict** rejects missing references, duplicate destinations, overfull boxes and flagged TeX or BibTeX warnings. It also checks the LNCS main-text and proof-appendix page counts against the [DLT 2027 call](https://www.cs.usask.ca/DLT2027/call-for-papers/). The count is a safeguard for the supplied layout. Inspect the PDF after changing the template, author block or declarations.

For a manual build in this directory, the journal commands are

~~~sh
pdflatex -no-shell-escape -halt-on-error paper.tex
bibtex paper
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
~~~

Substitute **dlt** for **paper** throughout for the conference build. Rerun pdfLaTeX if a reference or page label has changed.

## TeX environment

The review PDFs were produced with TeX Live 2026. For a build with the same time metadata set **SOURCE_DATE_EPOCH** to **1797955695** before invoking the driver. This is optional. Different engines or package versions can still produce different PDF bytes.

The source uses LaTeX's current hooks, T1 fonts and BibTeX. A full TeX Live distribution is simplest. A smaller setup needs standard LaTeX tools, graphics, AMS classes and fonts, booktabs, geometry, hyperref, bookmark, xcolor, xurl, microtype, newtx, inconsolata and their dependencies. The journal bibliography uses **abbrvurl.bst** from **urlbst**. For LNCS add **llncs.cls**, **splncs04.bst**, Latin Modern and **aliascnt** if the class requires it. Use the unmodified [Springer LNCS distribution](https://link.springer.com/series/558/information-for-authors-and-editors) or the corresponding TeX package. No publisher class files, fonts or binaries are redistributed.

The project was tested with MiKTeX 25.12 on Windows and TeX Live 2026 on Linux, using LNCS 2.26. On the newer LaTeX kernel the class loads **aliascnt**, which emits an obsolescence notice. The driver reports this particular upstream notice for the LNCS target and permits it in strict mode. The notice does not affect the equations, numbering or references.

## Author information and declarations

The author is set in **notation.tex** and the short running name in **dlt.tex**. Both PDFs include the byline and the author metadata. The manuscript supplies no affiliation or contact address. The files below are optional for a submission build. Keep each in the same directory as the entry point.

| File | Expected content |
|---|---|
| authors-journal.tex | The LaTeX **author** command with the actual author list, affiliations and contact details, plus any appropriate date or title notes. The class uses its usual title block when this file exists. |
| authors-dlt.tex | The LNCS commands for author, authorrunning and institute, including the corresponding author's contact details and any applicable ORCID identifiers. |
| declarations-journal.tex | Applicable funding, competing interests, acknowledgments, availability of code and any related work declarations. |
| declarations-dlt.tex | The required LNCS author declarations and any acknowledgments. These appear before the mandatory AI declaration. |
| responsibility.tex | Only the text that the responsible humans have confirmed after checking the entire work. This file is appended to the existing tool disclosure in both versions. |

If a venue needs a different title block, check that the visible byline and metadata still agree. An optional author file can also override the PDF author field. Replace the bracketed text with the approved name.

~~~tex
\hypersetup{pdfauthor={<approved public names>}}
~~~

The supplied build needs no local metadata files. Recheck the bibliography, AI declaration and page limits after changes. For an archive that requires precompiled bibliography output, regenerate the **.bbl** after all changes and include the one matching the selected root. Send only the source files for that version.
