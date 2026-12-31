"""Combine a separately TeX-compiled scope sheet with unchanged historical pages."""
from pathlib import Path
import fitz

root = Path(__file__).resolve().parent
for lang in ("en", "zh"):
    with fitz.open(root / lang / f"proof-scope-{lang}.pdf") as scope, \
         fitz.open(root / lang / f"paper-{lang}.pdf") as original, fitz.open() as out:
        out.insert_pdf(scope, links=True)
        out.insert_pdf(original, links=True)
        out.set_metadata({"title": "Klamkin symmetric sextic — current scope with historical manuscript",
                          "author":"",
                          "subject":"AI-assisted derivation and drafting; scope note plus mathematical manuscript; AI contribution GPT-6 Astra"})
        out.save(root / lang / f"paper-{lang}-with-scope.pdf", deflate=True)
