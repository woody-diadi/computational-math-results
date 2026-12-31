#let ink = rgb("#222b32")
#let accent = rgb("#31596a")
#let muted = rgb("#52646b")
#let hair = rgb("#c1cbd0")
#let headfont = ("Segoe UI", "Microsoft YaHei", "Noto Sans SC")

#let layout(lang, running, kind, body) = {
  set document(title: running)
  set text(font: ("Libertinus Serif", "SimSun", "Noto Sans SC"), lang: lang,
    size: if lang == "zh" { 12.1pt } else { 12pt }, fill: ink)
  set page(paper: "a4", margin: (top: 23mm, bottom: 22mm, left: 25mm, right: 25mm),
    header: block(width: 100%)[
      #set text(font: headfont, size: 8.2pt, fill: muted)
      #running #h(1fr) #kind
      #v(-1.5mm)
      #line(length: 100%, stroke: .45pt + hair)
    ],
    footer: context align(right)[#text(font: headfont, size: 8.5pt, fill: muted)[#counter(page).display()]]
  )
  set par(justify: true, leading: if lang == "zh" { .83em } else { .72em }, spacing: .9em)
  set math.equation(numbering: none)
  show heading.where(level: 1): it => block(above: 1.0em, below: .45em,
    text(font: headfont, weight: "bold", fill: accent, size: 14pt, it.body))
  show raw: set text(font: ("DejaVu Sans Mono", "Consolas"), size: .83em)
  show link: set text(fill: accent)
  body
}
#let titleblock(t, dateline) = block(above: 0pt, below: 1.1em)[
  #set par(justify: false, leading: .38em)
  #text(size: 24pt, weight: "bold", t)
  #v(.4em)
  #text(font: headfont, size: 9pt, fill: muted, dateline)
]
#let theorem(label, body) = block(width: 100%, above: .8em, below: .8em,
  inset: (left: 10pt, right: 4pt, top: 3pt, bottom: 3pt),
  stroke: (left: 1.6pt + accent))[
  #text(weight: "bold", label) #h(.35em) #body
]
#let refitem(label, body) = block(above: .5em, below: .5em)[
  #set par(justify: false, hanging-indent: 1.35em)
  #text(fill: muted)[#label] #h(.25em) #body
]
#let numberrow(..cells) = table(columns: (1fr, 1fr, 1fr, 1fr), align: center + horizon,
  inset: (x: 4pt, y: 5.5pt), stroke: none, table.hline(stroke: .65pt + accent),
  ..cells.pos(), table.hline(stroke: .65pt + accent))
