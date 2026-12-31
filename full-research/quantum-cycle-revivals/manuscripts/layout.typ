#let ink = rgb("#1d2b33")
#let accent = rgb("#195569")
#let muted = rgb("#52636b")
#let hair = rgb("#bac8cc")
#let sans = ("Segoe UI", "Microsoft YaHei", "Noto Sans SC")
#let layout(lang, running, kind, body) = {
  set document(title: running)
  set text(font: ("Libertinus Serif", "SimSun", "Noto Sans SC"), lang: lang,
    size: if lang == "zh" { 12.8pt } else { 12.3pt }, fill: ink)
  set page(paper: "a4", margin: (top: 23mm, bottom: 22mm, left: 25.5mm, right: 25.5mm),
    header: block(width: 100%)[
      #set text(font: sans, size: 8pt, fill: muted)
      #running #h(1fr) #kind
      #v(-1.3mm)
      #line(length: 100%, stroke: .45pt + hair)
    ],
    footer: context align(right)[#text(font: sans, size: 8.5pt, fill: muted)[#counter(page).display()]]
  )
  set par(justify: true, leading: if lang == "zh" { .88em } else { .78em }, spacing: .83em)
  show heading.where(level: 1): it => block(above: .85em, below: .5em,
    text(font: sans, weight: "bold", fill: accent, size: 15pt, it.body))
  show heading.where(level: 2): it => block(above: .65em, below: .25em,
    text(weight: "bold", size: 12pt, it.body))
  show raw: set text(font: ("DejaVu Sans Mono", "Consolas"), size: .85em)
  show link: set text(fill: accent)
  body
}
#let titleblock(t, line) = block(above: 0pt, below: 1.05em)[
  #set par(justify: false, leading: .36em)
  #text(size: 23pt, weight: "bold", t)
  #v(.35em)
  #text(font: sans, size: 8.7pt, fill: muted, line)
]
#let th(label, body) = block(width: 100%, above: .65em, below: .7em,
  inset: (left: 9pt, right: 3pt, top: 3pt, bottom: 3pt), stroke: (left: 1.6pt + accent))[
  #text(weight: "bold", label) #h(.33em) #body
]
#let cap(body) = block(above: .2em, below: .55em)[#set text(size: .88em, fill: muted); #body]
#let gridtab(cols, ..cells) = table(columns: cols, align: left + horizon,
  inset: (x: 5pt, y: 4pt), stroke: none, table.hline(stroke: .7pt + accent),
  ..cells.pos(), table.hline(stroke: .55pt + accent))
#let refitem(label, body) = block(above: .4em, below: .4em)[
  #set text(size: 10.5pt)
  #set par(justify: false, hanging-indent: 1.35em, leading: .57em)
  #text(fill: muted)[#label] #h(.22em) #body
]
#let refs() = [
  #refitem([1], [B. Tregenna, W. Flanagan, R. Maile, V. Kendon. Controlling discrete quantum walks: coins and initial states. _New Journal of Physics_ *5* (2003), 83. #link("https://doi.org/10.1088/1367-2630/5/1/383")[doi:10.1088/1367-2630/5/1/383]])
  #refitem([2], [P. R. Dukes. Quantum state revivals in quantum walks on cycles. _Results in Physics_ *4* (2014), 189–197. #link("https://doi.org/10.1016/j.rinp.2014.10.001")[doi:10.1016/j.rinp.2014.10.001]])
  #refitem([3], [N. Konno, Y. Shimizu, M. Takei. Periodicity for the Hadamard walk on cycles. _Interdisciplinary Information Sciences_ *23* (2017), 1–8. #link("https://doi.org/10.4036/iis.2017.A.01")[doi:10.4036/iis.2017.A.01]])
  #refitem([4], [J. H. Conway, A. J. Jones. Trigonometric Diophantine equations (On vanishing sums of roots of unity). _Acta Arithmetica_ *30* (1976), 229–240. #link("https://doi.org/10.4064/aa-30-3-229-240")[doi:10.4064/aa-30-3-229-240]])
  #refitem([5], [S. Kubota, H. Sekido, H. Yata. Periodicity of quantum walks defined by mixed paths and mixed cycles. _Linear Algebra and its Applications_ *630* (2021), 15–38. #link("https://doi.org/10.1016/j.laa.2021.07.022")[doi:10.1016/j.laa.2021.07.022]])
  #refitem([6], [B. Huo, D. Qu, Q. Lin, G. Zhu, L. Xiao, X. Zhan, P. Xue. Experimental revival of an unknown state from the past in quantum walks. _National Science Review_ *12* (2025), nwae263. #link("https://doi.org/10.1093/nsr/nwae263")[doi:10.1093/nsr/nwae263]])
]
