// Page and text settings shared by the two working manuscripts.
#let draft(title, date, doi: none, body) = {
  set document(title: title, author: "Borys Lykakh")
  set page(paper: "us-letter", margin: (x: 1in, y: 0.85in), numbering: "1")
  set text(font: "STIX Two Text", size: 11pt)
  show math.equation: set text(font: "STIX Two Math")
  set par(justify: true, leading: 0.68em)
  set heading(numbering: "1.")
  align(center)[#text(size: 19pt, weight: "semibold", title) \
    #text(size: 11pt)[Borys Lykakh] #h(6pt) #text(size: 10pt)[· #date#if doi != none [ · #link("https://doi.org/" + doi)[#doi]]]]
  v(6pt)
  body
}
