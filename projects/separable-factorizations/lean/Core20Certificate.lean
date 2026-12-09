module

public import Core20Clauses

@[expose] public section

-- Generated reverse unit propagation from the LRAT trace.
namespace LocalFlips.Certificate.Core20

variable {m : List Nat} (left : OneRound (identityWord 20) m) (right : OneRound m target)
include left right

private theorem c587 : before m (9, 11) = true → before m (6, 10) = true → before m (7, 11) = false → before m (11, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c167 left right h3 h0 h)
  have u1 := forceTrue (fun h => c286 left right h0 h1 h)
  exact c371 left right u1 u0 h2

private theorem c589 : before m (9, 17) = false → before m (12, 14) = false → before m (11, 17) = true → before m (2, 16) = false → before m (2, 20) = true → before m (2, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c482 left right h4 h5 h)
  have u1 := forceTrue (fun h => c481 left right h4 h5 h)
  have u2 := forceFalse (fun h => c189 left right h2 h h0)
  have u3 := forceFalse (fun h => c510 left right h h3 h0)
  have u4 := forceTrue (fun h => c563 left right h u2 h1)
  have u5 := forceTrue (fun h => c570 left right h u2 h1)
  have u6 := forceFalse (fun h => c354 left right h u4 u3)
  have u7 := forceFalse (fun h => c192 left right h2 h u3)
  have u8 := forceFalse (fun h => c430 left right h u4 h5)
  have u9 := forceFalse (fun h => c252 left right h u4 u7)
  have u10 := forceTrue (fun h => c409 left right u1 h u6)
  have u11 := forceFalse (fun h => c224 left right u0 h u6)
  have u12 := forceFalse (fun h => c427 left right h u8 u9)
  have u13 := forceTrue (fun h => c398 left right u5 u10 h)
  have u14 := forceFalse (fun h => c441 left right h u12 u2)
  have u15 := forceTrue (fun h => c450 left right u13 h u11)
  exact c453 left right u15 u14 h1

private theorem c590 : before m (11, 17) = true → before m (14, 17) = false → before m (16, 19) = true → before m (17, 19) = true → before m (2, 18) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c10 left right h5 h2 h)
  have u1 := forceFalse (fun h => c148 left right h u0 h1)
  have u2 := forceFalse (fun h => c12 left right h5 h2 h)
  have u3 := forceTrue (fun h => c7 left right h5 h3 h)
  have u4 := forceTrue (fun h => c484 left right u3 h4 h)
  have u5 := forceTrue (fun h => c483 left right u3 h4 h)
  have u6 := forceTrue (fun h => c481 left right u3 h4 h)
  have u7 := forceTrue (fun h => c57 left right h3 h0 h)
  have u8 := forceTrue (fun h => c123 left right u4 h0 h)
  have u9 := forceFalse (fun h => c14 left right h5 u7 h)
  have u10 := forceFalse (fun h => c127 left right u8 h u1)
  have u11 := forceTrue (fun h => c589 left right h u10 h0 u2 u3 h4)
  have u12 := forceTrue (fun h => c268 left right u11 h h1)
  have u13 := forceTrue (fun h => c78 left right h2 u12 h)
  have u14 := forceTrue (fun h => c272 left right u12 u6 h)
  have u15 := forceFalse (fun h => c587 left right u13 h u9 u5)
  have u16 := forceFalse (fun h => c436 left right u14 h u2)
  exact c469 left right u3 u16 u15

private theorem c591 : before m (9, 12) = true → before m (4, 19) = false → before m (6, 12) = false → before m (8, 12) = false → before m (4, 11) = true → before m (7, 11) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c277 left right h0 h5 h)
  have u1 := forceTrue (fun h => c282 left right h0 h4 h)
  have u2 := forceTrue (fun h => c316 left right u0 h h3)
  have u3 := forceTrue (fun h => c439 left right u1 h h2)
  exact c325 left right u2 u3 h1

private theorem c592 : before m (4, 7) = true → before m (4, 12) = false → before m (4, 19) = false → before m (12, 17) = false → before m (4, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c454 left right h0 h1 h)
  have u1 := forceTrue (fun h => c453 left right h0 h1 h)
  have u2 := forceFalse (fun h => c139 left right u0 h h2)
  have u3 := forceFalse (fun h => c127 left right h u1 h3)
  exact c419 left right h4 u2 u3

private theorem c593 : before m (14, 17) = false → before m (16, 19) = true → before m (17, 19) = true → before m (18, 19) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c12 left right h4 h1 h)
  have u1 := forceFalse (fun h => c10 left right h4 h1 h)
  have u2 := forceFalse (fun h => c5 left right h4 h3 h)
  have u3 := forceTrue (fun h => c7 left right h4 h2 h)
  have u4 := forceTrue (fun h => c483 left right u3 u2 h)
  have u5 := forceTrue (fun h => c482 left right u3 u2 h)
  have u6 := forceTrue (fun h => c481 left right u3 u2 h)
  have u7 := forceTrue (fun h => c9 left right h4 h2 h)
  have u8 := forceTrue (fun h => c8 left right h4 h2 h)
  have u9 := forceFalse (fun h => c1 left right h4 h3 h)
  have u10 := forceFalse (fun h => c148 left right h u1 h0)
  have u11 := forceFalse (fun h => c590 left right h h0 h1 h2 u2 h4)
  have u12 := forceFalse (fun h => c293 left right h u11 u9)
  have u13 := forceTrue (fun h => c240 left right u5 h u11)
  have u14 := forceTrue (fun h => c475 left right u3 h u11)
  have u15 := forceFalse (fun h => c16 left right h4 h u11)
  have u16 := forceTrue (fun h => c300 left right u8 h u11)
  have u17 := forceFalse (fun h => c130 left right u7 h u11)
  have u18 := forceTrue (fun h => c415 left right u6 h u11)
  have u19 := forceFalse (fun h => c292 left right h u12 u15)
  have u20 := forceFalse (fun h => c167 left right u4 u13 h)
  have u21 := forceFalse (fun h => c435 left right h u14 u0)
  have u22 := forceFalse (fun h => c168 left right u4 h u17)
  have u23 := forceFalse (fun h => c173 left right u4 h u17)
  have u24 := forceTrue (fun h => c174 left right u4 u18 h)
  have u25 := forceFalse (fun h => c425 left right h u21 u19)
  have u26 := forceFalse (fun h => c591 left right h u25 u23 u22 u18 u16)
  have u27 := forceFalse (fun h => c441 left right h u25 u26)
  have u28 := forceFalse (fun h => c592 left right h u27 u25 u10 u6)
  have u29 := forceFalse (fun h => c450 left right h u28 u20)
  have u30 := forceFalse (fun h => c398 left right h u24 u29)
  have u31 := forceTrue (fun h => c570 left right u30 u26 h)
  have u32 := forceTrue (fun h => c571 left right u30 u26 h)
  have u33 := forceFalse (fun h => c127 left right h u31 u10)
  have u34 := forceFalse (fun h => c139 left right u32 h u25)
  exact c419 left right u6 u34 u33

private theorem c594 : before m (9, 12) = false → before m (12, 14) = false → before m (2, 14) = false → before m (2, 16) = false → before m (9, 20) = true → before m (4, 20) = true → before m (17, 19) = true → before m (2, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c58 left right h6 h h0)
  have u1 := forceTrue (fun h => c563 left right h h0 h1)
  have u2 := forceTrue (fun h => c570 left right h h0 h1)
  have u3 := forceFalse (fun h => c510 left right h h3 u0)
  have u4 := forceFalse (fun h => c430 left right h u1 h7)
  have u5 := forceFalse (fun h => c252 left right h u1 h2)
  have u6 := forceFalse (fun h => c354 left right h u1 u3)
  have u7 := forceFalse (fun h => c427 left right h u4 u5)
  have u8 := forceTrue (fun h => c409 left right h5 h u6)
  have u9 := forceFalse (fun h => c224 left right h4 h u6)
  have u10 := forceFalse (fun h => c441 left right h u7 h0)
  have u11 := forceTrue (fun h => c398 left right u2 u8 h)
  have u12 := forceFalse (fun h => c453 left right h u10 h1)
  exact c450 left right u11 u12 u9

private theorem c595 : before m (4, 11) = false → before m (9, 12) = true → before m (10, 14) = false → before m (12, 14) = false → before m (13, 20) = true → before m (4, 20) = true → before m (17, 19) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceTrue (fun h => c414 left right h5 h0 h)
  have u1 := forceTrue (fun h => c415 left right h5 h0 h)
  have u2 := forceTrue (fun h => c209 left right u0 h h3)
  have u3 := forceTrue (fun h => c198 left right u0 h1 h)
  have u4 := forceTrue (fun h => c123 left right h4 u1 h)
  have u5 := forceTrue (fun h => c211 left right u2 h1 h)
  have u6 := forceTrue (fun h => c274 left right u3 h h2)
  have u7 := forceTrue (fun h => c56 left right h6 u4 h)
  have u8 := forceFalse (fun h => c126 left right u7 u5 h)
  have u9 := forceFalse (fun h => c287 left right u6 h h0)
  exact c408 left right h5 u9 u8

private theorem c596 : before m (9, 11) = false → before m (9, 12) = true → before m (10, 14) = false → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c239 left right h3 h0 h)
  have u1 := forceFalse (fun h => c274 left right h h0 h2)
  exact c198 left right u0 h1 u1

private theorem c598 : before m (7, 11) = false → before m (9, 11) = true → before m (4, 11) = true → before m (11, 20) = true → before m (17, 19) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c8 left right h5 h4 h)
  have u1 := forceTrue (fun h => c7 left right h5 h4 h)
  have u2 := forceTrue (fun h => c300 left right u0 h0 h)
  have u3 := forceFalse (fun h => c587 left right h1 h h0 h3)
  have u4 := forceTrue (fun h => c57 left right h4 u2 h)
  have u5 := forceTrue (fun h => c469 left right u1 h u3)
  have u6 := forceFalse (fun h => c15 left right h5 u4 h)
  exact c442 left right h2 u5 u6

private theorem c599 : before m (16, 19) = true → before m (17, 19) = true → before m (18, 19) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c5 left right h3 h2 h)
  have u1 := forceTrue (fun h => c7 left right h3 h1 h)
  have u2 := forceTrue (fun h => c484 left right u1 u0 h)
  have u3 := forceTrue (fun h => c483 left right u1 u0 h)
  have u4 := forceTrue (fun h => c482 left right u1 u0 h)
  have u5 := forceTrue (fun h => c481 left right u1 u0 h)
  have u6 := forceTrue (fun h => c9 left right h3 h1 h)
  have u7 := forceFalse (fun h => c12 left right h3 h0 h)
  have u8 := forceTrue (fun h => c593 left right h h0 h1 h2 h3)
  have u9 := forceFalse (fun h => c55 left right h1 u8 h)
  have u10 := forceFalse (fun h => c53 left right h1 u8 h)
  have u11 := forceFalse (fun h => c54 left right h1 u8 h)
  have u12 := forceTrue (fun h => c594 left right h u10 u9 u7 u4 u5 h1 u0)
  have u13 := forceTrue (fun h => c595 left right h u12 u11 u10 u2 u5 h1)
  have u14 := forceTrue (fun h => c596 left right h u12 u11 u4)
  have u15 := forceTrue (fun h => c598 left right h u14 u13 u3 h1 h3)
  have u16 := forceFalse (fun h => c170 left right u3 u15 h)
  have u17 := forceFalse (fun h => c14 left right h3 h u15)
  have u18 := forceTrue (fun h => c468 left right u1 h u16)
  have u19 := forceFalse (fun h => c57 left right h1 h u17)
  have u20 := forceFalse (fun h => c507 left right h u0 u17)
  have u21 := forceFalse (fun h => c423 left right h u18 u20)
  have u22 := forceFalse (fun h => c130 left right u6 h u19)
  have u23 := forceFalse (fun h => c168 left right u3 h u22)
  have u24 := forceFalse (fun h => c173 left right u3 h u22)
  exact c591 left right u12 u21 u24 u23 u13 u15

private theorem c600 : before m (17, 19) = true → before m (18, 19) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c5 left right h2 h1 h)
  have u1 := forceFalse (fun h => c3 left right h2 h1 h)
  have u2 := forceTrue (fun h => c7 left right h2 h0 h)
  have u3 := forceTrue (fun h => c9 left right h2 h0 h)
  have u4 := forceTrue (fun h => c481 left right u2 u0 h)
  have u5 := forceTrue (fun h => c482 left right u2 u0 h)
  have u6 := forceTrue (fun h => c483 left right u2 u0 h)
  have u7 := forceTrue (fun h => c486 left right u2 u0 h)
  have u8 := forceFalse (fun h => c599 left right h h0 h1 h2)
  have u9 := forceTrue (fun h => c60 left right h0 h u8)
  have u10 := forceFalse (fun h => c143 left right h u1 u8)
  have u11 := forceTrue (fun h => c420 left right u4 h u8)
  have u12 := forceTrue (fun h => c244 left right u5 h u8)
  have u13 := forceFalse (fun h => c65 left right u7 h u8)
  have u14 := forceTrue (fun h => c71 left right u7 u9 h)
  have u15 := forceTrue (fun h => c70 left right u7 u11 h)
  have u16 := forceFalse (fun h => c66 left right u7 u12 h)
  have u17 := forceTrue (fun h => c67 left right u7 u12 h)
  have u18 := forceFalse (fun h => c57 left right h0 h u13)
  have u19 := forceFalse (fun h => c507 left right h u0 u13)
  have u20 := forceTrue (fun h => c416 left right u4 h u13)
  have u21 := forceFalse (fun h => c423 left right h u14 u19)
  have u22 := forceTrue (fun h => c598 left right h u17 u20 u6 h0 h2)
  have u23 := forceFalse (fun h => c130 left right u3 h u18)
  have u24 := forceFalse (fun h => c168 left right u6 h u23)
  have u25 := forceFalse (fun h => c173 left right u6 h u23)
  have u26 := forceFalse (fun h => c591 left right h u21 u25 u24 u20 u22)
  have u27 := forceTrue (fun h => c578 left right h u26 u10)
  have u28 := forceTrue (fun h => c571 left right h u26 u10)
  have u29 := forceFalse (fun h => c325 left right u27 h u21)
  have u30 := forceTrue (fun h => c399 left right u28 h u16)
  exact c401 left right u30 u15 u29

private theorem c601 : before m (2, 20) = true → before m (4, 7) = false → before m (6, 19) = false → before m (5, 9) = true → before m (2, 18) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c481 left right h0 h4 h)
  have u1 := forceTrue (fun h => c482 left right h0 h4 h)
  have u2 := forceTrue (fun h => c410 left right u0 h h2)
  have u3 := forceFalse (fun h => c225 left right u1 h h2)
  have u4 := forceFalse (fun h => c401 left right h u2 h1)
  exact c399 left right h3 u4 u3

private theorem c602 : before m (9, 11) = true → before m (14, 19) = false → before m (2, 20) = false → before m (9, 12) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c238 left right h h2 h3)
  have u1 := forceFalse (fun h => c200 left right h h0 u0)
  have u2 := forceFalse (fun h => c275 left right h h3 u1)
  have u3 := forceFalse (fun h => c218 left right h h0 u2)
  have u4 := forceTrue (fun h => c34 left right h4 u3 h)
  have u5 := forceFalse (fun h => c95 left right u4 h u0)
  have u6 := forceTrue (fun h => c102 left right u4 h2 h)
  have u7 := forceTrue (fun h => c288 left right h0 u5 h)
  exact c73 left right u7 u6 h1

private theorem c603 : before m (6, 9) = false → before m (9, 18) = false → before m (2, 20) = false → before m (9, 12) = false → before m (17, 19) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c238 left right h h2 h3)
  have u1 := forceFalse (fun h => c115 left right h h0 h1)
  have u2 := forceFalse (fun h => c110 left right h u1 h4)
  have u3 := forceFalse (fun h => c602 left right h u2 h2 h3 h5)
  have u4 := forceTrue (fun h => c573 left right h0 u3 h)
  have u5 := forceFalse (fun h => c165 left right u4 h u0)
  have u6 := forceFalse (fun h => c176 left right u4 h h2)
  have u7 := forceTrue (fun h => c574 left right h0 u5 h)
  have u8 := forceTrue (fun h => c567 left right u6 h h4)
  exact c73 left right u7 u8 u2

private theorem c604 : before m (7, 11) = true → before m (11, 20) = true → before m (9, 11) = false → before m (7, 20) = false → before m (6, 9) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c170 left right h1 h0 h)
  have u1 := forceTrue (fun h => c320 left right h0 h4 h)
  have u2 := forceFalse (fun h => c376 left right h u0 h3)
  exact c372 left right u1 u2 h2

private theorem c605 : before m (11, 20) = true → before m (11, 15) = false → before m (9, 11) = false → before m (1, 9) = true → before m (6, 9) = true → before m (6, 20) = false → before m (2, 20) = false → before m (2, 4) = true → before m (4, 7) = false → before m (5, 9) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have u0 := forceTrue (fun h => c384 left right h4 h h5)
  have u1 := forceFalse (fun h => c299 left right h h4 h5)
  have u2 := forceFalse (fun h => c177 left right h0 h h5)
  have u3 := forceFalse (fun h => c551 left right h u2 h10)
  have u4 := forceFalse (fun h => c514 left right h h3 u3)
  have u5 := forceFalse (fun h => c462 left right h h7 u4)
  have u6 := forceFalse (fun h => c395 left right h u0 u5)
  have u7 := forceFalse (fun h => c367 left right h h9 u6)
  have u8 := forceFalse (fun h => c214 left right h u7 h1)
  have u9 := forceFalse (fun h => c604 left right h h0 h2 u1 h4)
  have u10 := forceFalse (fun h => c518 left right h h6 u9)
  have u11 := forceTrue (fun h => c569 left right h u9 u8)
  have u12 := forceFalse (fun h => c527 left right h u10 h1)
  have u13 := forceTrue (fun h => c465 left right u11 h7 h)
  exact c524 left right u13 u12 h8

private theorem c606 : before m (7, 11) = false → before m (11, 20) = false → before m (4, 10) = false → before m (2, 20) = false → before m (2, 4) = true → before m (4, 7) = false → before m (2, 9) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c518 left right h h3 h0)
  have u1 := forceFalse (fun h => c528 left right h u0 h1)
  have u2 := forceTrue (fun h => c522 left right h6 u1 h)
  have u3 := forceFalse (fun h => c524 left right h u1 h5)
  have u4 := forceFalse (fun h => c373 left right h u2 h2)
  have u5 := forceFalse (fun h => c465 left right h h4 u3)
  have u6 := forceTrue (fun h => c576 left right u4 h h1)
  exact c219 left right u6 u5 h0

private theorem c607 : before m (7, 11) = true → before m (9, 11) = false → before m (6, 9) = true → before m (2, 20) = false → before m (2, 9) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c403 left right h h4 h3)
  have u1 := forceFalse (fun h => c444 left right h u0 h1)
  have u2 := forceTrue (fun h => c320 left right h0 h2 h)
  have u3 := forceTrue (fun h => c321 left right h0 h4 h)
  have u4 := forceTrue (fun h => c372 left right u2 h h1)
  have u5 := forceTrue (fun h => c516 left right u3 h u1)
  exact c375 left right u4 u5 h3

private theorem c608 : before m (14, 18) = true → before m (11, 15) = true → before m (12, 18) = false → before m (18, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c37 left right h3 h0 h)
  have u1 := forceTrue (fun h => c112 left right h0 h1 h)
  exact c188 left right u1 u0 h2

private theorem c609 : before m (9, 11) = false → before m (9, 12) = false → before m (18, 19) = true → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c5 left right h4 h2 h)
  have u1 := forceFalse (fun h => c600 left right h h2 h4)
  have u2 := forceFalse (fun h => c508 left right h u0 u1)
  have u3 := forceFalse (fun h => c3 left right h4 h2 h)
  have u4 := forceFalse (fun h => c144 left right h u3 u1)
  have u5 := forceTrue (fun h => c564 left right h h1 u4)
  have u6 := forceFalse (fun h => c342 left right h u5 u2)
  have u7 := forceTrue (fun h => c571 left right h h1 u4)
  have u8 := forceTrue (fun h => c578 left right h h1 u4)
  have u9 := forceFalse (fun h => c422 left right h u5 u2)
  have u10 := forceFalse (fun h => c325 left right u8 h u9)
  have u11 := forceFalse (fun h => c601 left right h u10 u6 u7 u0)
  have u12 := forceFalse (fun h => c238 left right h u11 h1)
  have u13 := forceFalse (fun h => c41 left right h3 h u12)
  have u14 := forceTrue (fun h => c603 left right h u13 u11 h1 u1 h4)
  have u15 := forceTrue (fun h => c382 left right u14 h u6)
  have u16 := forceFalse (fun h => c403 left right h u5 u11)
  have u17 := forceFalse (fun h => c22 left right h4 h u16)
  have u18 := forceFalse (fun h => c329 left right h u5 u11)
  have u19 := forceTrue (fun h => c521 left right u5 h u9)
  have u20 := forceFalse (fun h => c607 left right h h0 u14 u11 u5)
  have u21 := forceTrue (fun h => c606 left right u20 h u17 u11 u19 u10 u5)
  have u22 := forceFalse (fun h => c176 left right u21 h u11)
  have u23 := forceTrue (fun h => c605 left right u21 h h0 u15 u14 u18 u11 u19 u10 u7 h1)
  have u24 := forceTrue (fun h => c567 left right u22 h u1)
  have u25 := forceTrue (fun h => c30 left right h4 u22 h)
  have u26 := forceFalse (fun h => c608 left right h u23 u3 h3)
  have u27 := forceFalse (fun h => c99 left right u25 h u11)
  have u28 := forceTrue (fun h => c104 left right u25 u26 h)
  have u29 := forceFalse (fun h => c110 left right h u26 u1)
  have u30 := forceFalse (fun h => c354 left right h u5 u27)
  have u31 := forceFalse (fun h => c73 left right h u24 u29)
  have u32 := forceFalse (fun h => c306 left right h u14 u30)
  have u33 := forceTrue (fun h => c103 left right u25 h u31)
  have u34 := forceFalse (fun h => c119 left right u24 h u32)
  have u35 := forceFalse (fun h => c61 left right u28 u33 h)
  have u36 := forceTrue (fun h => c122 left right u33 u23 h)
  have u37 := forceFalse (fun h => c511 left right h u11 u34)
  have u38 := forceTrue (fun h => c194 left right u36 u35 h)
  have u39 := forceFalse (fun h => c152 left right u38 h u37)
  have u40 := forceTrue (fun h => c155 left right u38 h u34)
  have u41 := forceFalse (fun h => c524 left right h u39 u10)
  exact c465 left right u40 u19 u41

private theorem c610 : before m (9, 12) = false → before m (18, 19) = true → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c5 left right h3 h1 h)
  have u1 := forceFalse (fun h => c600 left right h h1 h3)
  have u2 := forceFalse (fun h => c508 left right h u0 u1)
  have u3 := forceFalse (fun h => c3 left right h3 h1 h)
  have u4 := forceFalse (fun h => c144 left right h u3 u1)
  have u5 := forceTrue (fun h => c578 left right h h0 u4)
  have u6 := forceTrue (fun h => c564 left right h h0 u4)
  have u7 := forceTrue (fun h => c571 left right h h0 u4)
  have u8 := forceFalse (fun h => c422 left right h u6 u2)
  have u9 := forceFalse (fun h => c342 left right h u6 u2)
  have u10 := forceFalse (fun h => c325 left right u5 h u8)
  have u11 := forceFalse (fun h => c601 left right h u10 u9 u7 u0)
  have u12 := forceFalse (fun h => c238 left right h u11 h0)
  have u13 := forceFalse (fun h => c41 left right h2 h u12)
  have u14 := forceTrue (fun h => c609 left right h h0 h1 h2 h3)
  have u15 := forceFalse (fun h => c114 left right h u14 u13)
  have u16 := forceTrue (fun h => c602 left right u14 h u11 h0 h3)
  exact c110 left right u16 u15 u1

private theorem c611 : before m (2, 6) = true → before m (11, 14) = false → before m (14, 16) = true → before m (2, 11) = false → before m (2, 16) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c527 left right h0 h3 h)
  have u1 := forceFalse (fun h => c152 left right h h0 h4)
  have u2 := forceTrue (fun h => c122 left right h2 u0 h)
  exact c194 left right u2 h1 u1

private theorem c614 : before m (6, 12) = true → before m (6, 19) = false → before m (6, 16) = false → before m (9, 17) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c250 left right h h0 h1)
  have u1 := forceFalse (fun h => c271 left right h h0 h2)
  have u2 := forceFalse (fun h => c76 left right h h3 u0)
  exact c244 left right h4 u1 u2

private theorem c615 : before m (9, 16) = false → before m (9, 17) = true → before m (9, 20) = true → before m (15, 19) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c244 left right h2 h0 h)
  have u1 := forceTrue (fun h => c269 left right h1 h0 h)
  exact c72 left right u0 u1 h3

private theorem c616 : before m (11, 12) = false → before m (16, 19) = true → before m (18, 19) = true → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c5 left right h4 h2 h)
  have u1 := forceFalse (fun h => c600 left right h h2 h4)
  have u2 := forceTrue (fun h => c610 left right h h2 h3 h4)
  have u3 := forceTrue (fun h => c284 left right u2 h u1)
  have u4 := forceTrue (fun h => c76 left right h1 u3 h)
  have u5 := forceTrue (fun h => c257 left right u4 h u1)
  have u6 := forceFalse (fun h => c262 left right u5 h u0)
  have u7 := forceFalse (fun h => c4 left right h4 h2 h)
  have u8 := forceFalse (fun h => c305 left right h u7 u1)
  have u9 := forceFalse (fun h => c2 left right h4 h2 h)
  have u10 := forceFalse (fun h => c88 left right h u9 u1)
  have u11 := forceTrue (fun h => c18 left right h4 u2 h)
  have u12 := forceTrue (fun h => c615 left right h u3 u11 u10)
  have u13 := forceFalse (fun h => c77 left right h1 u12 h)
  have u14 := forceFalse (fun h => c348 left right h u13 u8)
  have u15 := forceFalse (fun h => c249 left right u4 h u14)
  have u16 := forceFalse (fun h => c11 left right h4 h1 h)
  have u17 := forceFalse (fun h => c270 left right u12 h u16)
  have u18 := forceFalse (fun h => c72 left right h1 h u10)
  have u19 := forceTrue (fun h => c83 left right h1 h u1)
  have u20 := forceFalse (fun h => c12 left right h4 h1 h)
  have u21 := forceFalse (fun h => c10 left right h4 h1 h)
  have u22 := forceFalse (fun h => c474 left right h u6 h0)
  have u23 := forceTrue (fun h => c569 left right h u17 h0)
  have u24 := forceFalse (fun h => c233 left right u11 h u22)
  have u25 := forceTrue (fun h => c567 left right u24 h u1)
  have u26 := forceTrue (fun h => c84 left right u19 u25 h)
  have u27 := forceTrue (fun h => c121 left right u25 h u18)
  have u28 := forceFalse (fun h => c37 left right h3 u26 h)
  have u29 := forceFalse (fun h => c611 left right h u28 u27 u6 u20)
  have u30 := forceFalse (fun h => c461 left right h u29 u15)
  have u31 := forceFalse (fun h => c459 left right h u30 u21)
  have u32 := forceFalse (fun h => c434 left right h u23 u31)
  have u33 := forceFalse (fun h => c272 left right u12 h u32)
  have u34 := forceFalse (fun h => c23 left right h4 h u33)
  have u35 := forceTrue (fun h => c28 left right h4 h u33)
  have u36 := forceFalse (fun h => c524 left right h u29 u34)
  exact c465 left right u23 u35 u36

private theorem c617 : before m (16, 19) = true → before m (18, 19) = true → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c2 left right h3 h1 h)
  have u1 := forceFalse (fun h => c600 left right h h1 h3)
  have u2 := forceFalse (fun h => c88 left right h u0 u1)
  have u3 := forceTrue (fun h => c610 left right h h1 h2 h3)
  have u4 := forceTrue (fun h => c18 left right h3 u3 h)
  have u5 := forceTrue (fun h => c284 left right u3 h u1)
  have u6 := forceTrue (fun h => c615 left right h u5 u4 u2)
  have u7 := forceFalse (fun h => c4 left right h3 h1 h)
  have u8 := forceFalse (fun h => c305 left right h u7 u1)
  have u9 := forceFalse (fun h => c3 left right h3 h1 h)
  have u10 := forceTrue (fun h => c83 left right h0 h u1)
  have u11 := forceFalse (fun h => c77 left right h0 u6 h)
  have u12 := forceTrue (fun h => c76 left right h0 u5 h)
  have u13 := forceFalse (fun h => c348 left right h u11 u8)
  have u14 := forceFalse (fun h => c250 left right u12 h u13)
  have u15 := forceFalse (fun h => c249 left right u12 h u13)
  have u16 := forceTrue (fun h => c616 left right h h0 h1 h2 h3)
  have u17 := forceTrue (fun h => c214 left right u16 u14 h)
  have u18 := forceFalse (fun h => c608 left right h u17 u9 h2)
  have u19 := forceFalse (fun h => c84 left right u10 h u18)
  have u20 := forceTrue (fun h => c567 left right h u19 u1)
  have u21 := forceTrue (fun h => c584 left right h u19 u1)
  have u22 := forceTrue (fun h => c512 left right u20 h u15)
  exact c162 left right u21 u3 u22

private theorem c618 : before m (14, 17) = false → before m (6, 14) = false → before m (9, 12) = true → before m (17, 19) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c567 left right h h0 h3)
  have u1 := forceTrue (fun h => c584 left right h h0 h3)
  have u2 := forceTrue (fun h => c512 left right u0 h h1)
  exact c162 left right u1 h2 u2

private theorem c619 : before m (2, 14) = true → before m (6, 14) = false → before m (11, 12) = true → before m (16, 19) = false → before m (9, 16) = true → before m (9, 20) = true → before m (2, 19) = false → before m (2, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceTrue (fun h => c233 left right h5 h0 h)
  have u1 := forceFalse (fun h => c183 left right h h0 h6)
  have u2 := forceTrue (fun h => c485 left right u0 h7 h)
  have u3 := forceTrue (fun h => c486 left right u0 h7 h)
  have u4 := forceFalse (fun h => c92 left right u2 h u1)
  have u5 := forceTrue (fun h => c103 left right u2 h h3)
  have u6 := forceFalse (fun h => c62 left right u3 h h2)
  have u7 := forceFalse (fun h => c194 left right h u4 u6)
  have u8 := forceFalse (fun h => c357 left right h h1 u6)
  have u9 := forceFalse (fun h => c122 left right u5 h u7)
  have u10 := forceFalse (fun h => c271 left right h4 h u8)
  exact c214 left right h2 u10 u9

private theorem c620 : before m (16, 20) = true → before m (14, 16) = true → before m (6, 14) = false → before m (11, 12) = true → before m (9, 16) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c61 left right h0 h1 h)
  have u1 := forceFalse (fun h => c62 left right h0 h h3)
  have u2 := forceFalse (fun h => c194 left right h u0 u1)
  have u3 := forceFalse (fun h => c357 left right h h2 u1)
  have u4 := forceFalse (fun h => c122 left right h1 h u2)
  have u5 := forceFalse (fun h => c271 left right h4 h u3)
  exact c214 left right h3 u5 u4

private theorem c621 : before m (6, 14) = false → before m (11, 12) = true → before m (18, 19) = true → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c617 left right h h2 h3 h4)
  have u1 := forceFalse (fun h => c2 left right h4 h2 h)
  have u2 := forceFalse (fun h => c600 left right h h2 h4)
  have u3 := forceFalse (fun h => c88 left right h u1 u2)
  have u4 := forceTrue (fun h => c610 left right h h2 h3 h4)
  have u5 := forceTrue (fun h => c18 left right h4 u4 h)
  have u6 := forceTrue (fun h => c284 left right u4 h u2)
  have u7 := forceTrue (fun h => c615 left right h u6 u5 u3)
  have u8 := forceFalse (fun h => c5 left right h4 h2 h)
  have u9 := forceFalse (fun h => c508 left right h u8 u2)
  have u10 := forceFalse (fun h => c3 left right h4 h2 h)
  have u11 := forceFalse (fun h => c144 left right h u10 u2)
  have u12 := forceFalse (fun h => c619 left right h h0 h1 u0 u7 u5 u9 u8)
  have u13 := forceTrue (fun h => c30 left right h4 u12 h)
  have u14 := forceTrue (fun h => c566 left right u12 h u0)
  have u15 := forceFalse (fun h => c620 left right h u14 h0 h1 u7)
  have u16 := forceFalse (fun h => c132 left right h u11 u15)
  have u17 := forceTrue (fun h => c104 left right u13 h u15)
  have u18 := forceFalse (fun h => c90 left right u13 h u16)
  have u19 := forceFalse (fun h => c608 left right u17 h u10 h3)
  have u20 := forceFalse (fun h => c357 left right h h0 u18)
  have u21 := forceTrue (fun h => c214 left right h1 h u19)
  exact c271 left right u7 u21 u20

private theorem c622 : before m (2, 14) = false → before m (6, 14) = true → before m (9, 12) = true → before m (7, 19) = false → before m (17, 19) = false → before m (2, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c508 left right h h5 h4)
  have u1 := forceFalse (fun h => c312 left right h h0 h3)
  have u2 := forceTrue (fun h => c363 left right h1 h0 h)
  have u3 := forceTrue (fun h => c364 left right h1 h u1)
  have u4 := forceFalse (fun h => c341 left right u2 h u0)
  have u5 := forceTrue (fun h => c347 left right u2 u4 h)
  have u6 := forceFalse (fun h => c258 left right h u3 h5)
  have u7 := forceTrue (fun h => c179 left right u5 h2 h)
  exact c257 left right u7 u6 h4

private theorem c623 : before m (6, 14) = true → before m (9, 20) = true → before m (9, 12) = true → before m (7, 19) = false → before m (17, 19) = false → before m (2, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c508 left right h h5 h4)
  have u1 := forceTrue (fun h => c622 left right h h0 h2 h3 h4 h5)
  have u2 := forceTrue (fun h => c233 left right h1 u1 h)
  have u3 := forceFalse (fun h => c183 left right h u1 u0)
  have u4 := forceTrue (fun h => c483 left right u2 h5 h)
  have u5 := forceTrue (fun h => c485 left right u2 h5 h)
  have u6 := forceFalse (fun h => c92 left right u5 h u3)
  exact c172 left right u4 h0 u6

private theorem c624 : before m (2, 14) = true → before m (1, 9) = false → before m (11, 12) = false → before m (6, 14) = false → before m (9, 20) = true → before m (9, 12) = true → before m (2, 19) = false → before m (2, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceTrue (fun h => c233 left right h4 h0 h)
  have u1 := forceTrue (fun h => c512 left right h0 h h3)
  have u2 := forceFalse (fun h => c183 left right h h0 h6)
  have u3 := forceTrue (fun h => c481 left right u0 h7 h)
  have u4 := forceTrue (fun h => c483 left right u0 h7 h)
  have u5 := forceFalse (fun h => c422 left right h u1 h6)
  have u6 := forceFalse (fun h => c519 left right u1 h h1)
  have u7 := forceTrue (fun h => c416 left right u3 h u2)
  have u8 := forceFalse (fun h => c168 left right u4 h h2)
  have u9 := forceFalse (fun h => c173 left right u4 h h2)
  have u10 := forceTrue (fun h => c557 left right u6 h h2)
  exact c591 left right h5 u5 u9 u8 u7 u10

private theorem c625 : before m (2, 20) = true → before m (11, 19) = false → before m (1, 9) = false → before m (11, 12) = false → before m (16, 19) = false → before m (9, 12) = true → before m (2, 19) = false → before m (2, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceTrue (fun h => c481 left right h0 h7 h)
  have u1 := forceTrue (fun h => c483 left right h0 h7 h)
  have u2 := forceTrue (fun h => c474 left right h0 h h3)
  have u3 := forceTrue (fun h => c420 left right u0 h h4)
  have u4 := forceTrue (fun h => c416 left right u0 h h1)
  have u5 := forceFalse (fun h => c168 left right u1 h h3)
  have u6 := forceFalse (fun h => c173 left right u1 h h3)
  have u7 := forceTrue (fun h => c435 left right u3 u2 h)
  have u8 := forceFalse (fun h => c279 left right h5 h u6)
  have u9 := forceFalse (fun h => c421 left right h u7 h6)
  have u10 := forceTrue (fun h => c517 left right u2 h u8)
  have u11 := forceFalse (fun h => c591 left right h5 u9 u6 u5 u4 h)
  have u12 := forceFalse (fun h => c519 left right u10 h h2)
  exact c557 left right u12 u11 h3

private theorem c626 : before m (4, 20) = true → before m (3, 7) = true → before m (5, 11) = false → before m (3, 14) = false → before m (1, 20) = false → before m (14, 20) = true → before m (16, 19) = false → before m (12, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceTrue (fun h => c420 left right h0 h h6)
  have u1 := forceFalse (fun h => c407 left right h0 h h4)
  have u2 := forceTrue (fun h => c434 left right u0 h1 h)
  have u3 := forceTrue (fun h => c459 left right u2 h3 h)
  have u4 := forceFalse (fun h => c111 left right h u3 h7)
  have u5 := forceTrue (fun h => c154 left right u3 u1 h)
  have u6 := forceTrue (fun h => c104 left right h5 u4 h)
  exact c69 left right u6 u5 h2

private theorem c627 : before m (11, 20) = true → before m (3, 14) = false → before m (2, 6) = false → before m (1, 20) = false → before m (5, 9) = false → before m (7, 9) = false → before m (14, 20) = true → before m (11, 12) = false → before m (16, 19) = false → before m (9, 12) = true → before m (12, 18) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c168 left right h0 h h7)
  have u1 := forceFalse (fun h => c173 left right h0 h h7)
  have u2 := forceFalse (fun h => c276 left right h9 h u0)
  have u3 := forceFalse (fun h => c396 left right h h4 u1)
  have u4 := forceFalse (fun h => c322 left right h h5 u2)
  have u5 := forceFalse (fun h => c280 left right h9 h u3)
  have u6 := forceTrue (fun h => c569 left right h u4 h7)
  have u7 := forceFalse (fun h => c626 left right h u6 u5 h1 h3 h6 h8 h10)
  have u8 := forceFalse (fun h => c23 left right h11 h u7)
  have u9 := forceTrue (fun h => c28 left right h11 h u7)
  have u10 := forceFalse (fun h => c524 left right h h2 u8)
  exact c465 left right u6 u9 u10

private theorem c628 : before m (4, 20) = false → before m (3, 7) = true → before m (2, 6) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c23 left right h3 h h0)
  have u1 := forceTrue (fun h => c28 left right h3 h h0)
  have u2 := forceFalse (fun h => c524 left right h h2 u0)
  exact c465 left right h1 u1 u2

private theorem c629 : before m (3, 7) = true → before m (3, 14) = false → before m (2, 6) = false → before m (1, 20) = false → before m (5, 9) = false → before m (14, 20) = true → before m (16, 19) = false → before m (9, 12) = true → before m (12, 18) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have u0 := forceTrue (fun h => c628 left right h h0 h2 h9)
  have u1 := forceTrue (fun h => c420 left right u0 h h6)
  have u2 := forceTrue (fun h => c626 left right u0 h0 h h1 h3 h5 h6 h8)
  have u3 := forceTrue (fun h => c434 left right u1 h0 h)
  have u4 := forceTrue (fun h => c280 left right h7 u2 h)
  have u5 := forceTrue (fun h => c459 left right u3 h1 h)
  have u6 := forceTrue (fun h => c396 left right u4 h4 h)
  have u7 := forceFalse (fun h => c111 left right h u5 h8)
  have u8 := forceFalse (fun h => c64 left right h u5 u6)
  exact c104 left right h5 u7 u8

private theorem c630 : before m (11, 19) = false → before m (7, 14) = false → before m (1, 18) = false → before m (11, 12) = false → before m (6, 14) = false → before m (16, 19) = false → before m (9, 16) = true → before m (9, 12) = true → before m (2, 19) = false → before m (2, 18) = false → before m (12, 18) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceTrue (fun h => c18 left right h11 h7 h)
  have u1 := forceFalse (fun h => c542 left right h h2 h8)
  have u2 := forceFalse (fun h => c237 left right u0 h u1)
  have u3 := forceFalse (fun h => c624 left right h u2 h3 h4 u0 h7 h8 h9)
  have u4 := forceTrue (fun h => c566 left right u3 h h5)
  have u5 := forceTrue (fun h => c30 left right h11 u3 h)
  have u6 := forceFalse (fun h => c92 left right u5 h h0)
  have u7 := forceFalse (fun h => c625 left right h h0 u2 h3 h5 h7 h8 h9)
  have u8 := forceFalse (fun h => c220 left right u0 h u7)
  have u9 := forceFalse (fun h => c226 left right u0 h u7)
  have u10 := forceFalse (fun h => c232 left right u0 h u7)
  have u11 := forceFalse (fun h => c234 left right u0 h u7)
  have u12 := forceFalse (fun h => c532 left right h h2 u7)
  have u13 := forceFalse (fun h => c546 left right h u2 u10)
  have u14 := forceFalse (fun h => c611 left right h u6 u4 u11 u10)
  have u15 := forceFalse (fun h => c461 left right h u14 h4)
  have u16 := forceFalse (fun h => c629 left right h u15 u14 u12 u9 u5 h5 h7 h10 h11)
  have u17 := forceTrue (fun h => c569 left right u16 h h3)
  have u18 := forceTrue (fun h => c270 left right h6 u17 h)
  have u19 := forceTrue (fun h => c277 left right h7 u17 h)
  have u20 := forceTrue (fun h => c308 left right u18 h1 h)
  have u21 := forceTrue (fun h => c316 left right u19 u8 h)
  exact c151 left right u20 u21 u13

private theorem c631 : before m (18, 19) = true → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c2 left right h2 h0 h)
  have u1 := forceFalse (fun h => c3 left right h2 h0 h)
  have u2 := forceFalse (fun h => c4 left right h2 h0 h)
  have u3 := forceFalse (fun h => c5 left right h2 h0 h)
  have u4 := forceFalse (fun h => c600 left right h h0 h2)
  have u5 := forceFalse (fun h => c88 left right h u0 u4)
  have u6 := forceFalse (fun h => c144 left right h u1 u4)
  have u7 := forceFalse (fun h => c305 left right h u2 u4)
  have u8 := forceFalse (fun h => c508 left right h u3 u4)
  have u9 := forceTrue (fun h => c610 left right h h0 h1 h2)
  have u10 := forceTrue (fun h => c18 left right h2 u9 h)
  have u11 := forceTrue (fun h => c284 left right u9 h u4)
  have u12 := forceTrue (fun h => c615 left right h u11 u10 u5)
  have u13 := forceFalse (fun h => c617 left right h h0 h1 h2)
  have u14 := forceFalse (fun h => c623 left right h u10 u9 u7 u4 u3)
  have u15 := forceFalse (fun h => c223 left right u10 h u14)
  have u16 := forceFalse (fun h => c621 left right u14 h h0 h1 h2)
  have u17 := forceFalse (fun h => c348 left right h u15 u7)
  have u18 := forceFalse (fun h => c50 left right h0 h u17)
  have u19 := forceFalse (fun h => c542 left right h u18 u8)
  have u20 := forceFalse (fun h => c237 left right u10 h u19)
  have u21 := forceFalse (fun h => c624 left right h u20 u16 u14 u10 u9 u8 u3)
  have u22 := forceTrue (fun h => c30 left right h2 u21 h)
  have u23 := forceFalse (fun h => c312 left right h u21 u7)
  have u24 := forceTrue (fun h => c630 left right h u23 u18 u16 u14 u13 u12 u9 u8 u3 u1 h2)
  have u25 := forceFalse (fun h => c65 left right h u24 u13)
  have u26 := forceTrue (fun h => c186 left right u24 h u6)
  have u27 := forceTrue (fun h => c104 left right u22 h u25)
  exact c113 left right u27 u26 u18

private theorem c632 : before m (11, 14) = true → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c631 left right h h1 h2)
  have u1 := forceFalse (fun h => c39 left right h1 h u0)
  have u2 := forceFalse (fun h => c43 left right h1 h u0)
  have u3 := forceFalse (fun h => c47 left right h1 h u0)
  have u4 := forceFalse (fun h => c92 left right h h0 u1)
  have u5 := forceTrue (fun h => c207 left right h0 h u1)
  have u6 := forceTrue (fun h => c206 left right h0 h u1)
  have u7 := forceTrue (fun h => c210 left right h0 u1 h)
  have u8 := forceFalse (fun h => c135 left right h h0 u1)
  have u9 := forceTrue (fun h => c33 left right h2 h u4)
  have u10 := forceFalse (fun h => c249 left right h u5 u2)
  have u11 := forceFalse (fun h => c163 left right u7 h u10)
  have u12 := forceTrue (fun h => c578 left right h u11 u8)
  have u13 := forceTrue (fun h => c564 left right h u11 u8)
  have u14 := forceTrue (fun h => c365 left right u5 h u11)
  have u15 := forceFalse (fun h => c221 left right h u12 u4)
  have u16 := forceTrue (fun h => c382 left right u14 h u2)
  have u17 := forceFalse (fun h => c199 left right h0 h u14)
  have u18 := forceFalse (fun h => c19 left right h2 h u15)
  have u19 := forceFalse (fun h => c498 left right h u16 u3)
  have u20 := forceFalse (fun h => c422 left right h u13 u19)
  have u21 := forceFalse (fun h => c487 left right h u19 u15)
  have u22 := forceTrue (fun h => c521 left right u13 h u20)
  have u23 := forceFalse (fun h => c311 left right u9 h u20)
  have u24 := forceFalse (fun h => c447 left right h u20 u18)
  have u25 := forceFalse (fun h => c176 left right h u6 u21)
  have u26 := forceFalse (fun h => c607 left right h u17 u14 u21 u13)
  exact c606 left right u26 u25 u24 u21 u22 u23 u13

private theorem c633 : before m (9, 12) = false → before m (7, 12) = true → before m (10, 14) = true → before m (6, 14) = true → before m (11, 14) = false → before m (6, 19) = false → before m (1, 19) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c172 left right h h3 h4)
  have u1 := forceTrue (fun h => c365 left right h3 h h0)
  have u2 := forceFalse (fun h => c275 left right h h0 h4)
  have u3 := forceFalse (fun h => c241 left right h h0 u0)
  have u4 := forceTrue (fun h => c318 left right h1 h h0)
  have u5 := forceTrue (fun h => c382 left right u1 h h5)
  have u6 := forceTrue (fun h => c383 left right u1 h h5)
  have u7 := forceFalse (fun h => c218 left right h2 h u2)
  have u8 := forceTrue (fun h => c607 left right u4 u7 u1 h u6)
  have u9 := forceFalse (fun h => c498 left right h u5 h6)
  exact c487 left right u8 u9 u3

private theorem c634 : before m (6, 14) = true → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c632 left right h h1 h2)
  have u1 := forceFalse (fun h => c631 left right h h1 h2)
  have u2 := forceFalse (fun h => c43 left right h1 h u1)
  have u3 := forceFalse (fun h => c47 left right h1 h u1)
  have u4 := forceTrue (fun h => c363 left right h0 h u2)
  have u5 := forceFalse (fun h => c97 left right h h0 u2)
  have u6 := forceFalse (fun h => c249 left right h h0 u2)
  have u7 := forceTrue (fun h => c362 left right h0 h u0)
  have u8 := forceTrue (fun h => c33 left right h2 h u5)
  have u9 := forceTrue (fun h => c34 left right h2 h u5)
  have u10 := forceTrue (fun h => c314 left right u8 h u0)
  have u11 := forceTrue (fun h => c633 left right h u10 u9 h0 u0 u2 u3)
  have u12 := forceTrue (fun h => c18 left right h2 u11 h)
  have u13 := forceFalse (fun h => c163 left right h u11 u6)
  have u14 := forceTrue (fun h => c245 left right u12 h u1)
  have u15 := forceFalse (fun h => c235 left right u12 h u5)
  have u16 := forceTrue (fun h => c233 left right u12 u4 h)
  have u17 := forceTrue (fun h => c262 left right u14 u7 h)
  have u18 := forceFalse (fun h => c502 left right h u15 u2)
  have u19 := forceFalse (fun h => c120 left right h u16 u5)
  have u20 := forceFalse (fun h => c59 left right h u17 u18)
  exact c584 left right u13 u19 u20

private theorem c635 : before m (14, 20) = false → before m (9, 20) = true → before m (6, 14) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c30 left right h3 h h0)
  have u1 := forceFalse (fun h => c235 left right h1 h h0)
  exact c512 left right u0 u1 h2

private theorem c636 : before m (2, 20) = true → before m (2, 14) = false → before m (2, 9) = false → before m (9, 12) = true → before m (11, 12) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c474 left right h0 h h4)
  have u1 := forceTrue (fun h => c479 left right h0 h1 h)
  have u2 := forceTrue (fun h => c517 left right u0 h2 h)
  have u3 := forceFalse (fun h => c173 left right u1 h h4)
  exact c279 left right h3 u2 u3

private theorem c637 : before m (11, 20) = true → before m (2, 6) = false → before m (1, 20) = false → before m (5, 9) = false → before m (7, 9) = false → before m (12, 19) = false → before m (3, 14) = false → before m (14, 20) = true → before m (9, 12) = true → before m (11, 12) = false → before m (16, 19) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c168 left right h0 h h9)
  have u1 := forceFalse (fun h => c173 left right h0 h h9)
  have u2 := forceTrue (fun h => c627 left right h0 h6 h1 h2 h3 h4 h7 h9 h10 h8 h h11)
  have u3 := forceFalse (fun h => c276 left right h8 h u0)
  have u4 := forceFalse (fun h => c396 left right h h3 u1)
  have u5 := forceTrue (fun h => c89 left right h7 u2 h)
  have u6 := forceFalse (fun h => c322 left right h h4 u3)
  have u7 := forceFalse (fun h => c280 left right h8 h u4)
  have u8 := forceTrue (fun h => c132 left right u5 h5 h)
  have u9 := forceTrue (fun h => c569 left right h u6 h9)
  have u10 := forceFalse (fun h => c69 left right u8 h u7)
  have u11 := forceTrue (fun h => c628 left right h u9 h1 h11)
  have u12 := forceTrue (fun h => c420 left right u11 h h10)
  have u13 := forceFalse (fun h => c407 left right u11 h h2)
  have u14 := forceTrue (fun h => c434 left right u12 u9 h)
  have u15 := forceFalse (fun h => c154 left right h u13 u10)
  exact c459 left right u14 h6 u15

private theorem c638 : before m (6, 12) = false → before m (2, 6) = false → before m (1, 20) = false → before m (5, 9) = false → before m (7, 9) = false → before m (12, 19) = false → before m (3, 14) = false → before m (14, 20) = true → before m (9, 12) = true → before m (11, 12) = false → before m (16, 19) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c637 left right h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
  have u1 := forceFalse (fun h => c279 left right h8 h h0)
  have u2 := forceFalse (fun h => c396 left right h h3 h0)
  have u3 := forceFalse (fun h => c290 left right h u1 u0)
  have u4 := forceFalse (fun h => c280 left right h8 h u2)
  have u5 := forceFalse (fun h => c296 left right h h0 u3)
  have u6 := forceFalse (fun h => c276 left right h8 h u5)
  have u7 := forceFalse (fun h => c322 left right h h4 u6)
  have u8 := forceTrue (fun h => c569 left right h u7 h9)
  have u9 := forceTrue (fun h => c628 left right h u8 h1 h11)
  have u10 := forceTrue (fun h => c629 left right u8 h6 h1 h2 h3 h7 h10 h8 h h11)
  have u11 := forceTrue (fun h => c420 left right u9 h h10)
  have u12 := forceFalse (fun h => c407 left right u9 h h2)
  have u13 := forceTrue (fun h => c89 left right h7 u10 h)
  have u14 := forceTrue (fun h => c434 left right u11 u8 h)
  have u15 := forceTrue (fun h => c132 left right u13 h5 h)
  have u16 := forceTrue (fun h => c459 left right u14 h6 h)
  have u17 := forceFalse (fun h => c69 left right u15 h u4)
  exact c154 left right u16 u12 u17

private theorem c639 : before m (2, 20) = false → before m (9, 12) = true → before m (11, 12) = false → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c631 left right h h3 h4)
  have u1 := forceFalse (fun h => c44 left right h3 h u0)
  have u2 := forceFalse (fun h => c634 left right h h3 h4)
  have u3 := forceTrue (fun h => c18 left right h4 h1 h)
  have u4 := forceTrue (fun h => c635 left right h u3 u2 h4)
  have u5 := forceFalse (fun h => c98 left right u4 h u1)
  have u6 := forceFalse (fun h => c35 left right h3 h u0)
  have u7 := forceTrue (fun h => c103 left right u4 h u6)
  have u8 := forceFalse (fun h => c632 left right h h3 h4)
  have u9 := forceFalse (fun h => c43 left right h3 h u0)
  have u10 := forceFalse (fun h => c47 left right h3 h u0)
  have u11 := forceFalse (fun h => c7 left right h4 h h0)
  have u12 := forceFalse (fun h => c13 left right h4 h h0)
  have u13 := forceFalse (fun h => c220 left right u3 h h0)
  have u14 := forceFalse (fun h => c226 left right u3 h h0)
  have u15 := forceFalse (fun h => c232 left right u3 h h0)
  have u16 := forceFalse (fun h => c234 left right u3 h h0)
  have u17 := forceFalse (fun h => c533 left right h u10 h0)
  have u18 := forceTrue (fun h => c284 left right h1 h u11)
  have u19 := forceFalse (fun h => c611 left right h u8 u7 u16 u15)
  have u20 := forceTrue (fun h => c638 left right h u19 u17 u14 u13 u12 u5 u4 h1 h2 u6 h4)
  have u21 := forceTrue (fun h => c614 left right u20 u9 h u18 u3)
  have u22 := forceTrue (fun h => c357 left right u21 u2 h)
  have u23 := forceTrue (fun h => c90 left right u4 u22 h)
  have u24 := forceFalse (fun h => c64 left right h u22 u20)
  exact c132 left right u23 u12 u24

private theorem c640 : before m (6, 12) = true → before m (14, 20) = true → before m (9, 16) = true → before m (9, 12) = true → before m (6, 14) = false → before m (13, 19) = false → before m (6, 19) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c250 left right h h0 h6)
  have u1 := forceTrue (fun h => c271 left right h2 h0 h)
  have u2 := forceFalse (fun h => c163 left right h h3 u0)
  have u3 := forceTrue (fun h => c357 left right u1 h4 h)
  have u4 := forceFalse (fun h => c141 left right h u2 h5)
  have u5 := forceTrue (fun h => c90 left right h1 u3 h)
  have u6 := forceFalse (fun h => c64 left right h u3 h0)
  exact c132 left right u5 u4 u6

private theorem c641 : before m (16, 20) = false → before m (12, 19) = false → before m (14, 20) = true → before m (11, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c132 left right h h1 h0)
  have u1 := forceTrue (fun h => c582 left right h3 h h0)
  exact c90 left right h2 u1 u0

private theorem c642 : before m (4, 11) = false → before m (2, 20) = true → before m (1, 9) = false → before m (11, 14) = false → before m (11, 19) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c414 left right h h0 h3)
  have u1 := forceTrue (fun h => c556 left right h h0 h4)
  have u2 := forceFalse (fun h => c531 left right h h2 u0)
  exact c466 left right h1 u1 u2

private theorem c643 : before m (9, 12) = true → before m (11, 12) = false → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c634 left right h h2 h3)
  have u1 := forceFalse (fun h => c632 left right h h2 h3)
  have u2 := forceFalse (fun h => c631 left right h h2 h3)
  have u3 := forceFalse (fun h => c38 left right h2 h u2)
  have u4 := forceFalse (fun h => c35 left right h2 h u2)
  have u5 := forceFalse (fun h => c39 left right h2 h u2)
  have u6 := forceFalse (fun h => c43 left right h2 h u2)
  have u7 := forceFalse (fun h => c44 left right h2 h u2)
  have u8 := forceFalse (fun h => c47 left right h2 h u2)
  have u9 := forceTrue (fun h => c18 left right h3 h0 h)
  have u10 := forceFalse (fun h => c237 left right u9 h u8)
  have u11 := forceFalse (fun h => c228 left right u9 h u7)
  have u12 := forceTrue (fun h => c244 left right u9 h u4)
  have u13 := forceTrue (fun h => c635 left right h u9 u0 h3)
  have u14 := forceTrue (fun h => c639 left right h h0 h1 h2 h3)
  have u15 := forceTrue (fun h => c474 left right u14 h h1)
  have u16 := forceFalse (fun h => c640 left right h u13 u12 h0 u0 u3 u6)
  have u17 := forceFalse (fun h => c279 left right h0 h u16)
  have u18 := forceTrue (fun h => c517 left right u15 h u17)
  have u19 := forceFalse (fun h => c137 left right h h0 u18)
  have u20 := forceFalse (fun h => c519 left right u18 h u10)
  have u21 := forceTrue (fun h => c520 left right u18 h u11)
  have u22 := forceTrue (fun h => c557 left right u20 h h1)
  have u23 := forceTrue (fun h => c277 left right h0 u22 h)
  have u24 := forceTrue (fun h => c270 left right u12 u22 h)
  have u25 := forceTrue (fun h => c641 left right h u19 u13 h1)
  have u26 := forceTrue (fun h => c642 left right h u14 u10 u1 u5)
  have u27 := forceTrue (fun h => c443 left right u26 h u17)
  have u28 := forceFalse (fun h => c324 left right h u27 u21)
  have u29 := forceFalse (fun h => c310 left right h u27 u21)
  have u30 := forceTrue (fun h => c316 left right u23 u28 h)
  have u31 := forceTrue (fun h => c308 left right u24 u29 h)
  exact c63 left right u25 u31 u30

private theorem c644 : before m (9, 20) = true → before m (9, 12) = false → before m (11, 14) = false → before m (11, 19) = false → before m (6, 19) = false → before m (3, 19) = false → before m (1, 19) = false → before m (18, 19) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceTrue (fun h => c238 left right h0 h h1)
  have u1 := forceTrue (fun h => c245 left right h0 h h7)
  have u2 := forceTrue (fun h => c241 left right h0 h1 h)
  have u3 := forceFalse (fun h => c237 left right h0 h h6)
  have u4 := forceFalse (fun h => c228 left right h0 h h5)
  have u5 := forceFalse (fun h => c225 left right h0 h h4)
  have u6 := forceTrue (fun h => c642 left right h u0 u3 h2 h3)
  have u7 := forceTrue (fun h => c265 left right u1 h1 h)
  have u8 := forceTrue (fun h => c174 left right u2 u6 h)
  have u9 := forceFalse (fun h => c134 left right h u7 h3)
  have u10 := forceTrue (fun h => c578 left right h h1 u9)
  have u11 := forceTrue (fun h => c564 left right h h1 u9)
  have u12 := forceTrue (fun h => c571 left right h h1 u9)
  have u13 := forceTrue (fun h => c520 left right u11 h u4)
  have u14 := forceTrue (fun h => c399 left right u12 h u5)
  have u15 := forceFalse (fun h => c324 left right u10 h u13)
  exact c401 left right u14 u8 u15

private theorem c645 : before m (11, 12) = false → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c634 left right h h1 h2)
  have u1 := forceFalse (fun h => c632 left right h h1 h2)
  have u2 := forceFalse (fun h => c631 left right h h1 h2)
  have u3 := forceFalse (fun h => c35 left right h1 h u2)
  have u4 := forceFalse (fun h => c39 left right h1 h u2)
  have u5 := forceFalse (fun h => c43 left right h1 h u2)
  have u6 := forceFalse (fun h => c44 left right h1 h u2)
  have u7 := forceFalse (fun h => c47 left right h1 h u2)
  have u8 := forceFalse (fun h => c643 left right h h0 h1 h2)
  have u9 := forceFalse (fun h => c644 left right h u8 u1 u4 u5 u6 u7 u2)
  have u10 := forceTrue (fun h => c32 left right h2 h u9)
  have u11 := forceTrue (fun h => c29 left right h2 h u9)
  have u12 := forceFalse (fun h => c19 left right h2 h u9)
  have u13 := forceTrue (fun h => c31 left right h2 h u9)
  have u14 := forceFalse (fun h => c41 left right h1 h u9)
  have u15 := forceFalse (fun h => c335 left right h u5 u9)
  have u16 := forceTrue (fun h => c559 left right h u14 u2)
  have u17 := forceTrue (fun h => c575 left right h u14 u2)
  have u18 := forceFalse (fun h => c273 left right h u14 u2)
  have u19 := forceFalse (fun h => c498 left right h u16 u7)
  have u20 := forceFalse (fun h => c309 left right h u17 u0)
  have u21 := forceFalse (fun h => c288 left right h u18 u3)
  have u22 := forceFalse (fun h => c422 left right h u11 u19)
  have u23 := forceFalse (fun h => c487 left right h u19 u9)
  have u24 := forceTrue (fun h => c33 left right h2 u20 h)
  have u25 := forceTrue (fun h => c521 left right u11 h u22)
  have u26 := forceFalse (fun h => c325 left right u10 h u22)
  have u27 := forceFalse (fun h => c447 left right h u22 u12)
  have u28 := forceFalse (fun h => c46 left right h1 h u23)
  have u29 := forceFalse (fun h => c403 left right h u11 u23)
  have u30 := forceFalse (fun h => c607 left right h u21 u17 u23 u11)
  have u31 := forceTrue (fun h => c105 left right u24 h u2)
  have u32 := forceTrue (fun h => c569 left right h u30 h0)
  have u33 := forceTrue (fun h => c606 left right u30 h u27 u23 u25 u26 u11)
  have u34 := forceTrue (fun h => c628 left right u29 u32 h h2)
  have u35 := forceTrue (fun h => c605 left right u33 h u21 u16 u17 u15 u23 u25 u26 u13 u8)
  have u36 := forceFalse (fun h => c146 left right h u34 u28)
  exact c608 left right u31 u35 u36 h1

private theorem c646 : before m (9, 12) = false → before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c645 left right h h1 h2)
  have u1 := forceFalse (fun h => c634 left right h h1 h2)
  have u2 := forceFalse (fun h => c632 left right h h1 h2)
  have u3 := forceFalse (fun h => c631 left right h h1 h2)
  have u4 := forceFalse (fun h => c35 left right h1 h u3)
  have u5 := forceFalse (fun h => c39 left right h1 h u3)
  have u6 := forceFalse (fun h => c43 left right h1 h u3)
  have u7 := forceFalse (fun h => c44 left right h1 h u3)
  have u8 := forceFalse (fun h => c47 left right h1 h u3)
  have u9 := forceFalse (fun h => c644 left right h h0 u2 u5 u6 u7 u8 u3)
  have u10 := forceTrue (fun h => c32 left right h2 h u9)
  have u11 := forceTrue (fun h => c29 left right h2 h u9)
  have u12 := forceFalse (fun h => c19 left right h2 h u9)
  have u13 := forceTrue (fun h => c31 left right h2 h u9)
  have u14 := forceFalse (fun h => c41 left right h1 h u9)
  have u15 := forceFalse (fun h => c335 left right h u6 u9)
  have u16 := forceTrue (fun h => c559 left right h u14 u3)
  have u17 := forceTrue (fun h => c575 left right h u14 u3)
  have u18 := forceFalse (fun h => c273 left right h u14 u3)
  have u19 := forceFalse (fun h => c299 left right h u17 u15)
  have u20 := forceFalse (fun h => c498 left right h u16 u8)
  have u21 := forceFalse (fun h => c309 left right h u17 u1)
  have u22 := forceFalse (fun h => c288 left right h u18 u4)
  have u23 := forceFalse (fun h => c8 left right h2 h u19)
  have u24 := forceFalse (fun h => c213 left right u0 h u19)
  have u25 := forceFalse (fun h => c422 left right h u11 u20)
  have u26 := forceFalse (fun h => c487 left right h u20 u9)
  have u27 := forceTrue (fun h => c33 left right h2 u21 h)
  have u28 := forceTrue (fun h => c579 left right u21 h u23)
  have u29 := forceTrue (fun h => c521 left right u11 h u25)
  have u30 := forceFalse (fun h => c325 left right u10 h u25)
  have u31 := forceFalse (fun h => c447 left right h u25 u12)
  have u32 := forceFalse (fun h => c46 left right h1 h u26)
  have u33 := forceFalse (fun h => c99 left right u27 h u26)
  have u34 := forceFalse (fun h => c403 left right h u11 u26)
  have u35 := forceTrue (fun h => c105 left right u27 h u3)
  have u36 := forceTrue (fun h => c103 left right u27 h u4)
  have u37 := forceTrue (fun h => c606 left right u24 h u31 u26 u29 u30 u11)
  have u38 := forceFalse (fun h => c354 left right h u11 u33)
  have u39 := forceTrue (fun h => c605 left right u37 h u22 u16 u17 u15 u26 u29 u30 u13 h0)
  have u40 := forceFalse (fun h => c306 left right h u17 u38)
  have u41 := forceTrue (fun h => c608 left right u35 u39 h h1)
  have u42 := forceTrue (fun h => c122 left right u36 u39 h)
  have u43 := forceFalse (fun h => c119 left right u28 h u40)
  have u44 := forceFalse (fun h => c146 left right u41 h u32)
  have u45 := forceTrue (fun h => c194 left right u42 u2 h)
  have u46 := forceTrue (fun h => c155 left right u45 h u43)
  exact c628 left right u34 u46 u44 h2

private theorem c647 : before m (18, 20) = true → before m (19, 20) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c631 left right h h0 h1)
  have u1 := forceFalse (fun h => c43 left right h0 h u0)
  have u2 := forceFalse (fun h => c39 left right h0 h u0)
  have u3 := forceFalse (fun h => c35 left right h0 h u0)
  have u4 := forceFalse (fun h => c38 left right h0 h u0)
  have u5 := forceFalse (fun h => c634 left right h h0 h1)
  have u6 := forceTrue (fun h => c645 left right h h0 h1)
  have u7 := forceTrue (fun h => c646 left right h h0 h1)
  have u8 := forceTrue (fun h => c18 left right h1 u7 h)
  have u9 := forceTrue (fun h => c244 left right u8 h u3)
  have u10 := forceTrue (fun h => c635 left right h u8 u5 h1)
  have u11 := forceTrue (fun h => c105 left right u10 h u0)
  have u12 := forceTrue (fun h => c103 left right u10 h u3)
  have u13 := forceFalse (fun h => c640 left right h u10 u9 u7 u5 u4 u1)
  have u14 := forceFalse (fun h => c620 left right h u12 u5 u6 u9)
  have u15 := forceTrue (fun h => c214 left right u6 u13 h)
  have u16 := forceTrue (fun h => c608 left right u11 u15 h h0)
  have u17 := forceTrue (fun h => c112 left right u11 u15 h)
  have u18 := forceTrue (fun h => c89 left right u10 u16 h)
  have u19 := forceFalse (fun h => c134 left right h u17 u2)
  exact c132 left right u18 u19 u14

private theorem c650 : before m (6, 14) = false → before m (6, 10) = true → before m (6, 12) = true → before m (7, 11) = false → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c223 left right h4 h h0)
  have u1 := forceFalse (fun h => c201 left right h h2 h0)
  have u2 := forceTrue (fun h => c377 left right h1 u0 h)
  have u3 := forceTrue (fun h => c239 left right h4 h u1)
  exact c285 left right u3 u2 h3

private theorem c651 : before m (4, 6) = true → before m (1, 5) = true → before m (2, 6) = false → before m (6, 19) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c336 left right h3 h0 h)
  have u1 := forceTrue (fun h => c455 left right h0 h1 h)
  exact c552 left right u1 u0 h2

private theorem c652 : before m (12, 19) = true → before m (6, 9) = true → before m (4, 12) = true → before m (4, 6) = false → before m (9, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c136 left right h0 h4 h)
  have u1 := forceTrue (fun h => c140 left right h0 h2 h)
  have u2 := forceFalse (fun h => c449 left right h h3 u0)
  exact c379 left right h1 u1 u2

private theorem c653 : before m (2, 20) = true → before m (4, 6) = false → before m (2, 6) = false → before m (9, 18) = true → before m (9, 20) = true → before m (9, 12) = true → before m (18, 20) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceTrue (fun h => c488 left right h0 h h6)
  have u1 := forceTrue (fun h => c467 left right h0 h2 h)
  have u2 := forceTrue (fun h => c499 left right u0 h2 h)
  have u3 := forceTrue (fun h => c281 left right h5 u2 h)
  have u4 := forceTrue (fun h => c408 left right u1 h1 h)
  have u5 := forceTrue (fun h => c260 left right h3 u4 h)
  have u6 := forceFalse (fun h => c652 left right h u4 u3 h1 h5)
  have u7 := forceFalse (fun h => c107 left right h u5 u6)
  have u8 := forceFalse (fun h => c106 left right h u7 h6)
  have u9 := forceFalse (fun h => c221 left right h4 h u8)
  have u10 := forceFalse (fun h => c227 left right h4 h u8)
  have u11 := forceTrue (fun h => c424 left right u2 h u9)
  have u12 := forceFalse (fun h => c449 left right h h1 u10)
  exact c379 left right u4 u11 u12

private theorem c654 : before m (6, 19) = true → before m (9, 12) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c647 left right h h2)
  have u1 := forceTrue (fun h => c18 left right h2 h1 h)
  have u2 := forceTrue (fun h => c246 left right u1 h u0)
  have u3 := forceFalse (fun h => c6 left right h2 h u0)
  have u4 := forceTrue (fun h => c245 left right u1 h u3)
  have u5 := forceFalse (fun h => c21 left right h2 h0 h)
  have u6 := forceTrue (fun h => c222 left right u1 h0 h)
  have u7 := forceTrue (fun h => c332 left right u6 h u0)
  have u8 := forceTrue (fun h => c253 left right u2 u7 h)
  have u9 := forceTrue (fun h => c27 left right h2 u8 h)
  have u10 := forceFalse (fun h => c651 left right h u9 u5 h0)
  have u11 := forceFalse (fun h => c653 left right h u10 u5 u4 u1 h1 u0)
  have u12 := forceFalse (fun h => c20 left right h2 h u11)
  have u13 := forceFalse (fun h => c230 left right u1 h u11)
  have u14 := forceTrue (fun h => c348 left right h0 h u12)
  exact c258 left right u4 u14 u13

private theorem c655 : before m (9, 12) = true → before m (19, 20) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c647 left right h h1)
  have u1 := forceTrue (fun h => c18 left right h1 h0 h)
  have u2 := forceTrue (fun h => c246 left right u1 h u0)
  have u3 := forceFalse (fun h => c654 left right h h0 h1)
  have u4 := forceFalse (fun h => c250 left right u2 h u3)
  have u5 := forceFalse (fun h => c248 left right u2 h u3)
  have u6 := forceFalse (fun h => c249 left right u2 h u3)
  have u7 := forceTrue (fun h => c577 left right u4 h u0)
  have u8 := forceFalse (fun h => c178 left right h u5 u0)
  have u9 := forceTrue (fun h => c635 left right h u1 u6 h1)
  have u10 := forceTrue (fun h => c106 left right u9 h u0)
  have u11 := forceTrue (fun h => c107 left right u10 u7 h)
  have u12 := forceTrue (fun h => c13 left right h1 u11 h)
  have u13 := forceFalse (fun h => c137 left right u11 h0 h)
  have u14 := forceTrue (fun h => c479 left right u12 h u8)
  exact c512 left right u14 u13 u6

private theorem c656 : before m (9, 20) = true → before m (6, 19) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c655 left right h h2)
  have u1 := forceFalse (fun h => c647 left right h h2)
  have u2 := forceTrue (fun h => c246 left right h0 h u1)
  have u3 := forceTrue (fun h => c241 left right h0 u0 h)
  have u4 := forceFalse (fun h => c248 left right u2 h h1)
  exact c178 left right u3 u4 u1

private theorem c659 : before m (2, 14) = false → before m (6, 18) = true → before m (6, 19) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c647 left right h h3)
  have u1 := forceFalse (fun h => c138 left right h h1 h2)
  have u2 := forceFalse (fun h => c133 left right h u1 u0)
  have u3 := forceTrue (fun h => c30 left right h3 h0 h)
  have u4 := forceFalse (fun h => c363 left right h h0 h2)
  have u5 := forceFalse (fun h => c89 left right u3 h u2)
  exact c353 left right h1 u4 u5

private theorem c660 : before m (11, 20) = true → before m (6, 19) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c656 left right h h1 h2)
  have u1 := forceFalse (fun h => c335 left right h h1 u0)
  have u2 := forceFalse (fun h => c17 left right h2 h u0)
  have u3 := forceFalse (fun h => c655 left right h h2)
  have u4 := forceFalse (fun h => c647 left right h h2)
  have u5 := forceFalse (fun h => c165 left right h0 h u0)
  have u6 := forceTrue (fun h => c178 left right h0 h u4)
  have u7 := forceFalse (fun h => c177 left right h0 h u1)
  have u8 := forceFalse (fun h => c551 left right h u7 u3)
  have u9 := forceTrue (fun h => c659 left right h u6 h1 h2)
  have u10 := forceTrue (fun h => c176 left right h0 u9 h)
  have u11 := forceTrue (fun h => c476 left right u10 h u0)
  have u12 := forceTrue (fun h => c480 left right u10 h u0)
  have u13 := forceFalse (fun h => c514 left right u11 h u8)
  have u14 := forceTrue (fun h => c510 left right u12 h u2)
  have u15 := forceFalse (fun h => c382 left right h u13 h1)
  have u16 := forceFalse (fun h => c12 left right h2 h u14)
  exact c574 left right u15 u5 u16

private theorem c661 : before m (6, 9) = false → before m (6, 19) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c660 left right h h1 h2)
  have u1 := forceFalse (fun h => c185 left right h h1 u0)
  have u2 := forceFalse (fun h => c656 left right h h1 h2)
  have u3 := forceFalse (fun h => c655 left right h h2)
  have u4 := forceFalse (fun h => c647 left right h h2)
  have u5 := forceFalse (fun h => c6 left right h2 h u4)
  have u6 := forceFalse (fun h => c366 left right h h0 u2)
  have u7 := forceTrue (fun h => c575 left right h0 h u5)
  have u8 := forceTrue (fun h => c573 left right h0 h u0)
  have u9 := forceFalse (fun h => c207 left right h u6 u1)
  have u10 := forceFalse (fun h => c94 left right h u7 u2)
  have u11 := forceFalse (fun h => c275 left right h u3 u9)
  have u12 := forceTrue (fun h => c34 left right h2 h u10)
  exact c218 left right u12 u8 u11

private theorem c662 : before m (2, 20) = true → before m (6, 19) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c661 left right h h1 h2)
  have u1 := forceTrue (fun h => c382 left right u0 h h1)
  have u2 := forceFalse (fun h => c660 left right h h1 h2)
  have u3 := forceFalse (fun h => c185 left right h h1 u2)
  have u4 := forceFalse (fun h => c656 left right h h1 h2)
  have u5 := forceFalse (fun h => c17 left right h2 h u4)
  have u6 := forceFalse (fun h => c655 left right h h2)
  have u7 := forceTrue (fun h => c487 left right h0 h u4)
  have u8 := forceTrue (fun h => c480 left right h0 h u4)
  have u9 := forceTrue (fun h => c501 left right u7 h h1)
  have u10 := forceTrue (fun h => c510 left right u8 h u5)
  have u11 := forceFalse (fun h => c12 left right h2 h u10)
  have u12 := forceTrue (fun h => c498 left right u7 u1 h)
  have u13 := forceTrue (fun h => c26 left right h2 u12 h)
  have u14 := forceTrue (fun h => c544 left right u12 h u3)
  have u15 := forceFalse (fun h => c374 left right h u9 u13)
  have u16 := forceTrue (fun h => c320 left right u14 u0 h)
  have u17 := forceFalse (fun h => c323 left right h u0 u15)
  have u18 := forceTrue (fun h => c372 left right u16 u15 h)
  have u19 := forceFalse (fun h => c317 left right h u17 u6)
  have u20 := forceFalse (fun h => c200 left right h u18 u4)
  have u21 := forceTrue (fun h => c288 left right u18 h u11)
  have u22 := forceFalse (fun h => c314 left right h u19 u20)
  have u23 := forceFalse (fun h => c95 left right h u21 u4)
  exact c491 left right h0 u22 u23

private theorem c663 : before m (6, 19) = false → before m (19, 20) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c655 left right h h1)
  have u1 := forceFalse (fun h => c647 left right h h1)
  have u2 := forceFalse (fun h => c656 left right h h0 h1)
  have u3 := forceTrue (fun h => c29 left right h1 h u2)
  have u4 := forceFalse (fun h => c660 left right h h0 h1)
  have u5 := forceTrue (fun h => c661 left right h h0 h1)
  have u6 := forceFalse (fun h => c662 left right h h0 h1)
  have u7 := forceFalse (fun h => c13 left right h1 h u6)
  have u8 := forceFalse (fun h => c403 left right h u3 u6)
  have u9 := forceFalse (fun h => c23 left right h1 h u8)
  have u10 := forceFalse (fun h => c22 left right h1 h u8)
  have u11 := forceTrue (fun h => c28 left right h1 h u8)
  have u12 := forceTrue (fun h => c606 left right h u4 u10 u6 u11 u9 u3)
  have u13 := forceTrue (fun h => c607 left right u12 h u5 u6 u3)
  have u14 := forceFalse (fun h => c200 left right h u13 u2)
  have u15 := forceTrue (fun h => c602 left right u13 h u6 u0 h1)
  have u16 := forceTrue (fun h => c583 left right u14 h u1)
  have u17 := forceFalse (fun h => c107 left right u15 h u7)
  have u18 := forceTrue (fun h => c114 left right u16 u13 h)
  exact c260 left right u18 u5 u17

private theorem c665 : before m (9, 13) = false → before m (9, 20) = false → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c663 left right h h2)
  have u1 := forceFalse (fun h => c21 left right h2 u0 h)
  have u2 := forceTrue (fun h => c29 left right h2 h h1)
  have u3 := forceTrue (fun h => c342 left right u0 u2 h)
  have u4 := forceTrue (fun h => c25 left right h2 u3 h)
  have u5 := forceTrue (fun h => c477 left right u4 h h1)
  have u6 := forceTrue (fun h => c513 left right u5 u1 h)
  have u7 := forceFalse (fun h => c647 left right h h2)
  have u8 := forceTrue (fun h => c437 left right u6 h h0)
  have u9 := forceFalse (fun h => c651 left right u8 h u1 u0)
  have u10 := forceFalse (fun h => c27 left right h2 h u9)
  have u11 := forceFalse (fun h => c345 left right u0 h u10)
  have u12 := forceTrue (fun h => c560 left right u11 h u7)
  have u13 := forceTrue (fun h => c558 left right u11 h0 h)
  exact c124 left right u13 u12 h1

private theorem c666 : before m (9, 18) = false → before m (4, 18) = true → before m (19, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c663 left right h h2)
  have u1 := forceFalse (fun h => c21 left right h2 u0 h)
  have u2 := forceFalse (fun h => c647 left right h h2)
  have u3 := forceFalse (fun h => c6 left right h2 h u2)
  have u4 := forceTrue (fun h => c559 left right h h0 u3)
  have u5 := forceTrue (fun h => c431 left right h1 h h0)
  have u6 := forceTrue (fun h => c345 left right u0 u4 h)
  have u7 := forceFalse (fun h => c651 left right u5 h u1 u0)
  exact c27 left right h2 u6 u7

private theorem c667 : before m (9, 20) = false → before m (19, 20) = true → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c663 left right h h1)
  have u1 := forceFalse (fun h => c21 left right h1 u0 h)
  have u2 := forceFalse (fun h => c655 left right h h1)
  have u3 := forceTrue (fun h => c29 left right h1 h h0)
  have u4 := forceTrue (fun h => c342 left right u0 u3 h)
  have u5 := forceTrue (fun h => c25 left right h1 u4 h)
  have u6 := forceTrue (fun h => c482 left right u5 h h0)
  have u7 := forceTrue (fun h => c473 left right u5 h h0)
  have u8 := forceTrue (fun h => c509 left right u6 u1 h)
  have u9 := forceFalse (fun h => c15 left right h1 h u7)
  have u10 := forceTrue (fun h => c516 left right u7 u1 h)
  have u11 := forceTrue (fun h => c665 left right h h0 h1)
  have u12 := forceTrue (fun h => c666 left right h u8 h1)
  have u13 := forceFalse (fun h => c94 left right h u12 h0)
  have u14 := forceTrue (fun h => c34 left right h1 h u13)
  have u15 := forceTrue (fun h => c217 left right u14 u11 h)
  have u16 := forceTrue (fun h => c275 left right u15 u2 h)
  have u17 := forceTrue (fun h => c205 left right u16 h u9)
  have u18 := forceTrue (fun h => c202 left right u16 u10 h)
  have u19 := forceTrue (fun h => c550 left right u17 h h0)
  have u20 := forceFalse (fun h => c651 left right u18 h u1 u0)
  have u21 := forceTrue (fun h => c345 left right u0 u19 h)
  exact c27 left right h1 u21 u20

private theorem c668 : before m (18, 20) = false → before m (19, 20) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c6 left right h1 h h0)
  have u1 := forceFalse (fun h => c655 left right h h1)
  have u2 := forceTrue (fun h => c663 left right h h1)
  have u3 := forceFalse (fun h => c21 left right h1 u2 h)
  have u4 := forceTrue (fun h => c667 left right h h1)
  have u5 := forceTrue (fun h => c238 left right u4 h u1)
  have u6 := forceTrue (fun h => c245 left right u4 h u0)
  have u7 := forceTrue (fun h => c246 left right u4 h h0)
  have u8 := forceTrue (fun h => c241 left right u4 u1 h)
  have u9 := forceTrue (fun h => c222 left right u4 u2 h)
  have u10 := forceTrue (fun h => c488 left right u5 h h0)
  have u11 := forceTrue (fun h => c470 left right u5 u3 h)
  have u12 := forceTrue (fun h => c469 left right u5 u3 h)
  have u13 := forceTrue (fun h => c468 left right u5 u3 h)
  have u14 := forceTrue (fun h => c467 left right u5 u3 h)
  have u15 := forceFalse (fun h => c170 left right u8 h u13)
  have u16 := forceTrue (fun h => c332 left right u9 h h0)
  have u17 := forceTrue (fun h => c499 left right u10 u3 h)
  have u18 := forceFalse (fun h => c318 left right h u15 u1)
  have u19 := forceTrue (fun h => c650 left right h u12 u11 u15 u4)
  have u20 := forceTrue (fun h => c253 left right u7 u16 h)
  have u21 := forceTrue (fun h => c365 left right u19 h u1)
  have u22 := forceTrue (fun h => c27 left right h1 u20 h)
  have u23 := forceTrue (fun h => c259 left right u6 u21 h)
  have u24 := forceFalse (fun h => c651 left right h u22 u3 u2)
  have u25 := forceTrue (fun h => c337 left right u2 u23 h)
  have u26 := forceFalse (fun h => c174 left right u8 h u24)
  have u27 := forceTrue (fun h => c24 left right h1 u25 h)
  have u28 := forceFalse (fun h => c440 left right h u26 u1)
  have u29 := forceFalse (fun h => c368 left right u11 h u28)
  have u30 := forceTrue (fun h => c417 left right u14 u28 h)
  have u31 := forceTrue (fun h => c424 left right u17 u29 h)
  have u32 := forceTrue (fun h => c289 left right u30 u27 h)
  exact c294 left right u32 u31 u18

private theorem c669 : before m (19, 20) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c647 left right h h0)
  exact c668 left right u0 h0

private theorem c671 : before m (2, 20) = false → before m (1, 19) = true → before m (9, 18) = true → before m (6, 20) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c229 left right h4 h h0)
  have u1 := forceFalse (fun h => c230 left right h4 h h0)
  have u2 := forceTrue (fun h => c539 left right h1 h u0)
  have u3 := forceFalse (fun h => c258 left right h2 h u1)
  exact c330 left right h3 u2 u3

private theorem c672 : before m (2, 18) = false → before m (6, 9) = false → before m (6, 7) = true → before m (6, 10) = true → before m (6, 12) = true → before m (2, 20) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c485 left right h5 h0 h)
  have u2 := forceTrue (fun h => c483 left right h5 h0 h)
  have u3 := forceFalse (fun h => c96 left right u1 h u0)
  have u4 := forceFalse (fun h => c170 left right u2 h h2)
  have u5 := forceFalse (fun h => c364 left right h h1 u3)
  exact c650 left right u5 h3 h4 u4 h6

private theorem c673 : before m (7, 11) = false → before m (6, 9) = false → before m (6, 10) = true → before m (6, 12) = true → before m (17, 19) = true → before m (15, 19) = true → before m (9, 18) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c377 left right h2 h1 h)
  have u2 := forceTrue (fun h => c242 left right h7 h u0)
  have u3 := forceTrue (fun h => c650 left right h h2 h3 h0 h7)
  have u4 := forceFalse (fun h => c285 left right h u1 h0)
  have u5 := forceTrue (fun h => c364 left right u3 h1 h)
  have u6 := forceTrue (fun h => c596 left right u4 u2 h h7)
  have u7 := forceTrue (fun h => c264 left right h6 u4 h)
  have u8 := forceFalse (fun h => c96 left right h u5 u0)
  have u9 := forceFalse (fun h => c54 left right h4 h u6)
  have u10 := forceTrue (fun h => c86 left right h5 u7 h)
  have u11 := forceTrue (fun h => c243 left right h7 h u8)
  have u12 := forceTrue (fun h => c109 left right u10 u9 h)
  exact c78 left right u12 u11 u4

private theorem c674 : before m (16, 19) = true → before m (12, 16) = true → before m (2, 14) = true → before m (11, 15) = false → before m (18, 20) = false → before m (12, 19) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c100 left right h h2 u0)
  have u2 := forceFalse (fun h => c74 left right h0 h u1)
  have u3 := forceTrue (fun h => c157 left right h1 h u2)
  have u4 := forceFalse (fun h => c158 left right u3 h h3)
  have u5 := forceFalse (fun h => c184 left right h h2 u4)
  have u6 := forceFalse (fun h => c51 left right h u5 h4)
  have u7 := forceFalse (fun h => c134 left right h5 h u5)
  exact c82 left right h0 u7 u6

private theorem c675 : before m (6, 9) = false → before m (2, 20) = true → before m (2, 6) = false → before m (9, 18) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c236 left right h4 h u0)
  have u2 := forceTrue (fun h => c472 left right h1 u1 h)
  have u3 := forceTrue (fun h => c468 left right h1 h2 h)
  have u4 := forceTrue (fun h => c469 left right h1 h2 h)
  have u5 := forceTrue (fun h => c470 left right h1 h2 h)
  have u6 := forceTrue (fun h => c497 left right h1 h u0)
  have u7 := forceTrue (fun h => c496 left right h1 h u0)
  have u8 := forceTrue (fun h => c495 left right h1 h u0)
  have u9 := forceTrue (fun h => c242 left right h4 h u0)
  have u10 := forceTrue (fun h => c672 left right h h0 u3 u4 u5 h1 h4)
  have u11 := forceFalse (fun h => c45 left right h u10 h2)
  have u12 := forceTrue (fun h => c673 left right h h0 u4 u5 u6 u7 h3 h4)
  have u13 := forceFalse (fun h => c212 left right h u12 u3)
  have u14 := forceFalse (fun h => c196 left right h u12 u3)
  have u15 := forceFalse (fun h => c190 left right h u12 u3)
  have u16 := forceTrue (fun h => c636 left right h1 h u1 u9 u13)
  have u17 := forceFalse (fun h => c100 left right h u16 u0)
  have u18 := forceFalse (fun h => c55 left right u6 h u16)
  have u19 := forceTrue (fun h => c301 left right u2 h u17)
  have u20 := forceTrue (fun h => c307 left right u19 u3 h)
  have u21 := forceFalse (fun h => c674 left right h u20 u16 u14 u11 u8)
  have u22 := forceFalse (fun h => c187 left right h u15 u21)
  have u23 := forceFalse (fun h => c109 left right h u18 u21)
  have u24 := forceFalse (fun h => c135 left right u8 h u22)
  have u25 := forceFalse (fun h => c52 left right u6 h u23)
  exact c583 left right u24 u25 u11

private theorem c676 : before m (2, 14) = true → before m (14, 19) = true → before m (6, 9) = true → before m (17, 19) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c100 left right h h0 u0)
  have u2 := forceFalse (fun h => c55 left right h3 h h0)
  have u3 := forceTrue (fun h => c243 left right h4 h u1)
  have u4 := forceTrue (fun h => c109 left right h1 u2 h)
  exact c77 left right u4 u3 h2

private theorem c677 : before m (2, 20) = true → before m (2, 6) = false → before m (9, 18) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c242 left right h3 h u0)
  have u2 := forceFalse (fun h => c236 left right h3 h u0)
  have u3 := forceTrue (fun h => c496 left right h0 h u0)
  have u4 := forceTrue (fun h => c497 left right h0 h u0)
  have u5 := forceTrue (fun h => c469 left right h0 h1 h)
  have u6 := forceTrue (fun h => c468 left right h0 h1 h)
  have u7 := forceTrue (fun h => c675 left right h h0 h1 h2 h3)
  have u8 := forceTrue (fun h => c261 left right h2 u7 h)
  have u9 := forceTrue (fun h => c86 left right u3 u8 h)
  have u10 := forceFalse (fun h => c676 left right h u9 u7 u4 h3)
  have u11 := forceTrue (fun h => c636 left right h0 u10 u2 u1 h)
  have u12 := forceTrue (fun h => c479 left right h0 u10 h)
  have u13 := forceFalse (fun h => c212 left right u11 h u6)
  have u14 := forceFalse (fun h => c587 left right h u5 u13 u12)
  have u15 := forceTrue (fun h => c596 left right u14 u1 h h3)
  have u16 := forceFalse (fun h => c93 left right h u15 u0)
  have u17 := forceFalse (fun h => c54 left right u4 h u15)
  have u18 := forceTrue (fun h => c243 left right h3 h u16)
  have u19 := forceTrue (fun h => c109 left right u9 u17 h)
  exact c78 left right u19 u18 u14

private theorem c678 : before m (2, 20) = false → before m (9, 18) = true → before m (6, 19) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c222 left right h3 h2 h)
  have u2 := forceTrue (fun h => c247 left right h3 h u0)
  have u3 := forceFalse (fun h => c234 left right h3 h h0)
  have u4 := forceFalse (fun h => c230 left right h3 h h0)
  have u5 := forceFalse (fun h => c671 left right h0 h h1 u1 h3)
  have u6 := forceTrue (fun h => c565 left right u3 h u0)
  have u7 := forceFalse (fun h => c258 left right h1 h u4)
  have u8 := forceTrue (fun h => c346 left right h2 u5 h)
  have u9 := forceFalse (fun h => c253 left right u2 h u5)
  have u10 := forceFalse (fun h => c181 left right u6 h u5)
  have u11 := forceTrue (fun h => c377 left right u8 u7 h)
  have u12 := forceTrue (fun h => c332 left right u1 u9 h)
  have u13 := forceFalse (fun h => c285 left right h u11 u10)
  have u14 := forceTrue (fun h => c239 left right h3 u13 h)
  have u15 := forceTrue (fun h => c264 left right h1 u13 h)
  exact c37 left right u12 u15 u14

private theorem c679 : before m (9, 11) = false → before m (14, 19) = true → before m (17, 19) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c242 left right h3 h u0)
  have u2 := forceTrue (fun h => c596 left right h0 u1 h h3)
  have u3 := forceFalse (fun h => c93 left right h u2 u0)
  have u4 := forceFalse (fun h => c54 left right h2 h u2)
  have u5 := forceTrue (fun h => c243 left right h3 h u3)
  have u6 := forceTrue (fun h => c109 left right h1 u4 h)
  exact c78 left right u6 u5 h0

private theorem c680 : before m (14, 19) = true → before m (6, 7) = true → before m (7, 10) = true → before m (2, 20) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c236 left right h4 h u0)
  have u2 := forceTrue (fun h => c472 left right h3 u1 h)
  have u3 := forceTrue (fun h => c497 left right h3 h u0)
  have u4 := forceTrue (fun h => c495 left right h3 h u0)
  have u5 := forceTrue (fun h => c242 left right h4 h u0)
  have u6 := forceTrue (fun h => c679 left right h h0 u3 h4)
  have u7 := forceTrue (fun h => c285 left right u6 h2 h)
  have u8 := forceFalse (fun h => c212 left right h u7 h1)
  have u9 := forceFalse (fun h => c196 left right h u7 h1)
  have u10 := forceTrue (fun h => c636 left right h3 h u1 u5 u8)
  have u11 := forceFalse (fun h => c100 left right h u10 u0)
  have u12 := forceFalse (fun h => c55 left right u3 h u10)
  have u13 := forceFalse (fun h => c36 left right h h0 u11)
  have u14 := forceTrue (fun h => c301 left right u2 h u11)
  have u15 := forceTrue (fun h => c109 left right h0 u12 h)
  have u16 := forceTrue (fun h => c307 left right u14 h1 h)
  exact c674 left right u15 u16 u10 u9 u13 u4

private theorem c681 : before m (9, 18) = true → before m (6, 19) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c222 left right h2 h1 h)
  have u2 := forceFalse (fun h => c236 left right h2 h u0)
  have u3 := forceTrue (fun h => c678 left right h h0 h1 h2)
  have u4 := forceTrue (fun h => c494 left right u3 h u0)
  have u5 := forceTrue (fun h => c495 left right u3 h u0)
  have u6 := forceTrue (fun h => c497 left right u3 h u0)
  have u7 := forceTrue (fun h => c471 left right u3 u2 h)
  have u8 := forceTrue (fun h => c677 left right u3 h h0 h2)
  have u9 := forceFalse (fun h => c406 left right u7 h u0)
  have u10 := forceTrue (fun h => c412 left right u7 h u0)
  have u11 := forceTrue (fun h => c413 left right u7 h u0)
  have u12 := forceTrue (fun h => c418 left right u7 h u0)
  have u13 := forceFalse (fun h => c448 left right h u8 u2)
  have u14 := forceTrue (fun h => c452 left right u10 u8 h)
  have u15 := forceTrue (fun h => c445 left right u11 u13 h)
  have u16 := forceTrue (fun h => c438 left right u12 u8 h)
  have u17 := forceTrue (fun h => c446 left right u11 u13 h)
  have u18 := forceTrue (fun h => c523 left right u14 u9 h)
  have u19 := forceTrue (fun h => c327 left right u1 u18 h)
  have u20 := forceFalse (fun h => c680 left right h u19 u17 u3 h2)
  have u21 := forceFalse (fun h => c52 left right u6 h u20)
  have u22 := forceTrue (fun h => c215 left right u4 h u20)
  have u23 := forceTrue (fun h => c142 left right u5 h u20)
  have u24 := forceTrue (fun h => c264 left right h0 h u21)
  have u25 := forceFalse (fun h => c40 left right h u22 u15)
  have u26 := forceTrue (fun h => c285 left right u24 u17 h)
  have u27 := forceFalse (fun h => c106 left right h u20 u25)
  have u28 := forceTrue (fun h => c583 left right h u21 u25)
  have u29 := forceFalse (fun h => c196 left right h u26 u19)
  have u30 := forceFalse (fun h => c190 left right h u26 u19)
  have u31 := forceFalse (fun h => c120 left right h u3 u27)
  have u32 := forceTrue (fun h => c135 left right u5 u28 h)
  have u33 := forceTrue (fun h => c204 left right u28 u16 h)
  have u34 := forceTrue (fun h => c148 left right u23 h u31)
  have u35 := forceTrue (fun h => c187 left right u32 u30 h)
  exact c674 left right u35 u34 u33 u29 u25 u5

private theorem c682 : before m (6, 7) = false → before m (4, 7) = true → before m (2, 4) = false → before m (2, 20) = true → before m (6, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c468 left right h3 h h0)
  have u1 := forceFalse (fun h => c327 left right h4 h h0)
  have u2 := forceTrue (fun h => c452 left right h1 u0 h)
  exact c523 left right u2 h2 u1

private theorem c683 : before m (2, 20) = true → before m (6, 19) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c247 left right h2 h u0)
  have u2 := forceFalse (fun h => c681 left right h h1 h2)
  have u3 := forceTrue (fun h => c257 left right u1 u2 h)
  have u4 := forceTrue (fun h => c256 left right u1 u2 h)
  have u5 := forceTrue (fun h => c679 left right h u4 u3 h2)
  have u6 := forceFalse (fun h => c231 left right h2 h u2)
  have u7 := forceTrue (fun h => c222 left right h2 h1 h)
  have u8 := forceFalse (fun h => c236 left right h2 h u0)
  have u9 := forceTrue (fun h => c471 left right h0 u8 h)
  have u10 := forceTrue (fun h => c483 left right h0 u6 h)
  have u11 := forceFalse (fun h => c406 left right u9 h u0)
  have u12 := forceTrue (fun h => c412 left right u9 h u0)
  have u13 := forceTrue (fun h => c413 left right u9 h u0)
  have u14 := forceFalse (fun h => c167 left right u10 u5 h)
  have u15 := forceTrue (fun h => c682 left right h u12 u11 h0 u7)
  have u16 := forceFalse (fun h => c680 left right u4 u15 h h0 h2)
  have u17 := forceFalse (fun h => c377 left right h u14 u16)
  have u18 := forceTrue (fun h => c446 left right u13 h u16)
  have u19 := forceTrue (fun h => c469 left right h0 h u17)
  exact c448 left right u18 u19 u8

private theorem c684 : before m (6, 9) = true → before m (6, 19) = true → before m (9, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c683 left right h h1 h2)
  have u2 := forceFalse (fun h => c234 left right h2 h u1)
  have u3 := forceTrue (fun h => c247 left right h2 h u0)
  have u4 := forceFalse (fun h => c681 left right h h1 h2)
  have u5 := forceTrue (fun h => c257 left right u3 u4 h)
  have u6 := forceTrue (fun h => c256 left right u3 u4 h)
  have u7 := forceTrue (fun h => c679 left right h u6 u5 h2)
  have u8 := forceTrue (fun h => c223 left right h2 h0 h)
  have u9 := forceFalse (fun h => c199 left right h u7 h0)
  exact c362 left right u8 u2 u9

private theorem c685 : before m (6, 19) = true → before m (9, 20) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c247 left right h1 h u0)
  have u2 := forceTrue (fun h => c222 left right h1 h0 h)
  have u3 := forceFalse (fun h => c681 left right h h0 h1)
  have u4 := forceTrue (fun h => c257 left right u1 u3 h)
  have u5 := forceTrue (fun h => c256 left right u1 u3 h)
  have u6 := forceTrue (fun h => c679 left right h u5 u4 h1)
  have u7 := forceFalse (fun h => c683 left right h h0 h1)
  have u8 := forceFalse (fun h => c234 left right h1 h u7)
  have u9 := forceFalse (fun h => c229 left right h1 h u7)
  have u10 := forceTrue (fun h => c565 left right u8 h u0)
  have u11 := forceFalse (fun h => c684 left right h h0 h1)
  have u12 := forceFalse (fun h => c330 left right u2 h u11)
  have u13 := forceFalse (fun h => c539 left right h u12 u9)
  have u14 := forceTrue (fun h => c346 left right h0 u13 h)
  have u15 := forceFalse (fun h => c181 left right u10 h u13)
  have u16 := forceTrue (fun h => c286 left right u6 u14 h)
  exact c371 left right u16 u11 u15

private theorem c686 : before m (4, 6) = false → before m (9, 20) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c236 left right h1 h u0)
  have u2 := forceFalse (fun h => c685 left right h h1)
  have u3 := forceFalse (fun h => c502 left right h u1 u2)
  have u4 := forceTrue (fun h => c562 left right h u2 u0)
  have u5 := forceTrue (fun h => c247 left right h1 h u0)
  have u6 := forceFalse (fun h => c251 left right u5 h u3)
  have u7 := forceFalse (fun h => c525 left right u4 h u6)
  have u8 := forceFalse (fun h => c542 left right h u7 u3)
  have u9 := forceFalse (fun h => c553 left right h u8 u0)
  have u10 := forceTrue (fun h => c555 left right h h0 u2)
  have u11 := forceTrue (fun h => c526 left right u4 h h0)
  exact c529 left right u11 u10 u9

private theorem c687 : before m (9, 20) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c236 left right h0 h u0)
  have u2 := forceTrue (fun h => c242 left right h0 h u0)
  have u3 := forceFalse (fun h => c685 left right h h0)
  have u4 := forceTrue (fun h => c562 left right h u3 u0)
  have u5 := forceFalse (fun h => c502 left right h u1 u3)
  have u6 := forceFalse (fun h => c489 left right h u5 u0)
  have u7 := forceFalse (fun h => c232 left right h0 h u6)
  have u8 := forceFalse (fun h => c234 left right h0 h u6)
  have u9 := forceTrue (fun h => c568 left right u7 h u0)
  have u10 := forceFalse (fun h => c442 left right h u4 u8)
  have u11 := forceTrue (fun h => c686 left right h h0)
  have u12 := forceFalse (fun h => c287 left right h u11 u10)
  have u13 := forceTrue (fun h => c596 left right u12 u2 h h0)
  have u14 := forceFalse (fun h => c78 left right u9 h u12)
  have u15 := forceFalse (fun h => c93 left right h u13 u0)
  exact c243 left right h0 u14 u15

private theorem c688 : before m (12, 14) = false → before m (4, 12) = false → before m (9, 12) = false → before m (6, 9) = false → before m (4, 6) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c570 left right h h2 h0)
  have u1 := forceFalse (fun h => c453 left right h h1 h0)
  have u2 := forceTrue (fun h => c398 left right u0 h4 h)
  exact c450 left right u2 u1 h3

private theorem c689 : before m (12, 19) = false → before m (4, 12) = false → before m (9, 12) = false → before m (6, 9) = false → before m (4, 6) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c571 left right h h2 h0)
  have u1 := forceFalse (fun h => c454 left right h h1 h0)
  have u2 := forceTrue (fun h => c398 left right u0 h4 h)
  exact c450 left right u2 u1 h3

private theorem c690 : before m (6, 9) = false → before m (4, 11) = false → before m (4, 6) = true → before m (9, 11) = false → before m (6, 19) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceTrue (fun h => c562 left right h h4 u1)
  have u3 := forceTrue (fun h => c573 left right h0 h3 h)
  have u4 := forceFalse (fun h => c165 left right u3 h u0)
  have u5 := forceFalse (fun h => c166 left right u3 h u0)
  have u6 := forceTrue (fun h => c574 left right h0 u4 h)
  have u7 := forceFalse (fun h => c440 left right h h1 u5)
  have u8 := forceFalse (fun h => c81 left right u6 h h4)
  have u9 := forceFalse (fun h => c152 left right h u2 u8)
  have u10 := forceTrue (fun h => c688 left right h u7 u5 h0 h2)
  have u11 := forceFalse (fun h => c91 left right h u10 u1)
  have u12 := forceTrue (fun h => c689 left right h u7 u5 h0 h2)
  have u13 := forceFalse (fun h => c138 left right u12 h h4)
  have u14 := forceTrue (fun h => c178 left right u3 u13 h)
  have u15 := forceFalse (fun h => c36 left right u14 h u11)
  have u16 := forceFalse (fun h => c73 left right u6 h u15)
  have u17 := forceTrue (fun h => c142 left right u12 h u15)
  exact c148 left right u17 u9 u16

private theorem c691 : before m (6, 9) = true → before m (4, 6) = true → before m (6, 11) = false → before m (6, 19) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceFalse (fun h => c335 left right h h3 u0)
  have u3 := forceFalse (fun h => c387 left right h h3 u1)
  have u4 := forceTrue (fun h => c382 left right h0 h h3)
  have u5 := forceTrue (fun h => c380 left right h0 h1 h)
  have u6 := forceFalse (fun h => c299 left right h h0 u2)
  have u7 := forceFalse (fun h => c320 left right h h0 h2)
  have u8 := forceTrue (fun h => c432 left right u5 u4 h)
  have u9 := forceTrue (fun h => c572 left right u3 u7 h)
  have u10 := forceTrue (fun h => c545 left right u8 h u1)
  have u11 := forceFalse (fun h => c177 left right u9 h u2)
  have u12 := forceFalse (fun h => c169 left right u9 h u6)
  have u13 := forceTrue (fun h => c540 left right u10 u11 h)
  have u14 := forceFalse (fun h => c492 left right h u12 u1)
  have u15 := forceTrue (fun h => c503 left right u13 h u12)
  exact c518 left right u15 u14 u7

private theorem c692 : before m (4, 6) = true → before m (9, 11) = false → before m (6, 19) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceFalse (fun h => c378 left right h h2 u0)
  have u3 := forceFalse (fun h => c372 left right h u2 h1)
  have u4 := forceTrue (fun h => c562 left right h h2 u0)
  have u5 := forceFalse (fun h => c691 left right h h0 u3 h2)
  have u6 := forceTrue (fun h => c573 left right u5 h1 h)
  have u7 := forceTrue (fun h => c690 left right u5 h h0 h1 h2)
  have u8 := forceFalse (fun h => c165 left right u6 h u1)
  have u9 := forceTrue (fun h => c444 left right u7 h h1)
  have u10 := forceTrue (fun h => c574 left right u5 u8 h)
  have u11 := forceTrue (fun h => c404 left right u9 u4 h)
  have u12 := forceFalse (fun h => c81 left right u10 h h2)
  have u13 := forceFalse (fun h => c266 left right h u11 u1)
  have u14 := forceTrue (fun h => c480 left right u11 h u1)
  exact c510 left right u14 u12 u13

private theorem c693 : before m (6, 9) = false → before m (10, 16) = true → before m (9, 11) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceTrue (fun h => c573 left right h0 h2 h)
  have u2 := forceTrue (fun h => c216 left right h1 h0 h)
  exact c165 left right u1 u2 u0

private theorem c694 : before m (9, 11) = false → before m (6, 19) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceFalse (fun h => c335 left right h h1 u0)
  have u3 := forceFalse (fun h => c387 left right h h1 u1)
  have u4 := forceTrue (fun h => c562 left right h h1 u1)
  have u5 := forceFalse (fun h => c378 left right h h1 u1)
  have u6 := forceFalse (fun h => c372 left right h u5 h0)
  have u7 := forceFalse (fun h => c692 left right h h0 h1)
  have u8 := forceTrue (fun h => c555 left right h u7 h1)
  have u9 := forceTrue (fun h => c526 left right u4 h u7)
  have u10 := forceTrue (fun h => c529 left right u9 u8 h)
  have u11 := forceTrue (fun h => c553 left right u10 h u1)
  have u12 := forceTrue (fun h => c538 left right u11 h h1)
  have u13 := forceFalse (fun h => c297 left right h u12 u5)
  have u14 := forceFalse (fun h => c291 left right h h1 u13)
  have u15 := forceTrue (fun h => c541 left right u11 h u14)
  have u16 := forceTrue (fun h => c548 left right u15 u5 h)
  have u17 := forceFalse (fun h => c75 left right h u16 h1)
  have u18 := forceTrue (fun h => c543 left right u11 h u17)
  have u19 := forceTrue (fun h => c525 left right u4 u18 h)
  have u20 := forceTrue (fun h => c693 left right h u16 h0)
  have u21 := forceFalse (fun h => c299 left right h u20 u2)
  have u22 := forceFalse (fun h => c320 left right h u20 u6)
  have u23 := forceTrue (fun h => c572 left right u3 u22 h)
  have u24 := forceTrue (fun h => c175 left right u23 u19 h)
  have u25 := forceFalse (fun h => c169 left right u23 h u21)
  exact c492 left right u24 u25 u1

private theorem c695 : before m (2, 20) = true → before m (9, 18) = true → before m (11, 19) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c495 left right h0 h u0)
  have u3 := forceFalse (fun h => c283 left right h h0 u1)
  have u4 := forceFalse (fun h => c134 left right u2 h h2)
  exact c265 left right h1 u3 u4

private theorem c696 : before m (1, 18) = true → before m (1, 16) = true → before m (6, 9) = true → before m (6, 19) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceTrue (fun h => c694 left right h h3)
  have u3 := forceFalse (fun h => c378 left right h h3 u1)
  have u4 := forceTrue (fun h => c548 left right h1 u3 h)
  have u5 := forceFalse (fun h => c75 left right h u4 h3)
  have u6 := forceTrue (fun h => c288 left right u2 h u5)
  have u7 := forceFalse (fun h => c387 left right h h3 u1)
  have u8 := forceTrue (fun h => c547 left right h1 u7 h)
  have u9 := forceFalse (fun h => c200 left right h u2 u0)
  have u10 := forceFalse (fun h => c180 left right h u2 u0)
  have u11 := forceFalse (fun h => c335 left right h h3 u0)
  have u12 := forceTrue (fun h => c562 left right h h3 u1)
  have u13 := forceFalse (fun h => c49 left right h h0 u11)
  have u14 := forceFalse (fun h => c50 left right h h0 h3)
  have u15 := forceTrue (fun h => c583 left right u9 h u13)
  have u16 := forceTrue (fun h => c273 left right u6 h u14)
  have u17 := forceFalse (fun h => c695 left right h u16 u10)
  have u18 := forceFalse (fun h => c355 left right h u12 u17)
  have u19 := forceFalse (fun h => c369 left right h u12 u17)
  have u20 := forceFalse (fun h => c306 left right h h2 u18)
  have u21 := forceFalse (fun h => c315 left right h h2 u19)
  have u22 := forceFalse (fun h => c119 left right h u8 u20)
  have u23 := forceFalse (fun h => c314 left right h u21 u9)
  have u24 := forceFalse (fun h => c109 left right h u22 u5)
  have u25 := forceTrue (fun h => c579 left right u23 u22 h)
  exact c52 left right u25 u15 u24

private theorem c697 : before m (1, 19) = false → before m (6, 9) = true → before m (6, 19) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c382 left right h1 h h2)
  have u2 := forceTrue (fun h => c562 left right h h2 u0)
  have u3 := forceFalse (fun h => c545 left right h h0 u0)
  have u4 := forceFalse (fun h => c553 left right h h0 u0)
  have u5 := forceFalse (fun h => c432 left right h u1 u3)
  have u6 := forceFalse (fun h => c380 left right h1 h u5)
  have u7 := forceTrue (fun h => c555 left right h u6 h2)
  have u8 := forceTrue (fun h => c526 left right u2 h u6)
  exact c529 left right u8 u7 u4

private theorem c698 : before m (6, 9) = true → before m (6, 19) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c378 left right h h1 u0)
  have u2 := forceTrue (fun h => c697 left right h h0 h1)
  have u3 := forceTrue (fun h => c538 left right u2 h h1)
  have u4 := forceFalse (fun h => c297 left right h u3 u1)
  have u5 := forceFalse (fun h => c291 left right h h1 u4)
  have u6 := forceTrue (fun h => c541 left right u2 h u5)
  have u7 := forceTrue (fun h => c548 left right u6 u1 h)
  have u8 := forceFalse (fun h => c696 left right h u6 h0 h1)
  have u9 := forceFalse (fun h => c75 left right h u7 h1)
  exact c543 left right u2 u8 u9

private theorem c699 : before m (14, 17) = false → before m (17, 19) = false → before m (9, 18) = true → before m (6, 19) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c698 left right h h3)
  have u2 := forceFalse (fun h => c366 left right h u1 u0)
  have u3 := forceTrue (fun h => c694 left right h h3)
  have u4 := forceFalse (fun h => c200 left right h u3 u0)
  have u5 := forceFalse (fun h => c180 left right h u3 u0)
  have u6 := forceFalse (fun h => c618 left right h0 u2 h h1)
  have u7 := forceTrue (fun h => c584 left right h h0 h1)
  have u8 := forceFalse (fun h => c275 left right h u6 u4)
  have u9 := forceTrue (fun h => c265 left right h2 u6 h)
  have u10 := forceFalse (fun h => c218 left right h u3 u8)
  have u11 := forceFalse (fun h => c134 left right h u9 u5)
  exact c164 left right u7 u10 u11

private theorem c700 : before m (14, 17) = true → before m (13, 17) = false → before m (11, 17) = false → before m (6, 12) = false → before m (9, 16) = true → before m (12, 16) = true → before m (2, 11) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceTrue (fun h => c118 left right h0 h4 h)
  have u1 := forceTrue (fun h => c117 left right h0 h5 h)
  have u2 := forceTrue (fun h => c267 left right u0 h h2)
  have u3 := forceTrue (fun h => c147 left right u1 h h1)
  have u4 := forceFalse (fun h => c279 left right u2 h h3)
  have u5 := forceFalse (fun h => c162 left right u3 u2 h)
  exact c517 left right h6 u5 u4

private theorem c701 : before m (1, 18) = true → before m (16, 19) = false → before m (6, 19) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c694 left right h h2)
  have u3 := forceTrue (fun h => c288 left right u2 h h1)
  have u4 := forceFalse (fun h => c165 left right h u3 u1)
  have u5 := forceFalse (fun h => c125 left right h u3 u1)
  have u6 := forceTrue (fun h => c585 left right h h1 u0)
  have u7 := forceFalse (fun h => c180 left right h u2 u1)
  have u8 := forceTrue (fun h => c565 left right h u7 u0)
  have u9 := forceFalse (fun h => c200 left right h u2 u1)
  have u10 := forceFalse (fun h => c335 left right h h2 u1)
  have u11 := forceTrue (fun h => c562 left right h h2 u0)
  have u12 := forceFalse (fun h => c49 left right h h0 u10)
  have u13 := forceFalse (fun h => c50 left right h h0 h2)
  have u14 := forceTrue (fun h => c583 left right u9 h u12)
  have u15 := forceTrue (fun h => c273 left right u3 h u13)
  have u16 := forceFalse (fun h => c695 left right h u15 u7)
  have u17 := forceFalse (fun h => c355 left right h u11 u16)
  have u18 := forceFalse (fun h => c369 left right h u11 u16)
  have u19 := forceFalse (fun h => c193 left right h u17 u4)
  have u20 := forceFalse (fun h => c129 left right h u17 u5)
  have u21 := forceFalse (fun h => c700 left right h u20 u19 u18 u3 u6 u8)
  have u22 := forceFalse (fun h => c109 left right h u21 h1)
  have u23 := forceTrue (fun h => c699 left right u21 h u15 h2)
  exact c52 left right u23 u14 u22

private theorem c702 : before m (9, 18) = true → before m (16, 19) = false → before m (6, 19) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c694 left right h h2)
  have u3 := forceTrue (fun h => c288 left right u2 h h1)
  have u4 := forceFalse (fun h => c165 left right h u3 u1)
  have u5 := forceFalse (fun h => c125 left right h u3 u1)
  have u6 := forceTrue (fun h => c585 left right h h1 u0)
  have u7 := forceFalse (fun h => c180 left right h u2 u1)
  have u8 := forceTrue (fun h => c565 left right h u7 u0)
  have u9 := forceFalse (fun h => c200 left right h u2 u1)
  have u10 := forceTrue (fun h => c562 left right h h2 u0)
  have u11 := forceFalse (fun h => c41 left right h h0 u1)
  have u12 := forceFalse (fun h => c695 left right h h0 u7)
  have u13 := forceTrue (fun h => c583 left right u9 h u11)
  have u14 := forceFalse (fun h => c355 left right h u10 u12)
  have u15 := forceFalse (fun h => c369 left right h u10 u12)
  have u16 := forceFalse (fun h => c193 left right h u14 u4)
  have u17 := forceFalse (fun h => c129 left right h u14 u5)
  have u18 := forceFalse (fun h => c700 left right h u17 u16 u15 u3 u6 u8)
  have u19 := forceFalse (fun h => c109 left right h u18 h1)
  have u20 := forceTrue (fun h => c699 left right u18 h h0 h2)
  exact c52 left right u20 u13 u19

private theorem c703 : before m (4, 11) = false → before m (1, 5) = false → before m (6, 19) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c694 left right h h2)
  have u3 := forceFalse (fun h => c200 left right h u2 u1)
  have u4 := forceFalse (fun h => c180 left right h u2 u1)
  have u5 := forceTrue (fun h => c562 left right h h2 u0)
  have u6 := forceFalse (fun h => c457 left right h h0 u3)
  have u7 := forceTrue (fun h => c556 left right h h0 u4)
  have u8 := forceTrue (fun h => c526 left right u5 h u6)
  exact c529 left right u8 u7 h1

private theorem c704 : before m (9, 12) = true → before m (4, 19) = false → before m (6, 12) = false → before m (4, 11) = true → before m (7, 11) = true → before m (11, 20) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c279 left right h0 h h2)
  have u1 := forceTrue (fun h => c591 left right h0 h1 h2 h h3 h4)
  have u2 := forceFalse (fun h => c290 left right h u0 h5)
  exact c296 left right u1 h2 u2

private theorem c705 : before m (4, 6) = false → before m (1, 5) = false → before m (6, 19) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c562 left right h h2 u0)
  have u2 := forceTrue (fun h => c555 left right h h0 h2)
  have u3 := forceTrue (fun h => c526 left right u1 h h0)
  exact c529 left right u3 u2 h1

private theorem c706 : before m (9, 12) = false → before m (16, 19) = false → before m (6, 19) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceFalse (fun h => c701 left right h h1 h2)
  have u3 := forceFalse (fun h => c543 left right h u2 h1)
  have u4 := forceFalse (fun h => c553 left right h u3 u1)
  have u5 := forceTrue (fun h => c705 left right h u4 h2)
  have u6 := forceFalse (fun h => c702 left right h h1 h2)
  have u7 := forceTrue (fun h => c694 left right h h2)
  have u8 := forceTrue (fun h => c288 left right u7 h h1)
  have u9 := forceFalse (fun h => c95 left right h u8 u0)
  have u10 := forceFalse (fun h => c180 left right h u7 u0)
  have u11 := forceFalse (fun h => c698 left right h h2)
  have u12 := forceTrue (fun h => c575 left right u11 u6 h)
  have u13 := forceTrue (fun h => c51 left right u12 u10 h)
  have u14 := forceFalse (fun h => c36 left right u13 h u9)
  have u15 := forceFalse (fun h => c256 left right h u6 u14)
  have u16 := forceTrue (fun h => c568 left right h h1 u1)
  have u17 := forceFalse (fun h => c200 left right h u7 u0)
  have u18 := forceTrue (fun h => c562 left right h h2 u1)
  have u19 := forceFalse (fun h => c275 left right h h0 u17)
  have u20 := forceFalse (fun h => c218 left right h u7 u19)
  have u21 := forceFalse (fun h => c493 left right h u20 u9)
  have u22 := forceFalse (fun h => c46 left right u13 h u21)
  have u23 := forceFalse (fun h => c146 left right h u18 u22)
  have u24 := forceFalse (fun h => c429 left right h u16 u22)
  have u25 := forceFalse (fun h => c143 left right h u23 h1)
  have u26 := forceFalse (fun h => c427 left right h u24 u15)
  have u27 := forceTrue (fun h => c689 left right u25 h h0 u11 u5)
  exact c441 left right u27 u26 h0

private theorem c707 : before m (16, 19) = false → before m (6, 19) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceFalse (fun h => c698 left right h h1)
  have u3 := forceTrue (fun h => c694 left right h h1)
  have u4 := forceFalse (fun h => c180 left right h u3 u1)
  have u5 := forceFalse (fun h => c387 left right h h1 u0)
  have u6 := forceTrue (fun h => c562 left right h h1 u0)
  have u7 := forceTrue (fun h => c568 left right h h0 u0)
  have u8 := forceTrue (fun h => c288 left right u3 h h0)
  have u9 := forceFalse (fun h => c165 left right h u8 u1)
  have u10 := forceTrue (fun h => c572 left right u5 h u9)
  have u11 := forceFalse (fun h => c701 left right h h0 h1)
  have u12 := forceFalse (fun h => c543 left right h u11 h0)
  have u13 := forceFalse (fun h => c553 left right h u12 u0)
  have u14 := forceFalse (fun h => c702 left right h h0 h1)
  have u15 := forceTrue (fun h => c575 left right u2 u14 h)
  have u16 := forceTrue (fun h => c51 left right u15 u4 h)
  have u17 := forceTrue (fun h => c703 left right h u13 h1)
  have u18 := forceTrue (fun h => c706 left right h h0 h1)
  have u19 := forceFalse (fun h => c283 left right u18 h u1)
  have u20 := forceFalse (fun h => c369 left right h u6 u19)
  have u21 := forceFalse (fun h => c46 left right u16 h u19)
  have u22 := forceTrue (fun h => c704 left right u18 h u20 u17 u10 u9)
  have u23 := forceFalse (fun h => c507 left right h u21 u4)
  exact c421 left right u22 u7 u23

private theorem c708 : before m (9, 12) = true → before m (6, 19) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceFalse (fun h => c378 left right h h1 u1)
  have u3 := forceTrue (fun h => c707 left right h h1)
  have u4 := forceFalse (fun h => c75 left right u3 h h1)
  have u5 := forceFalse (fun h => c548 left right h u2 u4)
  have u6 := forceTrue (fun h => c562 left right h h1 u1)
  have u7 := forceFalse (fun h => c81 left right u3 h h1)
  have u8 := forceFalse (fun h => c436 left right h u6 u7)
  have u9 := forceFalse (fun h => c387 left right h h1 u1)
  have u10 := forceFalse (fun h => c166 left right h h0 u0)
  have u11 := forceFalse (fun h => c283 left right h0 h u0)
  have u12 := forceTrue (fun h => c572 left right u9 h u10)
  have u13 := forceFalse (fun h => c369 left right h u6 u11)
  have u14 := forceFalse (fun h => c279 left right h0 h u13)
  have u15 := forceFalse (fun h => c290 left right h u14 u10)
  have u16 := forceFalse (fun h => c298 left right h u2 u15)
  have u17 := forceFalse (fun h => c291 left right h h1 u16)
  have u18 := forceFalse (fun h => c541 left right h u5 u17)
  have u19 := forceFalse (fun h => c425 left right h u8 u17)
  have u20 := forceFalse (fun h => c553 left right h u18 u1)
  have u21 := forceFalse (fun h => c704 left right h0 u19 u13 h u12 u10)
  exact c703 left right u21 u20 h1

private theorem c709 : before m (4, 6) = true → before m (6, 19) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceFalse (fun h => c708 left right h h1)
  have u3 := forceTrue (fun h => c694 left right h h1)
  have u4 := forceFalse (fun h => c180 left right h u3 u0)
  have u5 := forceTrue (fun h => c707 left right h h1)
  have u6 := forceFalse (fun h => c80 left right u5 h h1)
  have u7 := forceFalse (fun h => c254 left right h u2 u4)
  have u8 := forceFalse (fun h => c76 left right u5 h u7)
  have u9 := forceFalse (fun h => c393 left right h u6 u8)
  have u10 := forceFalse (fun h => c390 left right h u9 u4)
  have u11 := forceTrue (fun h => c562 left right h h1 u1)
  have u12 := forceFalse (fun h => c81 left right u5 h h1)
  have u13 := forceFalse (fun h => c436 left right h u11 u12)
  have u14 := forceFalse (fun h => c433 left right h u13 u9)
  have u15 := forceFalse (fun h => c426 left right h u14 u10)
  have u16 := forceFalse (fun h => c441 left right h u15 u2)
  have u17 := forceFalse (fun h => c152 left right h u11 u12)
  have u18 := forceFalse (fun h => c698 left right h h1)
  have u19 := forceTrue (fun h => c689 left right h u16 u2 u18 h0)
  have u20 := forceTrue (fun h => c688 left right h u16 u2 u18 h0)
  have u21 := forceFalse (fun h => c134 left right u19 h u4)
  have u22 := forceFalse (fun h => c91 left right h u20 u1)
  have u23 := forceTrue (fun h => c82 left right u5 u21 h)
  have u24 := forceTrue (fun h => c51 left right u23 u4 h)
  have u25 := forceFalse (fun h => c36 left right u24 h u22)
  have u26 := forceFalse (fun h => c73 left right u5 h u25)
  have u27 := forceTrue (fun h => c142 left right u19 h u25)
  exact c148 left right u27 u17 u26

private theorem c710 : before m (6, 19) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c378 left right h h0 u0)
  have u2 := forceTrue (fun h => c707 left right h h0)
  have u3 := forceFalse (fun h => c75 left right u2 h h0)
  have u4 := forceFalse (fun h => c548 left right h u1 u3)
  have u5 := forceFalse (fun h => c709 left right h h0)
  have u6 := forceTrue (fun h => c705 left right u5 h h0)
  have u7 := forceTrue (fun h => c553 left right u6 h u0)
  have u8 := forceTrue (fun h => c538 left right u7 h h0)
  have u9 := forceTrue (fun h => c541 left right u7 u4 h)
  have u10 := forceFalse (fun h => c297 left right h u8 u1)
  exact c291 left right u9 h0 u10

private theorem c711 : before m (6, 9) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  exact c349 left right u0 h0 u1

private theorem c712 : before m (11, 19) = false → before m (18, 20) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceTrue (fun h => c711 left right h)
  have u3 := forceTrue (fun h => c42 left right h1 u0 h)
  have u4 := forceTrue (fun h => c347 left right u0 h h0)
  have u5 := forceTrue (fun h => c341 left right u0 u4 h)
  have u6 := forceTrue (fun h => c328 left right u3 u5 h)
  have u7 := forceTrue (fun h => c505 left right u5 h h0)
  have u8 := forceTrue (fun h => c492 left right u6 h u1)
  have u9 := forceTrue (fun h => c494 left right u6 h u1)
  have u10 := forceTrue (fun h => c495 left right u6 h u1)
  have u11 := forceFalse (fun h => c100 left right h u7 u1)
  have u12 := forceTrue (fun h => c302 left right u8 u7 h)
  have u13 := forceFalse (fun h => c135 left right u10 h h0)
  have u14 := forceFalse (fun h => c36 left right h1 h u11)
  have u15 := forceTrue (fun h => c314 left right u12 h u13)
  have u16 := forceTrue (fun h => c215 left right u9 h u14)
  have u17 := forceTrue (fun h => c317 left right u15 h h2)
  have u18 := forceFalse (fun h => c40 left right h1 u16 h)
  exact c323 left right u17 u2 u18

private theorem c713 : before m (2, 20) = true → before m (14, 19) = false → before m (9, 11) = false → before m (18, 20) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceTrue (fun h => c711 left right h)
  have u3 := forceFalse (fun h => c41 left right h3 h u0)
  have u4 := forceFalse (fun h => c256 left right h u3 h1)
  have u5 := forceTrue (fun h => c492 left right h0 h u1)
  have u6 := forceTrue (fun h => c494 left right h0 h u1)
  have u7 := forceTrue (fun h => c304 left right u5 h u4)
  have u8 := forceTrue (fun h => c215 left right u6 h h1)
  have u9 := forceTrue (fun h => c320 left right u7 u2 h)
  have u10 := forceFalse (fun h => c40 left right h3 u8 h)
  exact c372 left right u9 u10 h2

private theorem c714 : before m (14, 20) = false → before m (12, 19) = true → before m (11, 14) = true → before m (9, 11) = false → before m (18, 20) = true → before m (16, 19) = true → before m (1, 19) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceTrue (fun h => c711 left right h)
  have u3 := forceTrue (fun h => c42 left right h4 u1 h)
  have u4 := forceFalse (fun h => c79 left right h5 h u0)
  have u5 := forceFalse (fun h => c74 left right h5 h h0)
  have u6 := forceFalse (fun h => c36 left right h4 h h0)
  have u7 := forceFalse (fun h => c73 left right h5 h u6)
  have u8 := forceTrue (fun h => c142 left right h1 h u6)
  have u9 := forceTrue (fun h => c148 left right u8 h u7)
  have u10 := forceFalse (fun h => c150 left right u9 h u4)
  have u11 := forceTrue (fun h => c157 left right u9 h u5)
  have u12 := forceTrue (fun h => c158 left right u11 h2 h)
  have u13 := forceFalse (fun h => c713 left right h u6 h3 h4)
  have u14 := forceFalse (fun h => c329 left right u3 h u13)
  have u15 := forceFalse (fun h => c328 left right u3 h u13)
  have u16 := forceFalse (fun h => c343 left right u1 h u15)
  have u17 := forceTrue (fun h => c542 left right h6 h u15)
  have u18 := forceTrue (fun h => c537 left right h6 h u15)
  have u19 := forceTrue (fun h => c534 left right h6 h u15)
  have u20 := forceFalse (fun h => c451 left right h u19 u16)
  have u21 := forceTrue (fun h => c48 left right h4 u17 h)
  have u22 := forceTrue (fun h => c331 left right u3 u18 h)
  have u23 := forceFalse (fun h => c458 left right u21 h u13)
  have u24 := forceFalse (fun h => c196 left right u12 h u22)
  have u25 := forceFalse (fun h => c313 left right h u24 u10)
  have u26 := forceFalse (fun h => c326 left right h u14 u25)
  have u27 := forceTrue (fun h => c561 left right u23 h u26)
  have u28 := forceTrue (fun h => c385 left right u2 h u26)
  exact c386 left right u28 u27 u20

private theorem c715 : before m (14, 20) = true → before m (6, 20) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceFalse (fun h => c100 left right h0 h u0)
  have u3 := forceTrue (fun h => c101 left right h0 h u1)
  have u4 := forceFalse (fun h => c478 left right h u2 u1)
  exact c329 left right h1 u3 u4

private theorem c716 : before m (18, 20) = true → before m (16, 19) = true → before m (1, 19) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c42 left right h0 u0 h)
  have u3 := forceTrue (fun h => c333 left right u2 h u1)
  have u4 := forceTrue (fun h => c712 left right h h0 h3)
  have u5 := forceFalse (fun h => c180 left right u4 h u1)
  have u6 := forceTrue (fun h => c182 left right u4 u3 h)
  have u7 := forceFalse (fun h => c715 left right h u2)
  have u8 := forceFalse (fun h => c36 left right h0 h u7)
  have u9 := forceFalse (fun h => c714 left right u7 h u6 u5 h0 h1 h2)
  have u10 := forceFalse (fun h => c713 left right h u8 u5 h0)
  have u11 := forceTrue (fun h => c564 left right h h3 u9)
  exact c329 left right u2 u11 u10

private theorem c717 : before m (12, 19) = false → before m (9, 11) = false → before m (2, 20) = false → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c711 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceTrue (fun h => c564 left right h h3 h0)
  have u3 := forceTrue (fun h => c342 left right u1 u2 h)
  have u4 := forceFalse (fun h => c403 left right h u2 h2)
  have u5 := forceFalse (fun h => c329 left right h u2 h2)
  have u6 := forceFalse (fun h => c607 left right h h1 u0 h2 u2)
  have u7 := forceFalse (fun h => c444 left right h u4 h1)
  have u8 := forceFalse (fun h => c171 left right h u1 u5)
  have u9 := forceFalse (fun h => c518 left right h h2 u6)
  have u10 := forceFalse (fun h => c440 left right h u7 h3)
  have u11 := forceFalse (fun h => c528 left right h u9 u8)
  have u12 := forceTrue (fun h => c503 left right u3 u9 h)
  have u13 := forceFalse (fun h => c515 left right h u11 u10)
  exact c303 left right u12 u13 h0

private theorem c718 : before m (2, 9) = true → before m (6, 20) = false → before m (9, 11) = false → before m (2, 20) = false → before m (9, 16) = false → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceTrue (fun h => c711 left right h)
  have u2 := forceFalse (fun h => c171 left right h u0 h1)
  have u3 := forceFalse (fun h => c68 left right h u0 h1)
  have u4 := forceTrue (fun h => c342 left right u0 h0 h)
  have u5 := forceFalse (fun h => c403 left right h h0 h3)
  have u6 := forceFalse (fun h => c607 left right h h2 u1 h3 h0)
  have u7 := forceFalse (fun h => c444 left right h u5 h2)
  have u8 := forceFalse (fun h => c518 left right h h3 u6)
  have u9 := forceFalse (fun h => c440 left right h u7 h5)
  have u10 := forceFalse (fun h => c528 left right h u8 u2)
  have u11 := forceTrue (fun h => c503 left right u4 u8 h)
  have u12 := forceTrue (fun h => c522 left right h0 u10 h)
  have u13 := forceTrue (fun h => c304 left right u11 u6 h)
  have u14 := forceFalse (fun h => c295 left right h u12 u9)
  have u15 := forceTrue (fun h => c252 left right u13 h0 h)
  have u16 := forceTrue (fun h => c580 left right u14 h u3)
  have u17 := forceTrue (fun h => c302 left right u11 u15 h)
  have u18 := forceFalse (fun h => c150 left right u16 h h4)
  exact c313 left right u17 u6 u18

private theorem c719 : before m (8, 12) = true → before m (4, 12) = false → before m (7, 12) = false → before m (2, 4) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c711 left right h)
  have u1 := forceFalse (fun h => c294 left right h0 h h2)
  have u2 := forceFalse (fun h => c295 left right h0 h h1)
  have u3 := forceTrue (fun h => c561 left right h3 h u1)
  exact c379 left right u0 u3 u2

private theorem c720 : before m (7, 11) = false → before m (2, 4) = false → before m (2, 9) = false → before m (11, 20) = false → before m (12, 20) = false → before m (16, 20) = false → before m (2, 20) = false → before m (14, 16) = false → before m (6, 14) = true → before m (9, 16) = false → before m (1, 5) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceTrue (fun h => c553 left right h10 h u0)
  have u3 := forceTrue (fun h => c544 left right u2 h0 h)
  have u4 := forceFalse (fun h => c518 left right h h6 h0)
  have u5 := forceFalse (fun h => c318 left right h h0 h11)
  have u6 := forceTrue (fun h => c182 left right u3 h8 h)
  have u7 := forceFalse (fun h => c528 left right h u4 h3)
  have u8 := forceFalse (fun h => c651 left right h h10 u7 u1)
  have u9 := forceFalse (fun h => c202 left right u6 h u8)
  have u10 := forceFalse (fun h => c440 left right h u9 h11)
  have u11 := forceFalse (fun h => c719 left right h u10 u5 h1)
  have u12 := forceTrue (fun h => c580 left right u11 h h5)
  have u13 := forceFalse (fun h => c150 left right u12 h h9)
  have u14 := forceTrue (fun h => c157 left right u12 h h7)
  have u15 := forceFalse (fun h => c313 left right h h0 u13)
  have u16 := forceTrue (fun h => c159 left right u14 h8 h)
  have u17 := forceFalse (fun h => c326 left right h h2 u15)
  have u18 := forceTrue (fun h => c361 left right u16 h h4)
  have u19 := forceTrue (fun h => c561 left right h1 h u17)
  exact c368 left right u18 u19 u10

private theorem c721 : before m (6, 20) = false → before m (9, 11) = false → before m (2, 20) = false → before m (14, 20) = false → before m (16, 19) = true → before m (1, 5) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceTrue (fun h => c711 left right h)
  have u3 := forceTrue (fun h => c710 left right h)
  have u4 := forceTrue (fun h => c717 left right h h1 h2 h6)
  have u5 := forceFalse (fun h => c74 left right h4 h h3)
  have u6 := forceTrue (fun h => c350 left right u3 h h3)
  have u7 := forceTrue (fun h => c553 left right h5 h u1)
  have u8 := forceFalse (fun h => c716 left right h h4 u7 h6)
  have u9 := forceFalse (fun h => c79 left right h4 h u0)
  have u10 := forceFalse (fun h => c68 left right h u3 h0)
  have u11 := forceFalse (fun h => c131 left right h u3 h0)
  have u12 := forceFalse (fun h => c171 left right h u3 h0)
  have u13 := forceFalse (fun h => c299 left right h u2 h0)
  have u14 := forceTrue (fun h => c384 left right u2 h h0)
  have u15 := forceFalse (fun h => c718 left right h h0 h1 h2 u9 h6)
  have u16 := forceFalse (fun h => c464 left right u14 h u15)
  have u17 := forceTrue (fun h => c720 left right h u16 u15 u12 u11 u10 h2 u5 u6 u9 h5 h6)
  have u18 := forceFalse (fun h => c197 left right h u17 u13)
  have u19 := forceFalse (fun h => c213 left right h u17 u13)
  have u20 := forceFalse (fun h => c195 left right h u18 u5)
  have u21 := forceTrue (fun h => c582 left right u19 h u10)
  have u22 := forceFalse (fun h => c149 left right u21 h u20)
  have u23 := forceFalse (fun h => c674 left right h4 u21 h u18 u8 u4)
  have u24 := forceFalse (fun h => c182 left right h u6 u22)
  have u25 := forceTrue (fun h => c362 left right u6 h u22)
  have u26 := forceFalse (fun h => c505 left right h u23 u24)
  exact c341 left right u3 u25 u26

private theorem c722 : before m (7, 11) = true → before m (6, 7) = true → before m (11, 14) = true → before m (6, 16) = true → before m (14, 16) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c319 left right h0 h3 h)
  have u1 := forceFalse (fun h => c196 left right h h0 h1)
  have u2 := forceTrue (fun h => c307 left right u0 h1 h)
  have u3 := forceFalse (fun h => c158 left right h h2 u1)
  exact c157 left right u2 u3 h4

private theorem c723 : before m (6, 20) = true → before m (2, 20) = false → before m (14, 20) = false → before m (16, 19) = true → before m (1, 5) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c710 left right h)
  have u3 := forceTrue (fun h => c711 left right h)
  have u4 := forceFalse (fun h => c74 left right h3 h h2)
  have u5 := forceTrue (fun h => c350 left right u2 h h2)
  have u6 := forceTrue (fun h => c553 left right h4 h u0)
  have u7 := forceFalse (fun h => c716 left right h h3 u6 h5)
  have u8 := forceFalse (fun h => c79 left right h3 h u1)
  have u9 := forceTrue (fun h => c334 left right h0 h u1)
  have u10 := forceFalse (fun h => c329 left right h0 h h1)
  have u11 := forceFalse (fun h => c328 left right h0 h h1)
  have u12 := forceFalse (fun h => c338 left right u2 h u11)
  have u13 := forceFalse (fun h => c341 left right u2 h u11)
  have u14 := forceFalse (fun h => c344 left right u2 h u11)
  have u15 := forceTrue (fun h => c536 left right u6 h u11)
  have u16 := forceTrue (fun h => c537 left right u6 h u11)
  have u17 := forceFalse (fun h => c263 left right h u12 u1)
  have u18 := forceTrue (fun h => c362 left right u5 u13 h)
  have u19 := forceFalse (fun h => c651 left right h h4 u14 u2)
  have u20 := forceTrue (fun h => c381 left right u3 u15 h)
  have u21 := forceTrue (fun h => c331 left right h0 u16 h)
  have u22 := forceFalse (fun h => c202 left right u18 h u19)
  have u23 := forceFalse (fun h => c464 left right u20 h u10)
  have u24 := forceFalse (fun h => c440 left right h u22 h5)
  have u25 := forceFalse (fun h => c722 left right h u21 u18 u9 u4)
  have u26 := forceFalse (fun h => c318 left right h u25 h5)
  have u27 := forceFalse (fun h => c719 left right h u24 u26 u23)
  have u28 := forceTrue (fun h => c358 left right u9 u27 h)
  have u29 := forceTrue (fun h => c581 left right u27 h u7)
  have u30 := forceFalse (fun h => c150 left right u28 h u8)
  have u31 := forceTrue (fun h => c145 left right u29 u5 h)
  have u32 := forceFalse (fun h => c313 left right h u25 u30)
  have u33 := forceTrue (fun h => c352 left right u31 h u17)
  have u34 := forceFalse (fun h => c326 left right h u10 u32)
  have u35 := forceFalse (fun h => c368 left right u33 h u24)
  exact c561 left right u23 u35 u34

private theorem c724 : before m (9, 11) = true → before m (18, 20) = false → before m (16, 19) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c180 left right h h0 u0)
  have u2 := forceFalse (fun h => c200 left right h h0 u0)
  have u3 := forceFalse (fun h => c51 left right h u1 h1)
  have u4 := forceFalse (fun h => c275 left right h h3 u2)
  have u5 := forceTrue (fun h => c583 left right u2 h h1)
  have u6 := forceTrue (fun h => c82 left right h2 h u3)
  have u7 := forceFalse (fun h => c218 left right h h0 u4)
  have u8 := forceFalse (fun h => c108 left right h u6 u1)
  have u9 := forceFalse (fun h => c134 left right h u6 u1)
  have u10 := forceFalse (fun h => c164 left right h u7 u9)
  have u11 := forceFalse (fun h => c52 left right h u5 u8)
  have u12 := forceFalse (fun h => c73 left right h2 h u8)
  exact c584 left right u10 u12 u11

private theorem c725 : before m (11, 19) = false → before m (12, 19) = true → before m (18, 20) = false → before m (16, 19) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c51 left right h h0 h2)
  have u1 := forceFalse (fun h => c134 left right h1 h h0)
  exact c82 left right h3 u1 u0

private theorem c726 : before m (7, 11) = true → before m (2, 14) = true → before m (12, 19) = true → before m (7, 20) = false → before m (16, 20) = false → before m (18, 20) = false → before m (16, 19) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c197 left right h h0 h3)
  have u1 := forceFalse (fun h => c213 left right h h0 h3)
  have u2 := forceFalse (fun h => c674 left right h6 h h1 u0 h5 h2)
  exact c582 left right u1 u2 h4

private theorem c727 : before m (6, 20) = false → before m (14, 20) = false → before m (16, 19) = true → before m (1, 5) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceTrue (fun h => c711 left right h)
  have u2 := forceFalse (fun h => c669 left right h)
  have u3 := forceFalse (fun h => c687 left right h)
  have u4 := forceTrue (fun h => c553 left right h3 h u2)
  have u5 := forceFalse (fun h => c716 left right h h2 u4 h4)
  have u6 := forceFalse (fun h => c724 left right h u5 h2 h4)
  have u7 := forceFalse (fun h => c79 left right h2 h u3)
  have u8 := forceFalse (fun h => c68 left right h u0 h0)
  have u9 := forceFalse (fun h => c299 left right h u1 h0)
  have u10 := forceTrue (fun h => c721 left right h0 u6 h h1 h2 h3 h4)
  have u11 := forceTrue (fun h => c495 left right u10 h u2)
  have u12 := forceTrue (fun h => c490 left right u10 h u3)
  have u13 := forceTrue (fun h => c478 left right u10 h u3)
  have u14 := forceTrue (fun h => c491 left right u10 h h1)
  have u15 := forceFalse (fun h => c726 left right h u13 u11 u9 u8 u5 h2)
  have u16 := forceFalse (fun h => c318 left right h u15 h4)
  have u17 := forceTrue (fun h => c313 left right u14 u15 h)
  have u18 := forceFalse (fun h => c294 left right h u12 u16)
  have u19 := forceFalse (fun h => c150 left right h u17 u7)
  exact c580 left right u18 u19 u8

private theorem c728 : before m (4, 20) = false → before m (1, 7) = false → before m (2, 20) = true → before m (1, 19) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c535 left right h3 h h0)
  have u1 := forceFalse (fun h => c530 left right h h1 h0)
  exact c466 left right h2 u0 u1

private theorem c729 : before m (7, 12) = true → before m (11, 14) = true → before m (2, 20) = true → before m (6, 20) = true → before m (14, 16) = false → before m (1, 19) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceTrue (fun h => c711 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c334 left right h3 h u1)
  have u3 := forceTrue (fun h => c318 left right h0 h h6)
  have u4 := forceTrue (fun h => c315 left right h0 u0 h)
  have u5 := forceFalse (fun h => c722 left right u3 h h1 u2 h4)
  have u6 := forceFalse (fun h => c370 left right u4 h u5)
  have u7 := forceTrue (fun h => c728 left right h u6 h2 h5)
  have u8 := forceFalse (fun h => c405 left right u7 h u1)
  have u9 := forceTrue (fun h => c411 left right u7 h u1)
  exact c682 left right u5 u9 u8 h2 h3

private theorem c730 : before m (14, 20) = false → before m (16, 19) = true → before m (1, 5) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceFalse (fun h => c687 left right h)
  have u3 := forceTrue (fun h => c553 left right h2 h u1)
  have u4 := forceFalse (fun h => c716 left right h h1 u3 h3)
  have u5 := forceFalse (fun h => c79 left right h1 h u2)
  have u6 := forceTrue (fun h => c350 left right u0 h h0)
  have u7 := forceFalse (fun h => c74 left right h1 h h0)
  have u8 := forceTrue (fun h => c727 left right h h0 h1 h2 h3)
  have u9 := forceTrue (fun h => c334 left right u8 h u2)
  have u10 := forceTrue (fun h => c723 left right u8 h h0 h1 h2 h3)
  have u11 := forceTrue (fun h => c495 left right u10 h u1)
  have u12 := forceTrue (fun h => c490 left right u10 h u2)
  have u13 := forceTrue (fun h => c478 left right u10 h u2)
  have u14 := forceTrue (fun h => c491 left right u10 h h0)
  have u15 := forceTrue (fun h => c725 left right h u11 u4 h1)
  have u16 := forceTrue (fun h => c182 left right u15 u6 h)
  have u17 := forceFalse (fun h => c729 left right h u16 u10 u8 u7 u3 h3)
  have u18 := forceFalse (fun h => c294 left right h u12 u17)
  have u19 := forceTrue (fun h => c358 left right u9 u18 h)
  have u20 := forceFalse (fun h => c150 left right u19 h u5)
  have u21 := forceTrue (fun h => c674 left right h1 u19 u13 h u4 u11)
  have u22 := forceTrue (fun h => c313 left right u14 h u20)
  have u23 := forceFalse (fun h => c196 left right u21 u22 h)
  have u24 := forceFalse (fun h => c331 left right u8 h u23)
  have u25 := forceTrue (fun h => c728 left right h u24 u10 u3)
  have u26 := forceFalse (fun h => c405 left right u25 h u2)
  have u27 := forceTrue (fun h => c411 left right u25 h u2)
  exact c682 left right u23 u27 u26 u10 u8

private theorem c731 : before m (16, 19) = true → before m (1, 5) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c553 left right h1 h u0)
  have u3 := forceFalse (fun h => c79 left right h0 h u1)
  have u4 := forceFalse (fun h => c716 left right h h0 u2 h2)
  have u5 := forceFalse (fun h => c724 left right h u4 h0 h2)
  have u6 := forceTrue (fun h => c730 left right h h0 h1 h2)
  have u7 := forceFalse (fun h => c100 left right u6 h u0)
  have u8 := forceTrue (fun h => c101 left right u6 h u1)
  have u9 := forceFalse (fun h => c715 left right u6 h)
  have u10 := forceFalse (fun h => c478 left right h u7 u1)
  exact c718 left right u8 u9 u5 u10 u3 h2

private theorem c732 : before m (2, 14) = false → before m (2, 20) = false → before m (16, 19) = false → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c711 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceTrue (fun h => c710 left right h)
  have u3 := forceFalse (fun h => c687 left right h)
  have u4 := forceTrue (fun h => c568 left right h h2 u1)
  have u5 := forceTrue (fun h => c339 left right u2 u4 h)
  have u6 := forceFalse (fun h => c328 left right h u5 h1)
  have u7 := forceFalse (fun h => c131 left right h u2 u6)
  have u8 := forceTrue (fun h => c351 left right u2 h h2)
  have u9 := forceFalse (fun h => c85 left right h u2 u6)
  have u10 := forceTrue (fun h => c356 left right u8 h u9)
  have u11 := forceTrue (fun h => c359 left right u10 h u6)
  have u12 := forceTrue (fun h => c549 left right u11 h u7)
  have u13 := forceTrue (fun h => c360 left right u10 h u6)
  have u14 := forceTrue (fun h => c460 left right u13 u12 h)
  have u15 := forceTrue (fun h => c463 left right u14 h h3)
  have u16 := forceFalse (fun h => c355 left right u8 h h1)
  have u17 := forceTrue (fun h => c500 left right u5 u16 h)
  have u18 := forceTrue (fun h => c391 left right u17 h h2)
  have u19 := forceFalse (fun h => c299 left right h u0 u6)
  have u20 := forceTrue (fun h => c506 left right u5 h h2)
  have u21 := forceFalse (fun h => c99 left right h u20 h1)
  have u22 := forceTrue (fun h => c350 left right u2 h u21)
  have u23 := forceFalse (fun h => c402 left right h u5 h1)
  have u24 := forceFalse (fun h => c388 left right h u5 h1)
  have u25 := forceTrue (fun h => c505 left right u5 h0 h)
  have u26 := forceFalse (fun h => c180 left right u25 h u3)
  have u27 := forceTrue (fun h => c187 left right u25 h h2)
  have u28 := forceTrue (fun h => c182 left right u25 u22 h)
  have u29 := forceFalse (fun h => c444 left right h u23 u26)
  have u30 := forceFalse (fun h => c191 left right u27 h u19)
  have u31 := forceFalse (fun h => c204 left right u28 h h0)
  have u32 := forceFalse (fun h => c440 left right h u29 h3)
  have u33 := forceFalse (fun h => c318 left right h u30 h3)
  have u34 := forceFalse (fun h => c397 left right h u24 u30)
  have u35 := forceFalse (fun h => c462 left right u14 h u31)
  have u36 := forceFalse (fun h => c719 left right h u32 u33 u35)
  have u37 := forceFalse (fun h => c400 left right h u15 u34)
  exact c392 left right u18 u37 u36

private theorem c733 : before m (4, 11) = false → before m (2, 20) = false → before m (16, 19) = false → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c711 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceFalse (fun h => c669 left right h)
  have u3 := forceTrue (fun h => c568 left right h h2 u2)
  have u4 := forceTrue (fun h => c339 left right u1 u3 h)
  have u5 := forceFalse (fun h => c328 left right h u4 h1)
  have u6 := forceFalse (fun h => c131 left right h u1 u5)
  have u7 := forceTrue (fun h => c351 left right u1 h h2)
  have u8 := forceFalse (fun h => c85 left right h u1 u5)
  have u9 := forceTrue (fun h => c356 left right u7 h u8)
  have u10 := forceTrue (fun h => c359 left right u9 h u5)
  have u11 := forceTrue (fun h => c549 left right u10 h u6)
  have u12 := forceTrue (fun h => c360 left right u9 h u5)
  have u13 := forceTrue (fun h => c460 left right u12 u11 h)
  have u14 := forceTrue (fun h => c463 left right u13 h h3)
  have u15 := forceFalse (fun h => c355 left right u7 h h1)
  have u16 := forceTrue (fun h => c500 left right u4 u15 h)
  have u17 := forceTrue (fun h => c391 left right u16 h h2)
  have u18 := forceTrue (fun h => c361 left right u9 h u6)
  have u19 := forceTrue (fun h => c499 left right u4 u15 h)
  have u20 := forceFalse (fun h => c299 left right h u0 u5)
  have u21 := forceFalse (fun h => c388 left right h u4 h1)
  have u22 := forceFalse (fun h => c516 left right h u15 h0)
  have u23 := forceFalse (fun h => c440 left right h h0 h3)
  have u24 := forceTrue (fun h => c565 left right u22 h u2)
  have u25 := forceFalse (fun h => c368 left right u18 h u23)
  have u26 := forceTrue (fun h => c187 left right u24 h h2)
  have u27 := forceTrue (fun h => c424 left right u19 u25 h)
  have u28 := forceFalse (fun h => c191 left right u26 h u20)
  have u29 := forceFalse (fun h => c318 left right h u28 h3)
  have u30 := forceFalse (fun h => c397 left right h u21 u28)
  have u31 := forceFalse (fun h => c294 left right h u27 u29)
  have u32 := forceFalse (fun h => c400 left right h u14 u30)
  exact c392 left right u17 u32 u31

private theorem c734 : before m (2, 20) = false → before m (1, 5) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceTrue (fun h => c711 left right h)
  have u3 := forceFalse (fun h => c687 left right h)
  have u4 := forceFalse (fun h => c731 left right h h1 h2)
  have u5 := forceTrue (fun h => c568 left right h u4 u0)
  have u6 := forceTrue (fun h => c339 left right u1 u5 h)
  have u7 := forceTrue (fun h => c553 left right h1 h u0)
  have u8 := forceFalse (fun h => c328 left right h u6 h0)
  have u9 := forceFalse (fun h => c402 left right h u6 h0)
  have u10 := forceFalse (fun h => c42 left right h u1 u8)
  have u11 := forceFalse (fun h => c299 left right h u2 u8)
  have u12 := forceTrue (fun h => c733 left right h h0 u4 h2)
  have u13 := forceTrue (fun h => c444 left right u12 u9 h)
  have u14 := forceFalse (fun h => c203 left right h u12 u9)
  have u15 := forceFalse (fun h => c180 left right h u13 u3)
  have u16 := forceTrue (fun h => c288 left right u13 h u4)
  have u17 := forceFalse (fun h => c275 left right h h2 u14)
  have u18 := forceTrue (fun h => c583 left right u14 h u10)
  have u19 := forceTrue (fun h => c544 left right u7 h u15)
  have u20 := forceFalse (fun h => c218 left right h u13 u17)
  have u21 := forceTrue (fun h => c114 left right u18 u13 h)
  have u22 := forceFalse (fun h => c191 left right h u19 u11)
  have u23 := forceTrue (fun h => c265 left right u21 h2 h)
  have u24 := forceFalse (fun h => c267 left right h h2 u22)
  have u25 := forceFalse (fun h => c108 left right h u23 u15)
  have u26 := forceFalse (fun h => c134 left right h u23 u15)
  have u27 := forceFalse (fun h => c118 left right h u16 u24)
  have u28 := forceFalse (fun h => c52 left right h u18 u25)
  have u29 := forceFalse (fun h => c164 left right h u20 u26)
  exact c584 left right u29 u27 u28

private theorem c735 : before m (9, 11) = true → before m (10, 14) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c200 left right h h0 u0)
  have u2 := forceTrue (fun h => c218 left right h1 h0 h)
  exact c275 left right u2 h2 u1

private theorem c736 : before m (1, 5) = true → before m (9, 12) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c711 left right h)
  have u2 := forceFalse (fun h => c687 left right h)
  have u3 := forceTrue (fun h => c553 left right h0 h u0)
  have u4 := forceFalse (fun h => c731 left right h h0 h1)
  have u5 := forceTrue (fun h => c734 left right h h0 h1)
  have u6 := forceTrue (fun h => c492 left right u5 h u0)
  have u7 := forceTrue (fun h => c495 left right u5 h u0)
  have u8 := forceTrue (fun h => c497 left right u5 h u0)
  have u9 := forceFalse (fun h => c266 left right h u5 u2)
  have u10 := forceTrue (fun h => c478 left right u5 h u2)
  have u11 := forceFalse (fun h => c55 left right u8 h u10)
  have u12 := forceFalse (fun h => c255 left right h u9 u4)
  have u13 := forceFalse (fun h => c100 left right h u10 u0)
  have u14 := forceFalse (fun h => c109 left right h u11 u4)
  have u15 := forceTrue (fun h => c304 left right u6 h u12)
  have u16 := forceTrue (fun h => c493 left right u5 h u13)
  have u17 := forceFalse (fun h => c52 left right u8 h u14)
  have u18 := forceFalse (fun h => c735 left right h u16 h1)
  have u19 := forceFalse (fun h => c713 left right u5 u14 u18 h)
  have u20 := forceTrue (fun h => c583 left right h u17 u19)
  have u21 := forceTrue (fun h => c135 left right u7 u20 h)
  have u22 := forceTrue (fun h => c187 left right u21 h u4)
  have u23 := forceTrue (fun h => c191 left right u22 u15 h)
  have u24 := forceFalse (fun h => c190 left right u22 u15 h)
  have u25 := forceTrue (fun h => c299 left right u23 u1 h)
  have u26 := forceFalse (fun h => c331 left right u25 h u24)
  have u27 := forceTrue (fun h => c728 left right h u26 u5 u3)
  have u28 := forceFalse (fun h => c405 left right u27 h u2)
  have u29 := forceTrue (fun h => c411 left right u27 h u2)
  exact c682 left right u24 u29 u28 u5 u25

private theorem c737 : before m (16, 19) = false → before m (11, 19) = true → before m (2, 20) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c711 left right h)
  have u2 := forceFalse (fun h => c687 left right h)
  have u3 := forceFalse (fun h => c266 left right h h2 u2)
  have u4 := forceTrue (fun h => c492 left right h2 h u0)
  have u5 := forceFalse (fun h => c255 left right h u3 h0)
  have u6 := forceTrue (fun h => c187 left right h1 h h0)
  have u7 := forceTrue (fun h => c304 left right u4 h u5)
  have u8 := forceTrue (fun h => c191 left right u6 u7 h)
  have u9 := forceFalse (fun h => c190 left right u6 u7 h)
  have u10 := forceTrue (fun h => c181 left right h1 u7 h)
  have u11 := forceTrue (fun h => c299 left right u8 u1 h)
  have u12 := forceFalse (fun h => c331 left right u11 h u9)
  have u13 := forceTrue (fun h => c728 left right h u12 h2 u10)
  have u14 := forceFalse (fun h => c405 left right u13 h u2)
  have u15 := forceTrue (fun h => c411 left right u13 h u2)
  exact c682 left right u9 u15 u14 h2 u11

private theorem c738 : before m (6, 20) = true → before m (7, 11) = true → before m (4, 20) = true → before m (11, 14) = true → before m (2, 20) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c411 left right h2 h u1)
  have u3 := forceFalse (fun h => c405 left right h2 h u1)
  have u4 := forceTrue (fun h => c478 left right h4 h u1)
  have u5 := forceFalse (fun h => c100 left right h u4 u0)
  have u6 := forceTrue (fun h => c495 left right h4 h u0)
  have u7 := forceTrue (fun h => c135 left right u6 h3 h)
  have u8 := forceTrue (fun h => c737 left right h u7 h4)
  have u9 := forceFalse (fun h => c74 left right u8 h u5)
  have u10 := forceTrue (fun h => c334 left right h0 h u1)
  have u11 := forceTrue (fun h => c682 left right h u2 u3 h4 h0)
  exact c722 left right h1 u11 h3 u10 u9

private theorem c739 : before m (7, 11) = true → before m (4, 20) = true → before m (11, 14) = true → before m (2, 20) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceTrue (fun h => c710 left right h)
  have u3 := forceTrue (fun h => c711 left right h)
  have u4 := forceTrue (fun h => c495 left right h3 h u1)
  have u5 := forceTrue (fun h => c135 left right u4 h2 h)
  have u6 := forceTrue (fun h => c737 left right h u5 h3)
  have u7 := forceTrue (fun h => c478 left right h3 h u0)
  have u8 := forceTrue (fun h => c181 left right u5 h0 h)
  have u9 := forceFalse (fun h => c716 left right h u6 u8 h4)
  have u10 := forceFalse (fun h => c738 left right h h0 h1 h2 h3)
  have u11 := forceFalse (fun h => c68 left right h u2 u10)
  have u12 := forceFalse (fun h => c299 left right h u3 u10)
  exact c726 left right h0 u7 u4 u12 u11 u9 u6

private theorem c740 : before m (12, 16) = false → before m (8, 12) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceFalse (fun h => c358 left right h h1 h0)
  have u3 := forceTrue (fun h => c580 left right h1 h0 h)
  have u4 := forceFalse (fun h => c334 left right h u2 u1)
  exact c68 left right u3 u0 u4

private theorem c741 : before m (7, 11) = false → before m (9, 16) = false → before m (2, 20) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c478 left right h2 h u1)
  have u3 := forceTrue (fun h => c492 left right h2 h u0)
  have u4 := forceTrue (fun h => c302 left right u3 u2 h)
  have u5 := forceTrue (fun h => c490 left right h2 h u1)
  have u6 := forceFalse (fun h => c318 left right h h0 h3)
  have u7 := forceTrue (fun h => c313 left right u4 h0 h)
  have u8 := forceFalse (fun h => c294 left right h u5 u6)
  have u9 := forceFalse (fun h => c150 left right h u7 h1)
  exact c740 left right u9 u8

private theorem c742 : before m (11, 14) = true → before m (2, 20) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c710 left right h)
  have u3 := forceTrue (fun h => c495 left right h1 h u0)
  have u4 := forceFalse (fun h => c736 left right h h2)
  have u5 := forceTrue (fun h => c135 left right u3 h0 h)
  have u6 := forceTrue (fun h => c737 left right h u5 h1)
  have u7 := forceFalse (fun h => c79 left right u6 h u1)
  have u8 := forceTrue (fun h => c741 left right h u7 h1 h2)
  have u9 := forceTrue (fun h => c181 left right u5 u8 h)
  have u10 := forceFalse (fun h => c739 left right u8 h h0 h1 h2)
  have u11 := forceTrue (fun h => c467 left right h1 h u10)
  have u12 := forceTrue (fun h => c535 left right u9 h u10)
  have u13 := forceFalse (fun h => c336 left right u2 h u12)
  have u14 := forceFalse (fun h => c529 left right h u12 u4)
  exact c526 left right u11 u14 u13

private theorem c743 : before m (2, 20) = true → before m (9, 12) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c495 left right h0 h u0)
  have u3 := forceTrue (fun h => c496 left right h0 h u0)
  have u4 := forceTrue (fun h => c497 left right h0 h u0)
  have u5 := forceTrue (fun h => c478 left right h0 h u1)
  have u6 := forceFalse (fun h => c55 left right u4 h u5)
  have u7 := forceFalse (fun h => c742 left right h h0 h1)
  have u8 := forceFalse (fun h => c184 left right h u5 u7)
  have u9 := forceFalse (fun h => c712 left right u8 h h1)
  have u10 := forceFalse (fun h => c725 left right u8 u2 u9 h)
  have u11 := forceTrue (fun h => c583 left right u7 h u9)
  have u12 := forceFalse (fun h => c109 left right h u6 u10)
  exact c86 left right u3 u11 u12

private theorem c744 : before m (16, 19) = false → before m (11, 14) = false → before m (9, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceTrue (fun h => c711 left right h)
  have u3 := forceFalse (fun h => c275 left right h h2 h1)
  have u4 := forceFalse (fun h => c743 left right h h2)
  have u5 := forceTrue (fun h => c351 left right u1 h h0)
  have u6 := forceTrue (fun h => c568 left right h h0 u0)
  have u7 := forceTrue (fun h => c732 left right h u4 h0 h2)
  have u8 := forceTrue (fun h => c733 left right h u4 h0 h2)
  have u9 := forceFalse (fun h => c355 left right u5 h u4)
  have u10 := forceTrue (fun h => c339 left right u1 u6 h)
  have u11 := forceFalse (fun h => c184 left right h u7 h1)
  have u12 := forceTrue (fun h => c499 left right u10 u9 h)
  have u13 := forceFalse (fun h => c328 left right h u10 u4)
  have u14 := forceFalse (fun h => c402 left right h u10 u4)
  have u15 := forceTrue (fun h => c347 left right u1 h u11)
  have u16 := forceFalse (fun h => c254 left right h h2 u11)
  have u17 := forceFalse (fun h => c712 left right u11 h h2)
  have u18 := forceTrue (fun h => c427 left right u12 h u16)
  have u19 := forceFalse (fun h => c299 left right h u2 u13)
  have u20 := forceTrue (fun h => c444 left right u8 u14 h)
  have u21 := forceFalse (fun h => c456 left right h u9 u14)
  have u22 := forceTrue (fun h => c518 left right u15 u4 h)
  have u23 := forceTrue (fun h => c583 left right h1 h u17)
  have u24 := forceFalse (fun h => c191 left right h u22 u19)
  have u25 := forceTrue (fun h => c288 left right u20 h h0)
  have u26 := forceFalse (fun h => c218 left right h u20 u3)
  have u27 := forceTrue (fun h => c431 left right u18 u21 h)
  have u28 := forceFalse (fun h => c267 left right h h2 u24)
  have u29 := forceTrue (fun h => c265 left right u27 h2 h)
  have u30 := forceFalse (fun h => c118 left right h u25 u28)
  have u31 := forceFalse (fun h => c108 left right h u29 u11)
  have u32 := forceFalse (fun h => c134 left right h u29 u11)
  have u33 := forceFalse (fun h => c52 left right h u23 u31)
  have u34 := forceFalse (fun h => c164 left right h u26 u32)
  exact c584 left right u34 u30 u33

private theorem c745 : before m (11, 19) = false → before m (16, 19) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c743 left right h h2)
  have u1 := forceFalse (fun h => c712 left right h0 h h2)
  have u2 := forceFalse (fun h => c725 left right h0 h u1 h1)
  have u3 := forceFalse (fun h => c724 left right h u1 h1 h2)
  exact c717 left right u2 u3 u0 h2

private theorem c746 : before m (11, 14) = false → before m (9, 12) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceFalse (fun h => c743 left right h h1)
  have u3 := forceTrue (fun h => c744 left right h h0 h1)
  have u4 := forceFalse (fun h => c79 left right u3 h u1)
  have u5 := forceTrue (fun h => c745 left right h u3 h1)
  have u6 := forceFalse (fun h => c180 left right u5 h u1)
  have u7 := forceFalse (fun h => c182 left right u5 h h0)
  have u8 := forceTrue (fun h => c350 left right u0 u7 h)
  have u9 := forceFalse (fun h => c333 left right h u7 u1)
  have u10 := forceTrue (fun h => c101 left right u8 h u1)
  exact c718 left right u10 u9 u6 u2 u4 h1

private theorem c748 : before m (2, 19) = false → before m (4, 8) = true → before m (1, 19) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceFalse (fun h => c343 left right u0 h h0)
  have u2 := forceTrue (fun h => c534 left right h2 h h0)
  exact c451 left right h1 u2 u1

private theorem c749 : before m (6, 12) = false → before m (9, 18) = false → before m (6, 14) = true → before m (18, 20) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c352 left right h h0 h1)
  have u1 := forceTrue (fun h => c577 left right h0 h h3)
  exact c145 left right u1 h2 u0

private theorem c750 : before m (4, 11) = true → before m (1, 19) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceTrue (fun h => c746 left right h h2)
  have u2 := forceFalse (fun h => c743 left right h h2)
  have u3 := forceTrue (fun h => c203 left right u1 h0 h)
  have u4 := forceTrue (fun h => c202 left right u1 h0 h)
  have u5 := forceFalse (fun h => c402 left right u3 h u2)
  have u6 := forceFalse (fun h => c336 left right u0 u4 h)
  exact c534 left right h1 u6 u5

private theorem c751 : before m (7, 11) = false → before m (7, 14) = true → before m (4, 12) = false → before m (2, 4) = false → before m (9, 16) = false → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c318 left right h h0 h5)
  have u1 := forceFalse (fun h => c719 left right h h2 u0 h3)
  have u2 := forceTrue (fun h => c740 left right h u1)
  have u3 := forceFalse (fun h => c150 left right u2 h h4)
  exact c313 left right h1 h0 u3

private theorem c752 : before m (7, 11) = true → before m (14, 16) = false → before m (7, 20) = false → before m (16, 20) = false → before m (11, 14) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c197 left right h h0 h2)
  have u1 := forceFalse (fun h => c213 left right h h0 h2)
  have u2 := forceFalse (fun h => c158 left right h h4 u0)
  have u3 := forceTrue (fun h => c582 left right u1 h h3)
  exact c157 left right u3 u2 h1

private theorem c753 : before m (4, 12) = false → before m (7, 11) = false → before m (14, 16) = false → before m (2, 4) = false → before m (6, 14) = true → before m (2, 9) = false → before m (12, 20) = false → before m (9, 16) = false → before m (9, 12) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceFalse (fun h => c318 left right h h1 h8)
  have u1 := forceFalse (fun h => c751 left right h1 h h0 h3 h7 h8)
  have u2 := forceFalse (fun h => c719 left right h h0 u0 h3)
  have u3 := forceFalse (fun h => c326 left right h h5 u1)
  have u4 := forceTrue (fun h => c740 left right h u2)
  have u5 := forceTrue (fun h => c561 left right h3 h u3)
  have u6 := forceTrue (fun h => c157 left right u4 h h2)
  have u7 := forceFalse (fun h => c368 left right h u5 h0)
  have u8 := forceTrue (fun h => c159 left right u6 h4 h)
  exact c361 left right u8 u7 h6

private theorem c754 : before m (6, 20) = false → before m (16, 19) = true → before m (9, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c711 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceFalse (fun h => c687 left right h)
  have u3 := forceFalse (fun h => c79 left right h1 h u2)
  have u4 := forceTrue (fun h => c746 left right h h2)
  have u5 := forceFalse (fun h => c200 left right u4 h u2)
  have u6 := forceFalse (fun h => c743 left right h h2)
  have u7 := forceFalse (fun h => c42 left right h u1 h0)
  have u8 := forceFalse (fun h => c68 left right h u1 h0)
  have u9 := forceFalse (fun h => c131 left right h u1 h0)
  have u10 := forceFalse (fun h => c171 left right h u1 h0)
  have u11 := forceFalse (fun h => c299 left right h u0 h0)
  have u12 := forceTrue (fun h => c384 left right u0 h h0)
  have u13 := forceFalse (fun h => c718 left right h h0 u5 u6 u3 h2)
  have u14 := forceTrue (fun h => c208 left right u4 h u10)
  have u15 := forceFalse (fun h => c101 left right h u13 u2)
  have u16 := forceFalse (fun h => c464 left right u12 h u13)
  have u17 := forceFalse (fun h => c74 left right h1 h u15)
  have u18 := forceFalse (fun h => c752 left right h u17 u11 u8 u4)
  have u19 := forceTrue (fun h => c753 left right h u18 u17 u16 u14 u13 u9 u3 h2)
  have u20 := forceTrue (fun h => c440 left right u19 h h2)
  have u21 := forceTrue (fun h => c203 left right u4 u20 h)
  have u22 := forceFalse (fun h => c750 left right u20 h h2)
  have u23 := forceFalse (fun h => c402 left right u21 h u6)
  have u24 := forceFalse (fun h => c345 left right u1 h u22)
  have u25 := forceFalse (fun h => c338 left right u1 h u23)
  have u26 := forceTrue (fun h => c560 left right u24 h u7)
  exact c263 left right u26 u25 u2

private theorem c755 : before m (1, 19) = false → before m (9, 18) = false → before m (2, 16) = false → before m (14, 20) = false → before m (16, 19) = true → before m (12, 19) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceFalse (fun h => c345 left right u0 h h0)
  have u3 := forceFalse (fun h => c554 left right h h0 u1)
  have u4 := forceTrue (fun h => c560 left right u2 h1 h)
  have u5 := forceFalse (fun h => c153 left right h u3 h2)
  have u6 := forceFalse (fun h => c36 left right u4 h h3)
  have u7 := forceFalse (fun h => c73 left right h4 h u6)
  have u8 := forceTrue (fun h => c142 left right h5 h u6)
  exact c148 left right u8 u5 u7

private theorem c756 : before m (16, 19) = true → before m (9, 12) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c710 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  have u2 := forceTrue (fun h => c711 left right h)
  have u3 := forceFalse (fun h => c743 left right h h1)
  have u4 := forceTrue (fun h => c746 left right h h1)
  have u5 := forceFalse (fun h => c200 left right u4 h u1)
  have u6 := forceTrue (fun h => c717 left right h u5 u3 h1)
  have u7 := forceFalse (fun h => c79 left right h0 h u1)
  have u8 := forceTrue (fun h => c754 left right h h0 h1)
  have u9 := forceTrue (fun h => c333 left right u8 h u1)
  have u10 := forceTrue (fun h => c334 left right u8 h u1)
  have u11 := forceFalse (fun h => c715 left right h u8)
  have u12 := forceFalse (fun h => c328 left right u8 h u3)
  have u13 := forceFalse (fun h => c329 left right u8 h u3)
  have u14 := forceFalse (fun h => c74 left right h0 h u11)
  have u15 := forceFalse (fun h => c338 left right u0 h u12)
  have u16 := forceFalse (fun h => c339 left right u0 h u12)
  have u17 := forceFalse (fun h => c263 left right h u15 u1)
  have u18 := forceTrue (fun h => c755 left right h u17 u16 u11 h0 u6)
  have u19 := forceFalse (fun h => c716 left right h h0 u18 h1)
  have u20 := forceFalse (fun h => c750 left right h u18 h1)
  have u21 := forceTrue (fun h => c536 left right u18 h u12)
  have u22 := forceTrue (fun h => c537 left right u18 h u12)
  have u23 := forceTrue (fun h => c749 left right h u17 u9 u19)
  have u24 := forceFalse (fun h => c440 left right h u20 h1)
  have u25 := forceTrue (fun h => c381 left right u2 u21 h)
  have u26 := forceTrue (fun h => c370 left right u23 u22 h)
  have u27 := forceFalse (fun h => c368 left right u23 h u24)
  have u28 := forceFalse (fun h => c464 left right u25 h u13)
  have u29 := forceFalse (fun h => c722 left right h u26 u4 u10 u14)
  have u30 := forceTrue (fun h => c561 left right u28 u27 h)
  have u31 := forceFalse (fun h => c751 left right u29 h u24 u28 u7 h1)
  exact c326 left right u30 u13 u31

private theorem c757 : before m (9, 12) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceFalse (fun h => c743 left right h h0)
  have u3 := forceTrue (fun h => c746 left right h h0)
  have u4 := forceFalse (fun h => c756 left right h h0)
  have u5 := forceTrue (fun h => c568 left right h u4 u0)
  have u6 := forceTrue (fun h => c733 left right h u2 u4 h0)
  have u7 := forceTrue (fun h => c339 left right u1 u5 h)
  have u8 := forceTrue (fun h => c203 left right u3 u6 h)
  exact c402 left right u8 u7 u2

private theorem c758 : before m (11, 20) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c757 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  exact c166 left right h0 u0 u1

private theorem c759 : before m (2, 20) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c757 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  exact c283 left right u0 h0 u1

private theorem c761 : before m (12, 14) = false → before m (16, 19) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c757 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  have u2 := forceTrue (fun h => c710 left right h)
  have u3 := forceFalse (fun h => c759 left right h)
  have u4 := forceTrue (fun h => c711 left right h)
  have u5 := forceTrue (fun h => c351 left right u2 h h1)
  have u6 := forceFalse (fun h => c355 left right u5 h u3)
  have u7 := forceTrue (fun h => c568 left right h h1 u1)
  have u8 := forceTrue (fun h => c339 left right u2 u7 h)
  have u9 := forceFalse (fun h => c402 left right h u8 u3)
  have u10 := forceFalse (fun h => c456 left right h u6 u9)
  have u11 := forceTrue (fun h => c499 left right u8 u6 h)
  have u12 := forceTrue (fun h => c281 left right u0 u11 h)
  have u13 := forceFalse (fun h => c652 left right h u4 u12 u10 u0)
  have u14 := forceTrue (fun h => c585 left right h h1 u1)
  have u15 := forceFalse (fun h => c87 left right h u14 u13)
  have u16 := forceTrue (fun h => c428 left right u11 h u15)
  have u17 := forceTrue (fun h => c431 left right u16 u10 h)
  have u18 := forceTrue (fun h => c260 left right u17 u4 h)
  have u19 := forceFalse (fun h => c107 left right h u18 u13)
  have u20 := forceTrue (fun h => c261 left right u17 u4 h)
  have u21 := forceFalse (fun h => c52 left right h u20 u19)
  have u22 := forceTrue (fun h => c504 left right u8 h u13)
  have u23 := forceFalse (fun h => c128 left right h u22 u3)
  have u24 := forceTrue (fun h => c156 left right u14 h0 h)
  have u25 := forceTrue (fun h => c584 left right h0 h u21)
  exact c116 left right u25 u24 u23

private theorem c762 : before m (16, 19) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c669 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceFalse (fun h => c759 left right h)
  have u3 := forceTrue (fun h => c757 left right h)
  have u4 := forceTrue (fun h => c711 left right h)
  have u5 := forceTrue (fun h => c351 left right u1 h h0)
  have u6 := forceTrue (fun h => c568 left right h h0 u0)
  have u7 := forceFalse (fun h => c355 left right u5 h u2)
  have u8 := forceTrue (fun h => c339 left right u1 u6 h)
  have u9 := forceFalse (fun h => c402 left right h u8 u2)
  have u10 := forceTrue (fun h => c499 left right u8 u7 h)
  have u11 := forceFalse (fun h => c456 left right h u7 u9)
  have u12 := forceTrue (fun h => c761 left right h h0)
  have u13 := forceFalse (fun h => c160 left right u12 u3 h)
  have u14 := forceFalse (fun h => c161 left right u12 u3 h)
  have u15 := forceFalse (fun h => c449 left right h u11 u14)
  have u16 := forceFalse (fun h => c379 left right u4 h u15)
  exact c424 left right u10 u16 u13

private theorem c763 : before m (9, 16) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c762 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  exact c79 left right u0 h0 u1

private theorem c766 : before m (6, 14) = false → before m (12, 16) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c687 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceTrue (fun h => c350 left right u1 h0 h)
  have u3 := forceFalse (fun h => c333 left right h h0 u0)
  have u4 := forceTrue (fun h => c90 left right u2 h1 h)
  exact c131 left right u4 u1 u3

private theorem c767 : before m (12, 16) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c759 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceTrue (fun h => c762 left right h)
  have u3 := forceFalse (fun h => c763 left right h)
  have u4 := forceTrue (fun h => c757 left right h)
  have u5 := forceFalse (fun h => c150 left right h0 h u3)
  have u6 := forceFalse (fun h => c198 left right h u4 u5)
  have u7 := forceTrue (fun h => c766 left right h h0)
  have u8 := forceFalse (fun h => c182 left right h u7 u6)
  have u9 := forceTrue (fun h => c362 left right u7 h u6)
  have u10 := forceTrue (fun h => c341 left right u1 u9 h)
  have u11 := forceFalse (fun h => c328 left right h u10 u0)
  have u12 := forceFalse (fun h => c42 left right h u1 u11)
  have u13 := forceTrue (fun h => c583 left right u6 h u12)
  have u14 := forceFalse (fun h => c725 left right u8 h u12 u2)
  have u15 := forceTrue (fun h => c111 left right u13 h0 h)
  have u16 := forceFalse (fun h => c87 left right h h0 u14)
  have u17 := forceFalse (fun h => c107 left right h u15 u14)
  have u18 := forceFalse (fun h => c72 left right u2 h u16)
  have u19 := forceFalse (fun h => c52 left right h u13 u17)
  have u20 := forceFalse (fun h => c269 left right h u3 u18)
  exact c284 left right u4 u20 u19

private theorem c769 : before m (2, 11) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c759 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  have u2 := forceTrue (fun h => c711 left right h)
  have u3 := forceFalse (fun h => c767 left right h)
  have u4 := forceTrue (fun h => c341 left right u1 h0 h)
  have u5 := forceTrue (fun h => c518 left right h0 u0 h)
  have u6 := forceFalse (fun h => c328 left right h u4 u0)
  have u7 := forceFalse (fun h => c68 left right h u1 u6)
  have u8 := forceFalse (fun h => c299 left right h u2 u6)
  have u9 := forceTrue (fun h => c582 left right h u3 u7)
  exact c213 left right u9 u5 u8

private theorem c770 : before m (11, 19) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c769 left right h)
  have u1 := forceFalse (fun h => c669 left right h)
  exact c565 left right u0 h0 u1

private theorem c771 : before m (2, 6) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c769 left right h)
  have u1 := forceFalse (fun h => c758 left right h)
  exact c528 left right h0 u0 u1

private theorem c773 : before m (9, 19) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c770 left right h)
  have u1 := forceTrue (fun h => c757 left right h)
  exact c179 left right u0 u1 h0

private theorem c774 : before m (2, 19) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c759 left right h)
  have u1 := forceFalse (fun h => c767 left right h)
  have u2 := forceFalse (fun h => c771 left right h)
  have u3 := forceTrue (fun h => c711 left right h)
  have u4 := forceTrue (fun h => c757 left right h)
  have u5 := forceFalse (fun h => c388 left right h h0 u0)
  have u6 := forceFalse (fun h => c402 left right h h0 u0)
  have u7 := forceTrue (fun h => c499 left right h0 u2 h)
  have u8 := forceTrue (fun h => c500 left right h0 u2 h)
  have u9 := forceFalse (fun h => c394 left right h u5 u1)
  have u10 := forceFalse (fun h => c456 left right h u2 u6)
  have u11 := forceTrue (fun h => c281 left right u4 u7 h)
  have u12 := forceTrue (fun h => c389 left right u8 u9 h)
  exact c652 left right u12 u3 u11 u10 u4

private theorem c775 : before m (2, 18) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c774 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  exact c338 left right u1 h0 u0

private theorem c777 : before m (2, 9) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c774 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  exact c342 left right u1 h0 u0

private theorem c778 : before m (2, 12) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c774 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  exact c340 left right u1 h0 u0

private theorem c781 : before m (9, 18) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c775 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  exact c263 left right h0 u0 u1

private theorem c782 : before m (7, 9) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c778 left right h)
  have u1 := forceTrue (fun h => c757 left right h)
  exact c278 left right u1 h0 u0

private theorem c784 : before m (14, 19) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c781 left right h)
  have u1 := forceTrue (fun h => c773 left right h)
  exact c256 left right u1 u0 h0

private theorem c785 : before m (6, 8) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c782 left right h)
  have u1 := forceTrue (fun h => c711 left right h)
  exact c385 left right u1 h0 u0

private theorem c786 : before m (1, 19) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c774 left right h)
  have u1 := forceTrue (fun h => c711 left right h)
  have u2 := forceTrue (fun h => c785 left right h)
  have u3 := forceFalse (fun h => c777 left right h)
  have u4 := forceFalse (fun h => c782 left right h)
  have u5 := forceTrue (fun h => c536 left right h0 h u0)
  have u6 := forceFalse (fun h => c748 left right u0 h h0)
  have u7 := forceTrue (fun h => c381 left right u1 u5 h)
  have u8 := forceFalse (fun h => c386 left right u2 h u6)
  have u9 := forceFalse (fun h => c464 left right u7 h u3)
  exact c561 left right u9 u8 u4

private theorem c787 : before m (14, 20) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c777 left right h)
  have u1 := forceFalse (fun h => c687 left right h)
  exact c101 left right h0 u0 u1

private theorem c788 : before m (18, 20) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c784 left right h)
  have u1 := forceFalse (fun h => c787 left right h)
  exact c36 left right h0 u0 u1

private theorem c790 : before m (1, 9) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c786 left right h)
  have u1 := forceTrue (fun h => c710 left right h)
  exact c345 left right u1 h0 u0

private theorem c800 : False := by
  have u0 := forceFalse (fun h => c790 left right h)
  have u1 := forceFalse (fun h => c788 left right h)
  have u2 := forceFalse (fun h => c781 left right h)
  exact c560 left right u0 u2 u1

omit left right
theorem excluded : ¬ TwoRound (identityWord 20) target := by
  rintro ⟨middle, first, second⟩
  exact c800 first second

end LocalFlips.Certificate.Core20
