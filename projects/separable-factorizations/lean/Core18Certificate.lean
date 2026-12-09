module

public import Core18Clauses

@[expose] public section

-- Generated reverse unit propagation from the LRAT trace.
namespace LocalFlips.Certificate.Core18

variable {m : List Nat} (left : OneRound (identityWord 18) m) (right : OneRound m target)
include left right

private theorem c849 : before m (1, 17) = true → before m (1, 14) = false → before m (9, 14) = false → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c769 left right h0 h1 h)
  have u1 := forceTrue (fun h => c770 left right h0 h1 h)
  have u2 := forceTrue (fun h => c771 left right h0 h1 h)
  have u3 := forceTrue (fun h => c21 left right h3 u0 h)
  have u4 := forceTrue (fun h => c14 left right h3 u1 h)
  have u5 := forceFalse (fun h => c7 left right h3 u2 h)
  have u6 := forceFalse (fun h => c626 left right u3 h h1)
  have u7 := forceTrue (fun h => c435 left right u4 h h2)
  have u8 := forceTrue (fun h => c764 left right h0 u6 h)
  exact c448 left right u7 u8 u5

private theorem c850 : before m (7, 17) = true → before m (10, 13) = false → before m (9, 13) = false → before m (2, 11) = false → before m (13, 16) = false → before m (1, 17) = false → before m (5, 14) = false → before m (4, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceTrue (fun h => c14 left right h8 h0 h)
  have u1 := forceFalse (fun h => c427 left right h0 h h5)
  have u2 := forceFalse (fun h => c432 left right u0 h h6)
  have u3 := forceTrue (fun h => c820 left right u1 h h4)
  have u4 := forceTrue (fun h => c827 left right h u2 h1)
  have u5 := forceTrue (fun h => c406 left right u3 h h2)
  have u6 := forceFalse (fun h => c576 left right h u4 h3)
  exact c413 left right u5 h7 u6

private theorem c851 : before m (11, 17) = true → before m (10, 14) = false → before m (13, 16) = false → before m (1, 17) = false → before m (5, 14) = false → before m (9, 14) = false → before m (14, 16) = true → before m (14, 17) = true → before m (2, 15) = false → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have u0 := forceFalse (fun h => c709 left right h h8 h2)
  have u1 := forceFalse (fun h => c123 left right h6 h u0)
  have u2 := forceTrue (fun h => c6 left right h9 h7 h)
  have u3 := forceTrue (fun h => c676 left right u2 h8 h)
  have u4 := forceTrue (fun h => c675 left right u2 h8 h)
  have u5 := forceTrue (fun h => c674 left right u2 h8 h)
  have u6 := forceFalse (fun h => c8 left right h9 h0 h)
  have u7 := forceTrue (fun h => c9 left right h9 h0 h)
  have u8 := forceTrue (fun h => c116 left right h6 h0 h)
  have u9 := forceFalse (fun h => c253 left right u7 h h5)
  have u10 := forceFalse (fun h => c259 left right u7 h u1)
  have u11 := forceFalse (fun h => c252 left right u7 h h1)
  have u12 := forceTrue (fun h => c250 left right u8 h h2)
  have u13 := forceFalse (fun h => c850 left right h u11 u9 u6 h2 h3 h4 u5 h9)
  have u14 := forceFalse (fun h => c107 left right h7 h u13)
  have u15 := forceTrue (fun h => c112 left right h7 h u13)
  have u16 := forceTrue (fun h => c547 left right u5 h u13)
  have u17 := forceFalse (fun h => c419 left right u4 h u13)
  have u18 := forceFalse (fun h => c569 left right h u15 h8)
  have u19 := forceFalse (fun h => c574 left right h u15 u10)
  have u20 := forceFalse (fun h => c355 left right u3 h u17)
  have u21 := forceFalse (fun h => c381 left right h u16 u18)
  have u22 := forceFalse (fun h => c591 left right h u19 h2)
  have u23 := forceFalse (fun h => c251 left right u12 h u21)
  have u24 := forceFalse (fun h => c476 left right h u16 u22)
  have u25 := forceFalse (fun h => c583 left right h u22 u14)
  have u26 := forceTrue (fun h => c820 left right h u23 h2)
  have u27 := forceTrue (fun h => c842 left right u24 h u11)
  have u28 := forceFalse (fun h => c528 left right h u16 u25)
  have u29 := forceTrue (fun h => c802 left right u26 h u20)
  have u30 := forceTrue (fun h => c350 left right u27 u29 h)
  exact c801 left right u30 h3 u28

private theorem c852 : before m (14, 16) = true → before m (14, 17) = true → before m (15, 17) = true → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c4 left right h4 h2 h)
  have u1 := forceTrue (fun h => c6 left right h4 h1 h)
  have u2 := forceTrue (fun h => c677 left right u1 u0 h)
  have u3 := forceTrue (fun h => c676 left right u1 u0 h)
  have u4 := forceTrue (fun h => c674 left right u1 u0 h)
  have u5 := forceFalse (fun h => c2 left right h4 h2 h)
  have u6 := forceFalse (fun h => c59 left right h3 h0 h)
  have u7 := forceFalse (fun h => c60 left right h3 h0 h)
  have u8 := forceFalse (fun h => c61 left right h3 h0 h)
  have u9 := forceFalse (fun h => c849 left right h u8 u6 h4)
  have u10 := forceFalse (fun h => c63 left right h3 h u9)
  have u11 := forceFalse (fun h => c709 left right h u0 u10)
  have u12 := forceFalse (fun h => c288 left right h u5 u10)
  have u13 := forceFalse (fun h => c118 left right h0 h u12)
  have u14 := forceFalse (fun h => c851 left right h u13 u10 u9 u7 u6 h0 h1 u0 h4)
  have u15 := forceTrue (fun h => c114 left right h1 h u14)
  have u16 := forceTrue (fun h => c113 left right h1 h u14)
  have u17 := forceTrue (fun h => c551 left right u4 h u14)
  have u18 := forceTrue (fun h => c363 left right u3 h u14)
  have u19 := forceFalse (fun h => c694 left right h u11 u14)
  have u20 := forceFalse (fun h => c221 left right u2 u15 h)
  have u21 := forceTrue (fun h => c223 left right u2 u17 h)
  have u22 := forceFalse (fun h => c222 left right u2 u18 h)
  have u23 := forceFalse (fun h => c370 left right h u16 u19)
  have u24 := forceFalse (fun h => c555 left right h u16 u19)
  have u25 := forceTrue (fun h => c74 left right h3 h u23)
  have u26 := forceFalse (fun h => c67 left right h3 h u23)
  have u27 := forceFalse (fun h => c69 left right h3 h u24)
  have u28 := forceTrue (fun h => c802 left right u25 h u22)
  have u29 := forceFalse (fun h => c298 left right h u18 u26)
  have u30 := forceFalse (fun h => c583 left right h u27 u20)
  have u31 := forceTrue (fun h => c812 left right u28 u9 h)
  have u32 := forceFalse (fun h => c528 left right h u21 u30)
  exact c539 left right u31 u32 u29

private theorem c853 : before m (11, 17) = false → before m (14, 16) = false → before m (11, 18) = true → before m (8, 18) = true → before m (4, 18) = true → before m (14, 17) = true → before m (1, 15) = false → before m (16, 17) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c108 left right h5 h h1)
  have u1 := forceTrue (fun h => c113 left right h5 h h0)
  have u2 := forceFalse (fun h => c775 left right h h6 h0)
  have u3 := forceTrue (fun h => c551 left right h4 h h0)
  have u4 := forceTrue (fun h => c363 left right h3 h h0)
  have u5 := forceFalse (fun h => c694 left right h u0 h0)
  have u6 := forceTrue (fun h => c229 left right h2 u1 h)
  have u7 := forceTrue (fun h => c223 left right h2 u3 h)
  have u8 := forceFalse (fun h => c222 left right h2 u4 h)
  have u9 := forceFalse (fun h => c370 left right h u1 u5)
  have u10 := forceFalse (fun h => c109 left right h5 h u5)
  have u11 := forceFalse (fun h => c571 left right h u6 u10)
  have u12 := forceTrue (fun h => c74 left right h7 h u9)
  have u13 := forceFalse (fun h => c67 left right h7 h u9)
  have u14 := forceFalse (fun h => c584 left right h u11 h1)
  have u15 := forceTrue (fun h => c802 left right u12 h u8)
  have u16 := forceFalse (fun h => c298 left right h u4 u13)
  have u17 := forceFalse (fun h => c528 left right h u7 u14)
  have u18 := forceTrue (fun h => c810 left right u15 h u16)
  exact c801 left right u18 u2 u17

private theorem c854 : before m (1, 8) = true → before m (10, 13) = false → before m (1, 14) = false → before m (1, 17) = false → before m (14, 16) = false → before m (8, 18) = true → before m (7, 18) = true → before m (4, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c427 left right h h0 h3)
  have u1 := forceFalse (fun h => c572 left right h h0 h2)
  have u2 := forceTrue (fun h => c547 left right h7 h u0)
  have u3 := forceFalse (fun h => c419 left right h6 h u0)
  have u4 := forceFalse (fun h => c584 left right h u1 h4)
  have u5 := forceFalse (fun h => c355 left right h5 h u3)
  have u6 := forceFalse (fun h => c528 left right h u2 u4)
  have u7 := forceTrue (fun h => c802 left right h0 h u5)
  have u8 := forceFalse (fun h => c539 left right h u6 h1)
  exact c812 left right u7 h3 u8

private theorem c855 : before m (10, 13) = false → before m (5, 12) = false → before m (1, 14) = false → before m (1, 17) = false → before m (2, 11) = false → before m (13, 16) = false → before m (14, 16) = false → before m (8, 18) = true → before m (7, 18) = true → before m (4, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have u0 := forceFalse (fun h => c516 left right h h1 h0)
  have u1 := forceFalse (fun h => c854 left right h h0 h2 h3 h6 h7 h8 h9)
  have u2 := forceTrue (fun h => c820 left right u1 h h5)
  have u3 := forceTrue (fun h => c407 left right u2 h h0)
  have u4 := forceFalse (fun h => c397 left right u2 h u0)
  have u5 := forceTrue (fun h => c413 left right u3 h9 h)
  have u6 := forceTrue (fun h => c827 left right h u4 h0)
  exact c576 left right u5 u6 h4

private theorem c856 : before m (1, 17) = false → before m (2, 11) = false → before m (6, 11) = false → before m (11, 17) = true → before m (5, 16) = false → before m (9, 16) = false → before m (13, 16) = false → before m (10, 16) = false → before m (14, 16) = false → before m (8, 18) = true → before m (7, 18) = true → before m (4, 18) = true → before m (2, 18) = true → before m (14, 17) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have u0 := forceFalse (fun h => c111 left right h13 h h0)
  have u1 := forceFalse (fun h => c234 left right h3 h h0)
  have u2 := forceFalse (fun h => c235 left right h3 h h0)
  have u3 := forceFalse (fun h => c346 left right h u1 h5)
  have u4 := forceFalse (fun h => c520 left right h u1 h4)
  have u5 := forceTrue (fun h => c855 left right h u4 u0 h0 h1 h6 h8 h9 h10 h11)
  have u6 := forceFalse (fun h => c240 left right h u5 h7)
  have u7 := forceFalse (fun h => c431 left right h h1 u6)
  have u8 := forceTrue (fun h => c362 left right h9 h u6)
  have u9 := forceTrue (fun h => c550 left right h11 h u6)
  have u10 := forceFalse (fun h => c447 left right h u7 u3)
  have u11 := forceFalse (fun h => c410 left right u8 h h2)
  have u12 := forceFalse (fun h => c412 left right u8 h u2)
  have u13 := forceFalse (fun h => c575 left right u9 h h1)
  have u14 := forceFalse (fun h => c576 left right u9 h h1)
  have u15 := forceFalse (fun h => c532 left right h u12 u11)
  have u16 := forceTrue (fun h => c666 left right h12 u13 h)
  have u17 := forceFalse (fun h => c351 left right h u14 u15)
  have u18 := forceTrue (fun h => c436 left right u16 u10 h)
  exact c106 left right h13 u18 u17

private theorem c857 : before m (10, 13) = true → before m (8, 10) = true → before m (3, 6) = true → before m (6, 11) = false → before m (10, 16) = false → before m (11, 18) = true → before m (4, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c240 left right h h0 h4)
  have u1 := forceTrue (fun h => c299 left right h0 h1 h)
  have u2 := forceFalse (fun h => c224 left right h5 h u0)
  have u3 := forceTrue (fun h => c550 left right h6 h u0)
  have u4 := forceFalse (fun h => c401 left right u1 h u2)
  have u5 := forceTrue (fun h => c580 left right u3 h h3)
  exact c592 left right u5 h2 u4

private theorem c858 : before m (14, 17) = true → before m (1, 15) = false → before m (5, 15) = false → before m (9, 15) = false → before m (13, 15) = false → before m (15, 17) = true → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c4 left right h7 h5 h)
  have u1 := forceFalse (fun h => c2 left right h7 h5 h)
  have u2 := forceTrue (fun h => c6 left right h7 h0 h)
  have u3 := forceTrue (fun h => c674 left right u2 u0 h)
  have u4 := forceTrue (fun h => c675 left right u2 u0 h)
  have u5 := forceTrue (fun h => c676 left right u2 u0 h)
  have u6 := forceTrue (fun h => c677 left right u2 u0 h)
  have u7 := forceFalse (fun h => c852 left right h h0 h5 h6 h7)
  have u8 := forceFalse (fun h => c289 left right h u1 u7)
  have u9 := forceFalse (fun h => c150 left right h h4 u7)
  have u10 := forceFalse (fun h => c331 left right h h3 u7)
  have u11 := forceFalse (fun h => c505 left right h h2 u7)
  have u12 := forceFalse (fun h => c783 left right h h1 u7)
  have u13 := forceTrue (fun h => c853 left right h u7 u6 u5 u3 h0 h1 h6)
  have u14 := forceFalse (fun h => c7 left right h7 u13 h)
  have u15 := forceFalse (fun h => c8 left right h7 u13 h)
  have u16 := forceTrue (fun h => c856 left right h u15 u14 u13 u11 u10 u9 u8 u7 u5 u4 u3 u2 h0)
  have u17 := forceTrue (fun h => c773 left right u16 h1 h)
  have u18 := forceTrue (fun h => c774 left right u16 h1 h)
  have u19 := forceTrue (fun h => c19 left right h7 u17 h)
  have u20 := forceTrue (fun h => c20 left right h7 u17 h)
  have u21 := forceTrue (fun h => c378 left right u18 h u7)
  have u22 := forceTrue (fun h => c376 left right u18 h u8)
  have u23 := forceFalse (fun h => c857 left right h u22 u19 u14 u8 u6 u3)
  have u24 := forceTrue (fun h => c767 left right u16 h u23)
  have u25 := forceTrue (fun h => c392 left right u21 u24 h)
  have u26 := forceFalse (fun h => c622 left right h u24 u12)
  have u27 := forceFalse (fun h => c246 left right h u25 u12)
  have u28 := forceFalse (fun h => c354 left right u5 h u26)
  have u29 := forceTrue (fun h => c362 left right u5 h u27)
  have u30 := forceTrue (fun h => c653 left right u20 u28 h)
  exact c410 left right u29 u30 u14

private theorem c859 : before m (11, 17) = true → before m (8, 18) = true → before m (7, 18) = true → before m (4, 18) = true → before m (10, 13) = false → before m (5, 16) = false → before m (13, 16) = false → before m (1, 17) = false → before m (14, 16) = false → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have u0 := forceFalse (fun h => c8 left right h9 h0 h)
  have u1 := forceFalse (fun h => c233 left right h0 h h7)
  have u2 := forceFalse (fun h => c234 left right h0 h h7)
  have u3 := forceTrue (fun h => c855 left right h4 h u1 h7 u0 h6 h8 h1 h2 h3)
  exact c520 left right u3 u2 h5

private theorem c860 : before m (1, 14) = false → before m (3, 12) = false → before m (8, 18) = true → before m (7, 18) = true → before m (4, 18) = true → before m (10, 13) = false → before m (5, 16) = false → before m (13, 16) = false → before m (1, 17) = false → before m (2, 17) = false → before m (14, 17) = false → before m (16, 17) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c62 left right h11 h h10)
  have u1 := forceFalse (fun h => c811 left right h h0 h10)
  have u2 := forceFalse (fun h => c854 left right h h5 h0 h8 u0 h2 h3 h4)
  have u3 := forceFalse (fun h => c791 left right h u1 h1)
  have u4 := forceTrue (fun h => c74 left right h11 u2 h)
  have u5 := forceFalse (fun h => c520 left right h u3 h6)
  have u6 := forceFalse (fun h => c370 left right u4 h h9)
  exact c855 left right h5 u5 h0 h8 u6 h7 u0 h2 h3 h4

private theorem c861 : before m (2, 18) = true → before m (4, 18) = true → before m (10, 13) = false → before m (5, 16) = false → before m (13, 16) = false → before m (1, 17) = false → before m (14, 17) = false → before m (15, 17) = true → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have u0 := forceFalse (fun h => c4 left right h9 h7 h)
  have u1 := forceFalse (fun h => c692 left right h u0 h6)
  have u2 := forceFalse (fun h => c62 left right h8 h h6)
  have u3 := forceTrue (fun h => c675 left right h0 u0 h)
  have u4 := forceTrue (fun h => c676 left right h0 u0 h)
  have u5 := forceTrue (fun h => c677 left right h0 u0 h)
  have u6 := forceTrue (fun h => c678 left right h0 u0 h)
  have u7 := forceFalse (fun h => c859 left right h u4 u3 h1 h2 h3 h4 h5 u2 h9)
  have u8 := forceFalse (fun h => c94 left right h7 h u7)
  have u9 := forceFalse (fun h => c99 left right h7 h u7)
  have u10 := forceTrue (fun h => c551 left right h1 h u7)
  have u11 := forceFalse (fun h => c250 left right h u8 h4)
  have u12 := forceFalse (fun h => c429 left right h u9 h6)
  have u13 := forceTrue (fun h => c223 left right u5 u10 h)
  have u14 := forceFalse (fun h => c224 left right u5 h u11)
  have u15 := forceFalse (fun h => c164 left right u6 h u14)
  have u16 := forceTrue (fun h => c860 left right h u15 u4 u3 h1 h2 h3 h4 h5 u1 h6 h8)
  have u17 := forceTrue (fun h => c787 left right u16 h u12)
  have u18 := forceFalse (fun h => c198 left right h u16 h5)
  have u19 := forceFalse (fun h => c156 left right u6 h u17)
  have u20 := forceTrue (fun h => c75 left right h8 h u18)
  have u21 := forceTrue (fun h => c77 left right h8 h u18)
  have u22 := forceTrue (fun h => c78 left right h8 h u18)
  have u23 := forceTrue (fun h => c790 left right u20 h u15)
  have u24 := forceTrue (fun h => c521 left right u21 h u19)
  have u25 := forceFalse (fun h => c344 left right u22 h u23)
  exact c535 left right u24 u13 u25

private theorem c862 : before m (4, 18) = true → before m (10, 13) = false → before m (5, 16) = false → before m (13, 16) = false → before m (9, 17) = false → before m (14, 17) = false → before m (1, 15) = false → before m (15, 17) = true → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have u0 := forceTrue (fun h => c32 left right h9 h1 h)
  have u1 := forceFalse (fun h => c777 left right h h6 h5)
  have u2 := forceFalse (fun h => c861 left right h h0 h1 h2 h3 u1 h5 h7 h8 h9)
  have u3 := forceFalse (fun h => c758 left right h h6 u2)
  have u4 := forceFalse (fun h => c541 left right h0 h u2)
  have u5 := forceFalse (fun h => c134 left right u0 h u3)
  have u6 := forceFalse (fun h => c544 left right h0 h u3)
  have u7 := forceTrue (fun h => c27 left right h9 u4 h)
  have u8 := forceTrue (fun h => c816 left right u5 u4 h)
  have u9 := forceFalse (fun h => c168 left right u7 h u2)
  have u10 := forceFalse (fun h => c183 left right u8 h h4)
  have u11 := forceTrue (fun h => c831 left right h u10 h5)
  have u12 := forceFalse (fun h => c403 left right h u11 u9)
  have u13 := forceFalse (fun h => c358 left right h u11 u2)
  have u14 := forceTrue (fun h => c820 left right h u12 h3)
  have u15 := forceTrue (fun h => c549 left right h0 h u13)
  exact c577 left right u15 u14 u6

private theorem c863 : before m (10, 13) = false → before m (15, 16) = true → before m (15, 17) = true → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c37 left right h4 h1 h)
  have u1 := forceFalse (fun h => c35 left right h4 h1 h)
  have u2 := forceFalse (fun h => c36 left right h4 h1 h)
  have u3 := forceFalse (fun h => c38 left right h4 h1 h)
  have u4 := forceFalse (fun h => c858 left right h u3 u0 u2 u1 h2 h3 h5)
  have u5 := forceFalse (fun h => c62 left right h3 h u4)
  have u6 := forceFalse (fun h => c505 left right h u0 u5)
  have u7 := forceFalse (fun h => c150 left right h u1 u5)
  have u8 := forceFalse (fun h => c321 left right h u2 u4)
  have u9 := forceTrue (fun h => c32 left right h5 h0 h)
  have u10 := forceFalse (fun h => c862 left right h h0 u6 u7 u8 u4 u3 h2 h3 h5)
  have u11 := forceTrue (fun h => c52 left right h4 h u10)
  have u12 := forceFalse (fun h => c759 left right h u3 u10)
  have u13 := forceFalse (fun h => c45 left right h4 h u10)
  have u14 := forceFalse (fun h => c134 left right u9 h u12)
  have u15 := forceFalse (fun h => c133 left right u9 h u12)
  have u16 := forceFalse (fun h => c23 left right h5 h u12)
  have u17 := forceFalse (fun h => c748 left right h u11 u15)
  have u18 := forceFalse (fun h => c721 left right h u11 u16)
  have u19 := forceFalse (fun h => c736 left right h u17 u13)
  have u20 := forceTrue (fun h => c831 left right u19 h u4)
  have u21 := forceFalse (fun h => c183 left right h u20 u8)
  have u22 := forceFalse (fun h => c337 left right u20 h u18)
  exact c816 left right u14 u22 u21

private theorem c864 : before m (4, 18) = false → before m (9, 17) = false → before m (10, 17) = false → before m (14, 17) = false → before m (1, 15) = false → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceTrue (fun h => c52 left right h5 h h0)
  have u1 := forceFalse (fun h => c759 left right h h4 h0)
  have u2 := forceFalse (fun h => c45 left right h5 h h0)
  have u3 := forceFalse (fun h => c23 left right h6 h u1)
  have u4 := forceFalse (fun h => c800 left right h u3 h3)
  have u5 := forceFalse (fun h => c811 left right h u3 h3)
  have u6 := forceFalse (fun h => c721 left right h u0 u3)
  have u7 := forceFalse (fun h => c815 left right h u4 h2)
  have u8 := forceFalse (fun h => c748 left right h u0 u5)
  have u9 := forceFalse (fun h => c736 left right h u8 u2)
  have u10 := forceTrue (fun h => c831 left right u9 h h3)
  have u11 := forceFalse (fun h => c183 left right h u10 h1)
  have u12 := forceFalse (fun h => c337 left right u10 h u6)
  exact c816 left right u7 u12 u11

private theorem c865 : before m (15, 16) = true → before m (15, 17) = true → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c4 left right h4 h1 h)
  have u1 := forceFalse (fun h => c2 left right h4 h1 h)
  have u2 := forceFalse (fun h => c35 left right h3 h0 h)
  have u3 := forceFalse (fun h => c36 left right h3 h0 h)
  have u4 := forceFalse (fun h => c37 left right h3 h0 h)
  have u5 := forceFalse (fun h => c38 left right h3 h0 h)
  have u6 := forceFalse (fun h => c858 left right h u5 u4 u3 u2 h1 h2 h4)
  have u7 := forceFalse (fun h => c62 left right h2 h u6)
  have u8 := forceFalse (fun h => c282 left right h u1 u6)
  have u9 := forceFalse (fun h => c692 left right h u0 u6)
  have u10 := forceFalse (fun h => c321 left right h u3 u6)
  have u11 := forceFalse (fun h => c777 left right h u5 u6)
  have u12 := forceFalse (fun h => c289 left right h u1 u7)
  have u13 := forceTrue (fun h => c863 left right h h0 h1 h2 h3 h4)
  have u14 := forceFalse (fun h => c240 left right h u13 u12)
  have u15 := forceTrue (fun h => c864 left right h u10 u8 u6 u5 h3 h4)
  have u16 := forceTrue (fun h => c550 left right u15 h u14)
  have u17 := forceTrue (fun h => c303 left right u13 u16 h)
  have u18 := forceTrue (fun h => c68 left right h2 u17 h)
  have u19 := forceFalse (fun h => c556 left right u18 h u11)
  have u20 := forceTrue (fun h => c74 left right h2 u19 h)
  have u21 := forceFalse (fun h => c372 left right u20 h u11)
  have u22 := forceFalse (fun h => c371 left right u20 h u9)
  have u23 := forceTrue (fun h => c75 left right h2 u21 h)
  have u24 := forceTrue (fun h => c831 left right u22 h u6)
  exact c183 left right u23 u24 u10

private theorem c866 : before m (14, 17) = false → before m (3, 14) = false → before m (12, 15) = true → before m (2, 5) = false → before m (11, 16) = false → before m (6, 15) = false → before m (10, 15) = false → before m (15, 17) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c282 left right h h6 h0)
  have u1 := forceFalse (fun h => c239 left right h h4 h0)
  have u2 := forceTrue (fun h => c828 left right h3 h u0)
  have u3 := forceFalse (fun h => c94 left right h7 h u1)
  have u4 := forceTrue (fun h => c534 left right u2 h h0)
  have u5 := forceFalse (fun h => c205 left right h2 h u3)
  have u6 := forceFalse (fun h => c510 left right u4 h h1)
  have u7 := forceFalse (fun h => c511 left right u4 h h1)
  have u8 := forceTrue (fun h => c835 left right u7 h u5)
  have u9 := forceTrue (fun h => c216 left right h2 u6 h)
  exact c380 left right u9 u8 h5

private theorem c867 : before m (4, 18) = true → before m (7, 16) = false → before m (11, 16) = false → before m (3, 16) = false → before m (15, 16) = false → before m (15, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c4 left right h6 h5 h)
  have u1 := forceFalse (fun h => c3 left right h6 h5 h)
  have u2 := forceFalse (fun h => c2 left right h6 h5 h)
  have u3 := forceTrue (fun h => c553 left right h0 h h4)
  have u4 := forceTrue (fun h => c550 left right h0 h h2)
  have u5 := forceFalse (fun h => c567 left right u3 h u0)
  have u6 := forceFalse (fun h => c568 left right u3 h u0)
  have u7 := forceFalse (fun h => c569 left right u3 h u0)
  have u8 := forceTrue (fun h => c27 left right h6 u5 h)
  have u9 := forceFalse (fun h => c576 left right u4 h u6)
  have u10 := forceTrue (fun h => c176 left right u8 h h4)
  have u11 := forceFalse (fun h => c157 left right u8 h h1)
  have u12 := forceFalse (fun h => c164 left right u8 h h3)
  have u13 := forceFalse (fun h => c210 left right u10 h u1)
  have u14 := forceFalse (fun h => c627 left right h u12 u13)
  have u15 := forceTrue (fun h => c866 left right h u14 u10 u9 h2 u1 u2 h5)
  have u16 := forceTrue (fun h => c6 left right h6 u15 h)
  have u17 := forceTrue (fun h => c676 left right u16 u0 h)
  have u18 := forceTrue (fun h => c665 left right u16 u7 h)
  have u19 := forceTrue (fun h => c367 left right u17 h h4)
  have u20 := forceFalse (fun h => c409 left right h u18 u11)
  exact c388 left right u19 u20 u2

private theorem c869 : before m (8, 15) = true → before m (11, 15) = false → before m (2, 18) = false → before m (11, 16) = false → before m (15, 16) = false → before m (2, 15) = false → before m (6, 15) = false → before m (10, 15) = false → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceFalse (fun h => c6 left right h8 h h2)
  have u1 := forceFalse (fun h => c239 left right h h3 u0)
  have u2 := forceFalse (fun h => c380 left right h0 h h6)
  have u3 := forceFalse (fun h => c382 left right h0 h h5)
  have u4 := forceFalse (fun h => c384 left right h0 h h5)
  have u5 := forceTrue (fun h => c386 left right h0 h5 h)
  have u6 := forceTrue (fun h => c837 left right u3 h h3)
  have u7 := forceTrue (fun h => c831 left right u4 h u0)
  have u8 := forceTrue (fun h => c26 left right h8 u4 h)
  have u9 := forceFalse (fun h => c357 left right u5 h h2)
  have u10 := forceFalse (fun h => c411 left right u6 h u2)
  have u11 := forceTrue (fun h => c312 left right u8 u9 h)
  have u12 := forceFalse (fun h => c269 left right h u9 u1)
  have u13 := forceFalse (fun h => c656 left right h u3 u10)
  have u14 := forceTrue (fun h => c176 left right u11 h h4)
  have u15 := forceFalse (fun h => c649 left right h u13 u2)
  have u16 := forceFalse (fun h => c207 left right u14 h h7)
  have u17 := forceFalse (fun h => c205 left right u14 h h1)
  have u18 := forceTrue (fun h => c339 left right u7 h u16)
  have u19 := forceTrue (fun h => c835 left right h u2 u17)
  have u20 := forceTrue (fun h => c347 left right u18 h u12)
  exact c524 left right u20 u19 u15

private theorem c870 : before m (12, 15) = true → before m (2, 11) = false → before m (9, 15) = false → before m (11, 15) = false → before m (14, 17) = false → before m (4, 9) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c205 left right h0 h h3)
  have u1 := forceFalse (fun h => c208 left right h0 h h2)
  have u2 := forceFalse (fun h => c746 left right h h1 u0)
  have u3 := forceTrue (fun h => c831 left right h u1 h4)
  exact c737 left right u3 u2 h5

private theorem c871 : before m (15, 17) = true → before m (15, 18) = true → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c2 left right h4 h0 h)
  have u1 := forceFalse (fun h => c3 left right h4 h0 h)
  have u2 := forceFalse (fun h => c4 left right h4 h0 h)
  have u3 := forceFalse (fun h => c865 left right h h0 h2 h3 h4)
  have u4 := forceFalse (fun h => c88 left right h1 h u3)
  have u5 := forceFalse (fun h => c82 left right h1 h u3)
  have u6 := forceFalse (fun h => c85 left right h1 h u3)
  have u7 := forceFalse (fun h => c867 left right h u6 u5 u4 u3 h0 h4)
  have u8 := forceFalse (fun h => c45 left right h3 h u7)
  have u9 := forceFalse (fun h => c674 left right h u2 u7)
  have u10 := forceFalse (fun h => c6 left right h4 h u9)
  have u11 := forceFalse (fun h => c239 left right h u5 u10)
  have u12 := forceFalse (fun h => c94 left right h0 h u11)
  have u13 := forceFalse (fun h => c869 left right h u12 u9 u5 u3 u2 u1 u0 h4)
  have u14 := forceFalse (fun h => c367 left right h u13 u3)
  have u15 := forceFalse (fun h => c415 left right h u13 u3)
  have u16 := forceTrue (fun h => c841 left right h u13 u3)
  have u17 := forceTrue (fun h => c25 left right h4 h u14)
  have u18 := forceFalse (fun h => c485 left right h u17 u9)
  have u19 := forceFalse (fun h => c507 left right h u17 u2)
  have u20 := forceFalse (fun h => c16 left right h4 h u18)
  have u21 := forceFalse (fun h => c327 left right h u19 u3)
  have u22 := forceFalse (fun h => c474 left right h u16 u20)
  have u23 := forceFalse (fun h => c322 left right h u21 u10)
  have u24 := forceFalse (fun h => c472 left right h u22 u15)
  have u25 := forceFalse (fun h => c97 left right h0 h u23)
  have u26 := forceFalse (fun h => c733 left right h u9 u24)
  have u27 := forceFalse (fun h => c870 left right h u26 u25 u12 u10 u8)
  have u28 := forceFalse (fun h => c176 left right h u27 u3)
  have u29 := forceFalse (fun h => c315 left right h u21 u28)
  have u30 := forceFalse (fun h => c230 left right h u11 u28)
  have u31 := forceTrue (fun h => c26 left right h4 h u29)
  have u32 := forceFalse (fun h => c747 left right h u26 u30)
  exact c737 left right u31 u32 u8

private theorem c872 : before m (12, 18) = false → before m (6, 11) = false → before m (4, 9) = false → before m (11, 17) = false → before m (15, 16) = false → before m (15, 18) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c88 left right h5 h h4)
  have u1 := forceFalse (fun h => c80 left right h5 h h0)
  have u2 := forceFalse (fun h => c230 left right h h3 h0)
  have u3 := forceFalse (fun h => c599 left right h u0 h0)
  have u4 := forceTrue (fun h => c839 left right h u1 h4)
  have u5 := forceFalse (fun h => c325 left right h u4 u0)
  have u6 := forceFalse (fun h => c482 left right h u4 u3)
  have u7 := forceFalse (fun h => c315 left right h u5 h0)
  have u8 := forceFalse (fun h => c49 left right h6 h u6)
  have u9 := forceTrue (fun h => c26 left right h7 h u7)
  have u10 := forceFalse (fun h => c681 left right h u8 u7)
  have u11 := forceTrue (fun h => c737 left right u9 h h2)
  have u12 := forceFalse (fun h => c733 left right h u10 h1)
  exact c747 left right u11 u12 u2

private theorem c873 : before m (2, 9) = true → before m (2, 12) = false → before m (2, 11) = false → before m (4, 9) = false → before m (11, 17) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c738 left right h0 h1 h)
  have u1 := forceTrue (fun h => c737 left right h0 h h3)
  have u2 := forceFalse (fun h => c178 left right u0 h h4)
  exact c746 left right u1 h2 u2

private theorem c874 : before m (2, 7) = true → before m (2, 11) = false → before m (2, 18) = false → before m (12, 18) = true → before m (11, 17) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c486 left right h h0 h2)
  have u1 := forceTrue (fun h => c746 left right h0 h1 h)
  have u2 := forceTrue (fun h => c174 left right h3 u0 h)
  exact c178 left right u2 u1 h4

private theorem c875 : before m (12, 17) = false → before m (2, 12) = false → before m (3, 12) = false → before m (12, 15) = true → before m (6, 15) = false → before m (16, 17) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c75 left right h5 h h0)
  have u1 := forceFalse (fun h => c64 left right h5 h h0)
  have u2 := forceTrue (fun h => c77 left right h5 h h0)
  have u3 := forceTrue (fun h => c213 left right h3 h h0)
  have u4 := forceTrue (fun h => c793 left right u0 h h2)
  have u5 := forceFalse (fun h => c519 left right u2 h h1)
  have u6 := forceFalse (fun h => c518 left right u2 h h2)
  have u7 := forceFalse (fun h => c405 left right h u4 u1)
  have u8 := forceTrue (fun h => c784 left right u3 u5 h)
  have u9 := forceFalse (fun h => c293 left right h u6 h4)
  exact c389 left right u8 u7 u9

private theorem c876 : before m (2, 18) = false → before m (14, 17) = false → before m (3, 12) = false → before m (11, 12) = false → before m (12, 18) = true → before m (6, 15) = false → before m (6, 11) = false → before m (4, 9) = false → before m (11, 17) = false → before m (15, 17) = false → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c58 left right h10 h h9)
  have u1 := forceTrue (fun h => c176 left right h4 h u0)
  have u2 := forceFalse (fun h => c210 left right u1 h h5)
  have u3 := forceFalse (fun h => c627 left right h h2 u2)
  have u4 := forceFalse (fun h => c10 left right h11 h h0)
  have u5 := forceFalse (fun h => c733 left right h h0 h6)
  have u6 := forceFalse (fun h => c169 left right h4 h h0)
  have u7 := forceFalse (fun h => c873 left right h u6 u5 h7 h8)
  have u8 := forceTrue (fun h => c832 left right u7 h h9)
  have u9 := forceTrue (fun h => c831 left right u7 h h1)
  have u10 := forceFalse (fun h => c336 left right u9 h u3)
  have u11 := forceTrue (fun h => c875 left right h u6 h2 u1 h5 h10)
  have u12 := forceFalse (fun h => c180 left right u11 h u4)
  have u13 := forceFalse (fun h => c178 left right u11 h h8)
  have u14 := forceTrue (fun h => c332 left right u8 h u12)
  have u15 := forceTrue (fun h => c835 left right h h6 u13)
  have u16 := forceTrue (fun h => c347 left right u14 h h3)
  exact c524 left right u16 u15 u10

private theorem c877 : before m (14, 17) = false → before m (3, 12) = false → before m (12, 18) = true → before m (6, 15) = false → before m (6, 11) = false → before m (4, 9) = false → before m (4, 18) = false → before m (11, 16) = false → before m (11, 17) = false → before m (15, 17) = false → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c58 left right h10 h h9)
  have u1 := forceTrue (fun h => c176 left right h2 h u0)
  have u2 := forceFalse (fun h => c210 left right u1 h h3)
  have u3 := forceFalse (fun h => c627 left right h h1 u2)
  have u4 := forceFalse (fun h => c151 left right h2 h h7)
  have u5 := forceFalse (fun h => c62 left right h10 h h0)
  have u6 := forceTrue (fun h => c876 left right h h0 h1 u4 h2 h3 h4 h5 h8 h9 h10 h11)
  have u7 := forceTrue (fun h => c674 left right u6 h h6)
  have u8 := forceTrue (fun h => c680 left right u6 h h6)
  have u9 := forceTrue (fun h => c712 left right u8 h u5)
  have u10 := forceTrue (fun h => c711 left right u8 h h7)
  have u11 := forceFalse (fun h => c336 left right u9 h u3)
  have u12 := forceFalse (fun h => c523 left right u10 h u11)
  have u13 := forceFalse (fun h => c524 left right u10 h u11)
  have u14 := forceTrue (fun h => c525 left right u10 h h4)
  have u15 := forceTrue (fun h => c716 left right u7 u12 h)
  have u16 := forceTrue (fun h => c835 left right u13 h4 h)
  have u17 := forceFalse (fun h => c293 left right h u13 h3)
  have u18 := forceTrue (fun h => c389 left right u15 h u17)
  have u19 := forceFalse (fun h => c178 left right h u16 h8)
  have u20 := forceTrue (fun h => c398 left right u18 u14 h)
  exact c64 left right h10 u20 u19

private theorem c878 : before m (6, 11) = false → before m (4, 18) = false → before m (15, 18) = true → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c45 left right h4 h h1)
  have u1 := forceFalse (fun h => c871 left right h h2 h3 h4 h5)
  have u2 := forceFalse (fun h => c58 left right h3 h u1)
  have u3 := forceFalse (fun h => c82 left right h2 h u2)
  have u4 := forceFalse (fun h => c88 left right h2 h u2)
  have u5 := forceFalse (fun h => c81 left right h2 h u1)
  have u6 := forceFalse (fun h => c86 left right h2 h h0)
  have u7 := forceTrue (fun h => c872 left right h h0 u0 u5 u2 h2 h4 h5)
  have u8 := forceFalse (fun h => c151 left right u7 h u3)
  have u9 := forceFalse (fun h => c164 left right u7 h u4)
  have u10 := forceTrue (fun h => c844 left right h0 u8 h)
  have u11 := forceTrue (fun h => c877 left right h u9 u7 u6 h0 u0 h1 u3 u5 u1 h3 h5)
  have u12 := forceTrue (fun h => c6 left right h5 u11 h)
  have u13 := forceTrue (fun h => c115 left right u11 h u1)
  have u14 := forceTrue (fun h => c674 left right u12 h h1)
  have u15 := forceFalse (fun h => c60 left right h3 u13 h)
  have u16 := forceTrue (fun h => c715 left right u14 h u6)
  exact c217 left right u10 u16 u15

private theorem c879 : before m (2, 16) = true → before m (4, 11) = false → before m (7, 12) = false → before m (6, 11) = true → before m (11, 16) = false → before m (16, 17) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c70 left right h5 h0 h)
  have u1 := forceTrue (fun h => c696 left right h0 h h4)
  have u2 := forceTrue (fun h => c706 left right h0 h h4)
  have u3 := forceTrue (fun h => c796 left right u1 h h1)
  have u4 := forceTrue (fun h => c720 left right u2 u1 h)
  have u5 := forceFalse (fun h => c479 left right h u3 u0)
  have u6 := forceFalse (fun h => c455 left right h u3 u0)
  have u7 := forceFalse (fun h => c61 left right h5 h u4)
  have u8 := forceFalse (fun h => c466 left right h u5 h2)
  have u9 := forceFalse (fun h => c318 left right h h3 u6)
  have u10 := forceTrue (fun h => c712 left right h0 h u7)
  have u11 := forceFalse (fun h => c343 left right h h3 u8)
  have u12 := forceFalse (fun h => c183 left right h u10 u9)
  exact c78 left right h5 u11 u12

private theorem c880 : before m (12, 18) = true → before m (6, 11) = true → before m (4, 18) = false → before m (15, 17) = false → before m (15, 18) = true → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c58 left right h5 h h3)
  have u1 := forceFalse (fun h => c85 left right h4 h u0)
  have u2 := forceFalse (fun h => c82 left right h4 h u0)
  have u3 := forceFalse (fun h => c163 left right h0 h h2)
  have u4 := forceTrue (fun h => c176 left right h0 h u0)
  have u5 := forceFalse (fun h => c157 left right h0 h u1)
  have u6 := forceFalse (fun h => c211 left right u4 h u3)
  have u7 := forceFalse (fun h => c879 left right h u6 u5 h1 u2 h5)
  have u8 := forceFalse (fun h => c680 left right h u7 h2)
  have u9 := forceFalse (fun h => c90 left right h4 h u8)
  have u10 := forceFalse (fun h => c6 left right h6 h u8)
  have u11 := forceFalse (fun h => c15 left right h6 h u8)
  have u12 := forceFalse (fun h => c158 left right h0 h u8)
  have u13 := forceFalse (fun h => c368 left right h h1 u11)
  have u14 := forceFalse (fun h => c318 left right h h1 u11)
  have u15 := forceFalse (fun h => c343 left right h h1 u12)
  have u16 := forceTrue (fun h => c76 left right h5 h u13)
  have u17 := forceTrue (fun h => c78 left right h5 u15 h)
  have u18 := forceTrue (fun h => c468 left right h1 u16 h)
  have u19 := forceFalse (fun h => c183 left right u17 h u14)
  have u20 := forceTrue (fun h => c527 left right u18 h h3)
  have u21 := forceTrue (fun h => c831 left right h u19 u10)
  exact c506 left right u20 u21 u9

private theorem c881 : before m (4, 18) = false → before m (15, 18) = true → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c871 left right h h1 h2 h3 h4)
  have u1 := forceFalse (fun h => c58 left right h2 h u0)
  have u2 := forceFalse (fun h => c88 left right h1 h u1)
  have u3 := forceTrue (fun h => c878 left right h h0 h1 h2 h3 h4)
  have u4 := forceFalse (fun h => c880 left right h u3 h0 u0 h1 h2 h4)
  have u5 := forceTrue (fun h => c54 left right h3 h u4)
  have u6 := forceFalse (fun h => c80 left right h1 h u4)
  have u7 := forceFalse (fun h => c599 left right h u2 u4)
  have u8 := forceTrue (fun h => c839 left right h u6 u1)
  have u9 := forceFalse (fun h => c325 left right h u8 u2)
  have u10 := forceFalse (fun h => c482 left right h u8 u7)
  have u11 := forceFalse (fun h => c315 left right h u9 u4)
  have u12 := forceFalse (fun h => c49 left right h3 h u10)
  have u13 := forceTrue (fun h => c24 left right h4 h u10)
  have u14 := forceFalse (fun h => c352 left right h u5 u10)
  have u15 := forceFalse (fun h => c681 left right h u12 u11)
  have u16 := forceFalse (fun h => c148 left right h u13 u12)
  have u17 := forceTrue (fun h => c25 left right h4 h u14)
  have u18 := forceFalse (fun h => c44 left right h3 h u14)
  have u19 := forceFalse (fun h => c90 left right h1 h u15)
  have u20 := forceFalse (fun h => c507 left right h u17 u19)
  have u21 := forceTrue (fun h => c840 left right h u18 u16)
  have u22 := forceFalse (fun h => c527 left right h u20 u0)
  exact c468 left right u3 u21 u22

private theorem c882 : before m (12, 18) = false → before m (4, 18) = true → before m (11, 17) = false → before m (15, 16) = false → before m (15, 18) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c88 left right h4 h h3)
  have u1 := forceTrue (fun h => c27 left right h6 h h0)
  have u2 := forceFalse (fun h => c80 left right h4 h h0)
  have u3 := forceFalse (fun h => c230 left right h h2 h0)
  have u4 := forceFalse (fun h => c599 left right h u0 h0)
  have u5 := forceTrue (fun h => c541 left right h1 u1 h)
  have u6 := forceTrue (fun h => c839 left right h u2 h3)
  have u7 := forceTrue (fun h => c682 left right u5 h u3)
  have u8 := forceFalse (fun h => c482 left right h u6 u4)
  exact c49 left right h5 u7 u8

private theorem c883 : before m (2, 16) = true → before m (6, 11) = true → before m (3, 12) = false → before m (7, 12) = false → before m (11, 16) = false → before m (3, 16) = false → before m (16, 17) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c70 left right h6 h0 h)
  have u1 := forceTrue (fun h => c695 left right h0 h h5)
  have u2 := forceTrue (fun h => c703 left right h0 h h5)
  have u3 := forceTrue (fun h => c696 left right h0 h h4)
  have u4 := forceTrue (fun h => c706 left right h0 h h4)
  have u5 := forceTrue (fun h => c726 left right u2 u1 h)
  have u6 := forceTrue (fun h => c720 left right u4 u3 h)
  have u7 := forceTrue (fun h => c791 left right u5 h h2)
  have u8 := forceFalse (fun h => c61 left right h6 h u6)
  have u9 := forceFalse (fun h => c479 left right h u7 u0)
  have u10 := forceFalse (fun h => c455 left right h u7 u0)
  have u11 := forceTrue (fun h => c712 left right h0 h u8)
  have u12 := forceFalse (fun h => c466 left right h u9 h3)
  have u13 := forceFalse (fun h => c318 left right h h1 u10)
  have u14 := forceFalse (fun h => c183 left right h u11 u13)
  have u15 := forceFalse (fun h => c343 left right h h1 u12)
  exact c78 left right h6 u15 u14

private theorem c884 : before m (2, 11) = true → before m (2, 17) = false → before m (7, 12) = false → before m (4, 7) = true → before m (4, 15) = true → before m (16, 17) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c568 left right h4 h0 h)
  have u1 := forceFalse (fun h => c555 left right h h0 h1)
  have u2 := forceFalse (fun h => c192 left right h u0 h1)
  have u3 := forceFalse (fun h => c69 left right h5 h u1)
  have u4 := forceTrue (fun h => c77 left right h5 h u2)
  have u5 := forceFalse (fun h => c535 left right h h3 u3)
  exact c521 left right u4 u5 h2

private theorem c885 : before m (6, 11) = true → before m (7, 12) = false → before m (12, 18) = true → before m (4, 7) = true → before m (4, 11) = true → before m (4, 15) = true → before m (11, 16) = false → before m (3, 16) = false → before m (3, 17) = false → before m (15, 17) = false → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c164 left right h2 h h7)
  have u1 := forceFalse (fun h => c883 left right h h0 u0 h1 h6 h7 h10)
  have u2 := forceFalse (fun h => c693 left right h u1 h8)
  have u3 := forceFalse (fun h => c884 left right h u2 h1 h3 h5 h10)
  have u4 := forceFalse (fun h => c576 left right h4 h u3)
  have u5 := forceFalse (fun h => c471 left right h0 h u3)
  have u6 := forceTrue (fun h => c24 left right h11 u4 h)
  have u7 := forceFalse (fun h => c15 left right h11 h u5)
  have u8 := forceFalse (fun h => c158 left right h2 h u5)
  have u9 := forceFalse (fun h => c484 left right u6 h u5)
  have u10 := forceFalse (fun h => c318 left right h h0 u7)
  have u11 := forceFalse (fun h => c343 left right h h0 u8)
  have u12 := forceTrue (fun h => c832 left right u9 h h9)
  have u13 := forceTrue (fun h => c78 left right h10 u11 h)
  exact c182 left right u13 u12 u10

private theorem c886 : before m (2, 5) = false → before m (6, 15) = false → before m (6, 11) = false → before m (3, 12) = false → before m (12, 15) = true → before m (11, 17) = false → before m (3, 17) = false → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceTrue (fun h => c24 left right h8 h0 h)
  have u1 := forceFalse (fun h => c727 left right h h0 h3)
  have u2 := forceTrue (fun h => c875 left right h u1 h3 h4 h1 h7)
  have u3 := forceFalse (fun h => c178 left right u2 h h5)
  have u4 := forceTrue (fun h => c835 left right h h2 u3)
  have u5 := forceFalse (fun h => c454 left right h h2 u3)
  have u6 := forceFalse (fun h => c497 left right h u4 h6)
  exact c491 left right u0 u6 u5

private theorem c887 : before m (15, 18) = true → before m (16, 17) = true → before m (17, 18) = true → before m (16, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c871 left right h h0 h1 h3 h2)
  have u1 := forceFalse (fun h => c58 left right h1 h u0)
  have u2 := forceFalse (fun h => c87 left right h0 h u0)
  have u3 := forceFalse (fun h => c81 left right h0 h u0)
  have u4 := forceFalse (fun h => c88 left right h0 h u1)
  have u5 := forceFalse (fun h => c82 left right h0 h u1)
  have u6 := forceFalse (fun h => c85 left right h0 h u1)
  have u7 := forceTrue (fun h => c881 left right h h0 h1 h3 h2)
  have u8 := forceTrue (fun h => c553 left right u7 h u1)
  have u9 := forceTrue (fun h => c550 left right u7 h u5)
  have u10 := forceTrue (fun h => c546 left right u7 h u6)
  have u11 := forceTrue (fun h => c882 left right h u7 u3 u1 h0 h3 h2)
  have u12 := forceTrue (fun h => c176 left right u11 h u1)
  have u13 := forceFalse (fun h => c151 left right u11 h u5)
  have u14 := forceFalse (fun h => c157 left right u11 h u6)
  have u15 := forceFalse (fun h => c164 left right u11 h u4)
  have u16 := forceFalse (fun h => c885 left right h u14 u11 u10 u9 u8 u5 u4 u2 u0 h1 h2)
  have u17 := forceTrue (fun h => c844 left right u16 u13 h)
  have u18 := forceFalse (fun h => c86 left right h0 h u16)
  have u19 := forceTrue (fun h => c581 left right u9 h u16)
  have u20 := forceFalse (fun h => c210 left right u12 h u18)
  have u21 := forceFalse (fun h => c627 left right h u15 u20)
  have u22 := forceTrue (fun h => c886 left right h u18 u16 u15 u12 u3 u2 h1 h2)
  have u23 := forceTrue (fun h => c576 left right u9 u22 h)
  have u24 := forceTrue (fun h => c568 left right u8 u23 h)
  have u25 := forceTrue (fun h => c884 left right u23 h u14 u10 u8 h1)
  have u26 := forceTrue (fun h => c715 left right u24 h u18)
  have u27 := forceTrue (fun h => c693 left right u25 h u2)
  have u28 := forceTrue (fun h => c217 left right u17 u26 h)
  have u29 := forceTrue (fun h => c695 left right u27 h u4)
  have u30 := forceTrue (fun h => c512 left right u28 u22 h)
  have u31 := forceFalse (fun h => c511 left right u28 h u21)
  have u32 := forceTrue (fun h => c726 left right u26 u29 h)
  have u33 := forceTrue (fun h => c208 left right u12 u30 h)
  have u34 := forceFalse (fun h => c293 left right h u31 u18)
  have u35 := forceTrue (fun h => c790 left right u32 h u15)
  have u36 := forceTrue (fun h => c332 left right u33 h u34)
  exact c344 left right u36 u19 u35

private theorem c888 : before m (2, 11) = true → before m (6, 11) = false → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c887 left right h h2 h4 h3)
  have u1 := forceFalse (fun h => c5 left right h4 h u0)
  have u2 := forceTrue (fun h => c733 left right h0 h h1)
  have u3 := forceFalse (fun h => c8 left right h4 h h0)
  have u4 := forceFalse (fun h => c41 left right h3 h h0)
  have u5 := forceTrue (fun h => c684 left right u2 h u0)
  have u6 := forceFalse (fun h => c231 left right h u3 u0)
  have u7 := forceTrue (fun h => c71 left right h2 u5 h)
  have u8 := forceTrue (fun h => c49 left right h3 u5 h)
  have u9 := forceTrue (fun h => c50 left right h3 u5 h)
  have u10 := forceTrue (fun h => c711 left right u5 h u4)
  have u11 := forceTrue (fun h => c836 left right h h1 u6)
  have u12 := forceTrue (fun h => c490 left right u8 h u0)
  have u13 := forceTrue (fun h => c492 left right u8 h u0)
  have u14 := forceTrue (fun h => c137 left right u9 h u0)
  have u15 := forceTrue (fun h => c138 left right u9 h u0)
  have u16 := forceTrue (fun h => c525 left right u10 h h1)
  have u17 := forceTrue (fun h => c497 left right u13 u11 h)
  have u18 := forceFalse (fun h => c141 left right u14 h u4)
  have u19 := forceFalse (fun h => c144 left right u14 h u16)
  have u20 := forceTrue (fun h => c619 left right u17 h u1)
  have u21 := forceFalse (fun h => c390 left right h u19 u18)
  have u22 := forceTrue (fun h => c140 left right u15 u20 h)
  have u23 := forceTrue (fun h => c509 left right u12 h u21)
  exact c276 left right u22 u23 u7

private theorem c889 : before m (3, 17) = true → before m (12, 18) = true → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c887 left right h h2 h4 h3)
  have u1 := forceFalse (fun h => c5 left right h4 h u0)
  have u2 := forceTrue (fun h => c20 left right h4 h0 h)
  have u3 := forceTrue (fun h => c608 left right h0 h u1)
  have u4 := forceTrue (fun h => c619 left right h0 h u1)
  have u5 := forceTrue (fun h => c167 left right h1 u3 h)
  have u6 := forceTrue (fun h => c684 left right u5 h u0)
  have u7 := forceTrue (fun h => c71 left right h2 u6 h)
  have u8 := forceTrue (fun h => c72 left right h2 u6 h)
  have u9 := forceTrue (fun h => c49 left right h3 u6 h)
  have u10 := forceTrue (fun h => c50 left right h3 u6 h)
  have u11 := forceTrue (fun h => c650 left right u2 u8 h)
  have u12 := forceTrue (fun h => c492 left right u9 h u0)
  have u13 := forceTrue (fun h => c138 left right u10 h u0)
  have u14 := forceTrue (fun h => c140 left right u13 u4 h)
  have u15 := forceFalse (fun h => c276 left right u14 h u7)
  have u16 := forceTrue (fun h => c499 left right u12 u15 h)
  have u17 := forceTrue (fun h => c735 left right u11 h u15)
  exact c13 left right h4 u16 u17

private theorem c890 : before m (6, 11) = false → before m (12, 18) = true → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c889 left right h h1 h2 h3 h4)
  have u1 := forceFalse (fun h => c48 left right h3 h u0)
  have u2 := forceFalse (fun h => c887 left right h h2 h4 h3)
  have u3 := forceFalse (fun h => c5 left right h4 h u2)
  have u4 := forceFalse (fun h => c888 left right h h0 h2 h3 h4)
  have u5 := forceFalse (fun h => c701 left right h u4 u1)
  have u6 := forceFalse (fun h => c684 left right h u5 u2)
  have u7 := forceFalse (fun h => c167 left right h1 h u6)
  have u8 := forceFalse (fun h => c168 left right h1 h u6)
  have u9 := forceFalse (fun h => c236 left right h u7 u3)
  have u10 := forceTrue (fun h => c28 left right h4 u8 h)
  have u11 := forceFalse (fun h => c231 left right h u9 u2)
  have u12 := forceTrue (fun h => c137 left right u10 h u2)
  have u13 := forceTrue (fun h => c836 left right h h0 u11)
  have u14 := forceFalse (fun h => c147 left right u12 h u5)
  have u15 := forceFalse (fun h => c497 left right h u13 u0)
  have u16 := forceTrue (fun h => c26 left right h4 u14 h)
  have u17 := forceFalse (fun h => c66 left right h2 h u15)
  exact c316 left right u16 u17 u2

private theorem c891 : before m (2, 18) = false → before m (6, 15) = true → before m (6, 11) = true → before m (12, 18) = true → before m (16, 17) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c10 left right h5 h h0)
  have u1 := forceFalse (fun h => c158 left right h3 h h0)
  have u2 := forceFalse (fun h => c343 left right h h2 u1)
  have u3 := forceTrue (fun h => c460 left right h1 u1 h)
  have u4 := forceTrue (fun h => c78 left right h4 u2 h)
  exact c180 left right u4 u3 u0

private theorem c892 : before m (2, 16) = true → before m (3, 12) = false → before m (16, 17) = true → before m (6, 11) = true → before m (11, 16) = false → before m (3, 16) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c883 left right h0 h3 h1 h h4 h5 h2)
  have u1 := forceTrue (fun h => c698 left right h0 h h5)
  exact c443 left right u0 u1 h1

private theorem c893 : before m (12, 18) = true → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c887 left right h h1 h3 h2)
  have u1 := forceFalse (fun h => c889 left right h h0 h1 h2 h3)
  have u2 := forceFalse (fun h => c48 left right h2 h u1)
  have u3 := forceFalse (fun h => c164 left right h0 h u2)
  have u4 := forceTrue (fun h => c890 left right h h0 h1 h2 h3)
  have u5 := forceTrue (fun h => c473 left right u4 h u0)
  have u6 := forceFalse (fun h => c40 left right h2 h u4)
  have u7 := forceTrue (fun h => c891 left right h u5 u4 h0 h1 h3)
  have u8 := forceTrue (fun h => c684 left right u7 h u0)
  exact c892 left right u8 u3 h1 u4 u6 u2

private theorem c894 : before m (2, 16) = true → before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c893 left right h h1 h2 h3)
  have u1 := forceFalse (fun h => c887 left right h h1 h3 h2)
  have u2 := forceFalse (fun h => c39 left right h2 h u1)
  have u3 := forceFalse (fun h => c5 left right h3 h u1)
  have u4 := forceTrue (fun h => c71 left right h1 h0 h)
  have u5 := forceTrue (fun h => c72 left right h1 h0 h)
  have u6 := forceTrue (fun h => c49 left right h2 h0 h)
  have u7 := forceTrue (fun h => c50 left right h2 h0 h)
  have u8 := forceTrue (fun h => c138 left right u7 h u1)
  have u9 := forceFalse (fun h => c126 left right u7 h u0)
  have u10 := forceTrue (fun h => c839 left right h u9 u2)
  have u11 := forceTrue (fun h => c847 left right h u9 u2)
  have u12 := forceTrue (fun h => c482 left right u6 u10 h)
  have u13 := forceTrue (fun h => c599 left right u12 h u0)
  have u14 := forceTrue (fun h => c48 left right h2 u13 h)
  have u15 := forceFalse (fun h => c18 left right h3 u14 h)
  have u16 := forceTrue (fun h => c20 left right h3 u14 h)
  have u17 := forceTrue (fun h => c619 left right u14 h u3)
  have u18 := forceTrue (fun h => c650 left right u16 u5 h)
  have u19 := forceTrue (fun h => c294 left right u17 h u9)
  have u20 := forceTrue (fun h => c140 left right u8 u17 h)
  have u21 := forceTrue (fun h => c296 left right u19 u11 h)
  have u22 := forceFalse (fun h => c276 left right u20 h u4)
  have u23 := forceFalse (fun h => c433 left right u21 h u15)
  exact c735 left right u18 u23 u22

private theorem c895 : before m (16, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c887 left right h h0 h2 h1)
  have u1 := forceFalse (fun h => c893 left right h h0 h1 h2)
  have u2 := forceTrue (fun h => c27 left right h2 h u1)
  have u3 := forceTrue (fun h => c54 left right h1 h u1)
  have u4 := forceFalse (fun h => c894 left right h h0 h1 h2)
  have u5 := forceFalse (fun h => c684 left right h u4 u0)
  have u6 := forceFalse (fun h => c309 left right h u2 u5)
  have u7 := forceFalse (fun h => c357 left right h u2 u5)
  have u8 := forceTrue (fun h => c26 left right h2 h u6)
  have u9 := forceFalse (fun h => c44 left right h1 h u7)
  have u10 := forceFalse (fun h => c147 left right h u8 u4)
  have u11 := forceFalse (fun h => c484 left right h u8 u5)
  have u12 := forceFalse (fun h => c137 left right h u10 u0)
  have u13 := forceFalse (fun h => c16 left right h2 h u11)
  have u14 := forceTrue (fun h => c31 left right h2 h u12)
  have u15 := forceFalse (fun h => c515 left right h u13 u9)
  exact c462 left right u14 u3 u15

private theorem c896 : before m (15, 18) = false → before m (2, 16) = false → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c895 left right h h2 h3)
  have u1 := forceTrue (fun h => c57 left right h2 h u0)
  have u2 := forceTrue (fun h => c56 left right h2 h u0)
  have u3 := forceFalse (fun h => c5 left right h3 h h0)
  have u4 := forceTrue (fun h => c317 left right u2 h h0)
  have u5 := forceTrue (fun h => c138 left right u1 h h0)
  have u6 := forceFalse (fun h => c684 left right h h1 h0)
  have u7 := forceFalse (fun h => c10 left right h3 h u6)
  have u8 := forceFalse (fun h => c308 left right u2 h u6)
  have u9 := forceFalse (fun h => c140 left right u5 h u7)
  have u10 := forceFalse (fun h => c608 left right h u8 u3)
  have u11 := forceTrue (fun h => c838 left right h u9 h0)
  exact c320 left right u4 u11 u10

private theorem c897 : before m (2, 18) = false → before m (15, 18) = true → before m (16, 17) = false → before m (16, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c56 left right h3 h h2)
  have u1 := forceTrue (fun h => c55 left right h3 h h2)
  have u2 := forceTrue (fun h => c53 left right h3 h h2)
  have u3 := forceFalse (fun h => c309 left right u0 h h0)
  have u4 := forceTrue (fun h => c753 left right u2 h h0)
  have u5 := forceTrue (fun h => c758 left right u2 h h0)
  have u6 := forceTrue (fun h => c761 left right u2 h h0)
  have u7 := forceFalse (fun h => c485 left right u1 h h0)
  have u8 := forceFalse (fun h => c46 left right h3 h u4)
  have u9 := forceFalse (fun h => c38 left right h3 h u5)
  have u10 := forceTrue (fun h => c781 left right u6 h h2)
  have u11 := forceTrue (fun h => c784 left right u5 u7 h)
  have u12 := forceFalse (fun h => c618 left right h u8 h2)
  have u13 := forceFalse (fun h => c82 left right h1 h u9)
  have u14 := forceTrue (fun h => c768 left right u6 h u12)
  have u15 := forceFalse (fun h => c141 left right u10 h u13)
  have u16 := forceTrue (fun h => c792 left right u14 h u3)
  have u17 := forceTrue (fun h => c390 left right u11 h u15)
  exact c145 left right u10 u17 u16

private theorem c898 : before m (8, 13) = true → before m (13, 16) = true → before m (2, 13) = false → before m (3, 13) = false → before m (3, 16) = false → before m (4, 18) = true → before m (2, 18) = true → before m (1, 2) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c399 left right h0 h h3)
  have u1 := forceFalse (fun h => c402 left right h0 h h2)
  have u2 := forceFalse (fun h => c145 left right h1 h0 h)
  have u3 := forceFalse (fun h => c471 left right h h6 u1)
  have u4 := forceTrue (fun h => c670 left right h6 u1 h)
  have u5 := forceFalse (fun h => c797 left right h u2 u0)
  have u6 := forceTrue (fun h => c142 left right h1 u4 h)
  have u7 := forceTrue (fun h => c255 left right u4 h0 h)
  have u8 := forceFalse (fun h => c782 left right h u5 h4)
  have u9 := forceFalse (fun h => c246 left right u6 h u8)
  have u10 := forceFalse (fun h => c338 left right h h7 u9)
  have u11 := forceTrue (fun h => c393 left right u7 h u10)
  have u12 := forceTrue (fun h => c413 left right u11 h5 h)
  have u13 := forceFalse (fun h => c411 left right u11 h u3)
  have u14 := forceFalse (fun h => c578 left right u12 h u5)
  exact c814 left right h7 u14 u13

private theorem c899 : before m (12, 17) = false → before m (2, 10) = false → before m (9, 12) = false → before m (9, 14) = false → before m (10, 15) = false → before m (2, 18) = true → before m (2, 5) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c503 left right h h2 h0)
  have u1 := forceFalse (fun h => c281 left right h h4 h0)
  have u2 := forceFalse (fun h => c514 left right h u0 h3)
  have u3 := forceTrue (fun h => c828 left right h6 h u1)
  have u4 := forceFalse (fun h => c432 left right h u3 u2)
  have u5 := forceFalse (fun h => c530 left right u3 h h1)
  exact c666 left right h5 u5 u4

private theorem c900 : before m (11, 16) = true → before m (8, 13) = false → before m (13, 16) = true → before m (6, 18) = true → before m (3, 12) = false → before m (3, 16) = false → before m (15, 18) = true → before m (1, 2) = true → before m (2, 5) = false → before m (16, 17) = false → before m (16, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have u0 := forceFalse (fun h => c377 left right h h1 h9)
  have u1 := forceTrue (fun h => c897 left right h h6 h9 h10)
  have u2 := forceFalse (fun h => c727 left right h h8 h4)
  have u3 := forceTrue (fun h => c672 left right u1 u2 h)
  have u4 := forceFalse (fun h => c354 left right u3 h h5)
  have u5 := forceFalse (fun h => c741 left right h h8 u4)
  have u6 := forceFalse (fun h => c40 left right h10 h0 h)
  have u7 := forceFalse (fun h => c42 left right h10 h0 h)
  have u8 := forceTrue (fun h => c82 left right h6 h0 h)
  have u9 := forceFalse (fun h => c244 left right h0 h h5)
  have u10 := forceTrue (fun h => c454 left right h3 u6 h)
  have u11 := forceFalse (fun h => c794 left right h u7 h4)
  have u12 := forceFalse (fun h => c35 left right h10 u8 h)
  have u13 := forceFalse (fun h => c101 left right u8 h h5)
  have u14 := forceFalse (fun h => c788 left right h u11 u9)
  have u15 := forceTrue (fun h => c150 left right h2 u12 h)
  have u16 := forceFalse (fun h => c338 left right h h7 u14)
  have u17 := forceFalse (fun h => c122 left right u15 h h5)
  have u18 := forceFalse (fun h => c254 left right u10 h u16)
  have u19 := forceFalse (fun h => c734 left right h h8 u17)
  have u20 := forceTrue (fun h => c899 left right h u19 u18 u16 u13 u1 h8)
  have u21 := forceTrue (fun h => c202 left right u20 h h9)
  have u22 := forceTrue (fun h => c201 left right u20 h u0)
  have u23 := forceTrue (fun h => c220 left right u21 h h1)
  have u24 := forceTrue (fun h => c803 left right u22 h u5)
  have u25 := forceFalse (fun h => c537 left right u23 h u5)
  exact c806 left right u24 u14 u25

private theorem c901 : before m (13, 16) = true → before m (3, 17) = false → before m (2, 16) = false → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c895 left right h h3 h4)
  have u1 := forceFalse (fun h => c750 left right h h2 u0)
  have u2 := forceFalse (fun h => c48 left right h3 h h1)
  have u3 := forceTrue (fun h => c896 left right h h2 h3 h4)
  have u4 := forceTrue (fun h => c897 left right h u3 u0 h3)
  have u5 := forceTrue (fun h => c683 left right u4 h2 h)
  have u6 := forceFalse (fun h => c164 left right u5 h u2)
  have u7 := forceFalse (fun h => c727 left right h u1 u6)
  have u8 := forceTrue (fun h => c672 left right u4 u7 h)
  have u9 := forceFalse (fun h => c354 left right u8 h u2)
  have u10 := forceFalse (fun h => c741 left right h u1 u9)
  have u11 := forceTrue (fun h => c671 left right u4 u7 h)
  have u12 := forceTrue (fun h => c600 left right u11 h1 h)
  have u13 := forceTrue (fun h => c57 left right h3 h u0)
  have u14 := forceFalse (fun h => c131 left right u13 h h1)
  have u15 := forceFalse (fun h => c723 left right h u1 u14)
  have u16 := forceTrue (fun h => c680 left right u4 h2 h)
  have u17 := forceTrue (fun h => c682 left right u4 h2 h)
  have u18 := forceTrue (fun h => c817 left right h h2 u0)
  have u19 := forceFalse (fun h => c147 left right h0 h h2)
  have u20 := forceFalse (fun h => c898 left right h h0 u15 u14 u2 u16 u4 u18)
  have u21 := forceFalse (fun h => c900 left right h u20 h0 u12 u6 u2 u3 u18 u1 u0 h3)
  have u22 := forceFalse (fun h => c142 left right h0 h u21)
  have u23 := forceTrue (fun h => c362 left right u8 h u21)
  have u24 := forceTrue (fun h => c670 left right u4 h u22)
  have u25 := forceFalse (fun h => c394 left right h u20 u22)
  have u26 := forceFalse (fun h => c298 left right h u23 u20)
  have u27 := forceTrue (fun h => c229 left right u17 u24 h)
  have u28 := forceFalse (fun h => c334 left right h u23 u25)
  have u29 := forceTrue (fun h => c827 left right u1 h u26)
  have u30 := forceFalse (fun h => c13 left right h4 h u27)
  have u31 := forceFalse (fun h => c537 left right h u27 u10)
  have u32 := forceTrue (fun h => c831 left right u19 u28 h)
  have u33 := forceFalse (fun h => c107 left right u32 h u30)
  exact c533 left right u29 u31 u33

private theorem c902 : before m (1, 14) = false → before m (13, 16) = false → before m (1, 3) = true → before m (3, 16) = false → before m (2, 16) = false → before m (16, 17) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c781 left right h h1 h5)
  have u1 := forceFalse (fun h => c750 left right h h4 h5)
  have u2 := forceTrue (fun h => c825 left right h0 h h5)
  have u3 := forceTrue (fun h => c125 left right u2 h4 h)
  have u4 := forceFalse (fun h => c122 left right u2 h h3)
  have u5 := forceFalse (fun h => c110 left right u3 h u0)
  have u6 := forceFalse (fun h => c734 left right h u1 u4)
  have u7 := forceFalse (fun h => c292 left right h h2 u5)
  have u8 := forceFalse (fun h => c288 left right h u7 h1)
  have u9 := forceTrue (fun h => c821 left right h u8 h5)
  have u10 := forceTrue (fun h => c801 left right u9 u0 h)
  have u11 := forceTrue (fun h => c799 left right u9 h u4)
  have u12 := forceFalse (fun h => c530 left right u10 h u6)
  exact c806 left right u11 h0 u12

private theorem c903 : before m (2, 7) = false → before m (1, 11) = true → before m (11, 13) = false → before m (4, 11) = true → before m (11, 12) = false → before m (13, 16) = false → before m (11, 18) = true → before m (2, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceTrue (fun h => c665 left right h7 h0 h)
  have u1 := forceFalse (fun h => c229 left right h6 h h0)
  have u2 := forceFalse (fun h => c471 left right h h7 u1)
  have u3 := forceTrue (fun h => c670 left right h7 u1 h)
  have u4 := forceTrue (fun h => c795 left right h1 h u1)
  have u5 := forceTrue (fun h => c581 left right h3 h u2)
  have u6 := forceFalse (fun h => c256 left right u3 h h4)
  have u7 := forceTrue (fun h => c587 left right u5 u4 h)
  have u8 := forceFalse (fun h => c409 left right h u0 u6)
  have u9 := forceTrue (fun h => c418 left right u7 h h5)
  exact c408 left right u9 u8 h2

private theorem c904 : before m (3, 17) = false → before m (2, 16) = false → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c895 left right h h2 h3)
  have u1 := forceTrue (fun h => c896 left right h h1 h2 h3)
  have u2 := forceTrue (fun h => c897 left right h u1 u0 h2)
  have u3 := forceTrue (fun h => c680 left right u2 h1 h)
  have u4 := forceTrue (fun h => c682 left right u2 h1 h)
  have u5 := forceTrue (fun h => c683 left right u2 h1 h)
  have u6 := forceFalse (fun h => c750 left right h h1 u0)
  have u7 := forceTrue (fun h => c57 left right h2 h u0)
  have u8 := forceTrue (fun h => c53 left right h2 h u0)
  have u9 := forceFalse (fun h => c48 left right h2 h h0)
  have u10 := forceFalse (fun h => c131 left right u7 h h0)
  have u11 := forceTrue (fun h => c754 left right u8 h h0)
  have u12 := forceFalse (fun h => c164 left right u5 h u9)
  have u13 := forceFalse (fun h => c723 left right h u6 u10)
  have u14 := forceFalse (fun h => c727 left right h u6 u12)
  have u15 := forceTrue (fun h => c672 left right u2 u14 h)
  have u16 := forceFalse (fun h => c354 left right u15 h u9)
  have u17 := forceFalse (fun h => c741 left right h u6 u16)
  have u18 := forceFalse (fun h => c901 left right h h0 h1 h2 h3)
  have u19 := forceFalse (fun h => c781 left right h u18 u0)
  have u20 := forceTrue (fun h => c902 left right h u18 u11 u9 h1 u0)
  have u21 := forceFalse (fun h => c233 left right h u20 u19)
  have u22 := forceFalse (fun h => c198 left right h u20 u19)
  have u23 := forceFalse (fun h => c269 left right h u14 u21)
  have u24 := forceTrue (fun h => c551 left right u3 h u21)
  have u25 := forceFalse (fun h => c247 left right h u23 u22)
  have u26 := forceFalse (fun h => c262 left right h u25 u0)
  have u27 := forceTrue (fun h => c823 left right h u25 u0)
  have u28 := forceTrue (fun h => c903 left right h u27 u26 u24 u23 u18 u4 u2)
  have u29 := forceTrue (fun h => c575 left right u24 u28 h)
  have u30 := forceFalse (fun h => c537 left right h u28 u17)
  have u31 := forceFalse (fun h => c402 left right h u29 u13)
  exact c840 left right u30 u31 u18

private theorem c905 : before m (13, 16) = false → before m (10, 15) = false → before m (3, 17) = true → before m (16, 17) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c781 left right h h0 h3)
  have u1 := forceFalse (fun h => c288 left right h h1 h0)
  have u2 := forceFalse (fun h => c605 left right h2 h u0)
  exact c821 left right u2 u1 h3

private theorem c906 : before m (2, 16) = false → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c895 left right h h1 h2)
  have u1 := forceTrue (fun h => c817 left right h h0 u0)
  have u2 := forceTrue (fun h => c896 left right h h0 h1 h2)
  have u3 := forceTrue (fun h => c897 left right h u2 u0 h1)
  have u4 := forceTrue (fun h => c682 left right u3 h0 h)
  have u5 := forceTrue (fun h => c904 left right h h0 h1 h2)
  have u6 := forceFalse (fun h => c18 left right h2 u5 h)
  have u7 := forceTrue (fun h => c20 left right h2 u5 h)
  have u8 := forceTrue (fun h => c21 left right h2 u5 h)
  have u9 := forceTrue (fun h => c618 left right u5 h u0)
  have u10 := forceFalse (fun h => c89 left right u2 h u6)
  have u11 := forceFalse (fun h => c228 left right u4 h u6)
  have u12 := forceFalse (fun h => c84 left right u2 h u7)
  have u13 := forceTrue (fun h => c225 left right u4 u8 h)
  have u14 := forceTrue (fun h => c88 left right u2 u9 h)
  have u15 := forceTrue (fun h => c675 left right u3 u10 h)
  have u16 := forceFalse (fun h => c471 left right h u3 u11)
  have u17 := forceFalse (fun h => c35 left right h1 u14 h)
  have u18 := forceTrue (fun h => c419 left right u15 u5 h)
  have u19 := forceTrue (fun h => c14 left right h2 u18 h)
  have u20 := forceTrue (fun h => c905 left right h u12 u5 u0)
  have u21 := forceTrue (fun h => c150 left right u20 u17 h)
  have u22 := forceFalse (fun h => c120 left right u21 h h0)
  have u23 := forceFalse (fun h => c124 left right u21 h h0)
  have u24 := forceFalse (fun h => c254 left right u13 h u22)
  have u25 := forceTrue (fun h => c436 left right u19 h u22)
  have u26 := forceFalse (fun h => c626 left right u8 h u23)
  have u27 := forceFalse (fun h => c467 left right h u16 u24)
  have u28 := forceFalse (fun h => c439 left right u25 h u27)
  exact c814 left right u1 u26 u28

private theorem c907 : before m (9, 14) = false → before m (3, 12) = true → before m (1, 14) = false → before m (7, 17) = true → before m (11, 14) = true → before m (2, 11) = false → before m (6, 11) = false → before m (11, 18) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have u0 := forceTrue (fun h => c906 left right h h8 h9)
  have u1 := forceFalse (fun h => c895 left right h h8 h9)
  have u2 := forceFalse (fun h => c254 left right h4 h h0)
  have u3 := forceFalse (fun h => c253 left right h4 h h0)
  have u4 := forceFalse (fun h => c849 left right h h2 h0 h9)
  have u5 := forceFalse (fun h => c729 left right h h5 u2)
  have u6 := forceFalse (fun h => c467 left right h h6 u2)
  have u7 := forceFalse (fun h => c427 left right h3 h u4)
  have u8 := forceTrue (fun h => c705 left right u0 u5 h)
  have u9 := forceTrue (fun h => c644 left right h1 h u6)
  have u10 := forceTrue (fun h => c202 left right u8 h u1)
  have u11 := forceFalse (fun h => c222 left right h7 h u9)
  have u12 := forceTrue (fun h => c219 left right u10 u7 h)
  exact c406 left right u12 u11 u3

private theorem c908 : before m (7, 12) = true → before m (1, 14) = false → before m (14, 17) = true → before m (7, 17) = true → before m (2, 11) = false → before m (6, 11) = false → before m (11, 18) = true → before m (10, 15) = false → before m (15, 17) = true → before m (3, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceTrue (fun h => c21 left right h11 h9 h)
  have u1 := forceFalse (fun h => c626 left right u0 h h1)
  have u2 := forceTrue (fun h => c225 left right h6 u0 h)
  have u3 := forceTrue (fun h => c20 left right h11 h9 h)
  have u4 := forceFalse (fun h => c895 left right h h10 h11)
  have u5 := forceTrue (fun h => c442 left right h0 u3 h)
  have u6 := forceTrue (fun h => c907 left right h u5 h1 h3 u2 h4 h5 h6 h10 h11)
  have u7 := forceFalse (fun h => c105 left right h2 u6 h)
  have u8 := forceTrue (fun h => c106 left right h2 u6 h)
  have u9 := forceFalse (fun h => c104 left right h2 u6 h)
  have u10 := forceFalse (fun h => c764 left right h u1 u9)
  have u11 := forceFalse (fun h => c605 left right h9 h u10)
  have u12 := forceTrue (fun h => c821 left right u11 h u4)
  have u13 := forceTrue (fun h => c95 left right h8 u12 h)
  have u14 := forceTrue (fun h => c281 left right u13 h7 h)
  have u15 := forceFalse (fun h => c188 left right u14 h u4)
  have u16 := forceFalse (fun h => c194 left right u14 h u7)
  have u17 := forceFalse (fun h => c440 left right h0 h u15)
  have u18 := forceFalse (fun h => c636 left right u5 h u16)
  exact c351 left right u8 u18 u17

private theorem c909 : before m (7, 12) = false → before m (14, 17) = true → before m (7, 14) = true → before m (8, 18) = true → before m (7, 18) = true → before m (3, 9) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c436 left right h2 h0 h)
  have u1 := forceFalse (fun h => c420 left right h4 h h0)
  have u2 := forceFalse (fun h => c104 left right h1 u0 h)
  have u3 := forceFalse (fun h => c353 left right h3 h u1)
  exact c656 left right h5 u3 u2

private theorem c910 : before m (15, 18) = true → before m (13, 16) = true → before m (3, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c895 left right h h3 h4)
  have u1 := forceTrue (fun h => c618 left right h2 h u0)
  have u2 := forceTrue (fun h => c47 left right h3 u1 h)
  have u3 := forceTrue (fun h => c20 left right h4 h2 h)
  have u4 := forceFalse (fun h => c18 left right h4 h2 h)
  have u5 := forceTrue (fun h => c55 left right h3 h u0)
  have u6 := forceTrue (fun h => c906 left right h h3 h4)
  have u7 := forceTrue (fun h => c483 left right u5 u6 h)
  have u8 := forceTrue (fun h => c87 left right h0 h2 h)
  have u9 := forceFalse (fun h => c89 left right h0 h u4)
  have u10 := forceFalse (fun h => c84 left right h0 h u3)
  have u11 := forceTrue (fun h => c88 left right h0 u1 h)
  have u12 := forceTrue (fun h => c708 left right u6 u9 h)
  have u13 := forceTrue (fun h => c677 left right u7 u9 h)
  have u14 := forceTrue (fun h => c675 left right u7 u9 h)
  have u15 := forceTrue (fun h => c676 left right u7 u9 h)
  have u16 := forceFalse (fun h => c35 left right h3 u11 h)
  have u17 := forceFalse (fun h => c38 left right h3 u11 h)
  have u18 := forceFalse (fun h => c40 left right h3 u12 h)
  have u19 := forceFalse (fun h => c41 left right h3 u12 h)
  have u20 := forceTrue (fun h => c419 left right u14 h2 h)
  have u21 := forceTrue (fun h => c150 left right h1 u16 h)
  have u22 := forceTrue (fun h => c14 left right h4 u20 h)
  have u23 := forceTrue (fun h => c92 left right u8 u21 h)
  have u24 := forceTrue (fun h => c113 left right u23 u19 h)
  have u25 := forceTrue (fun h => c909 left right h u23 u22 u15 u14 u2)
  have u26 := forceTrue (fun h => c442 left right u25 u3 h)
  have u27 := forceTrue (fun h => c908 left right u25 h u23 u20 u19 u18 u13 u10 u8 h2 h3 h4)
  have u28 := forceTrue (fun h => c233 left right u24 u27 h)
  have u29 := forceTrue (fun h => c776 left right u28 u17 h)
  have u30 := forceFalse (fun h => c185 left right u29 h u0)
  have u31 := forceFalse (fun h => c199 left right u29 h u0)
  have u32 := forceFalse (fun h => c467 left right h u18 u30)
  have u33 := forceFalse (fun h => c638 left right u26 h u31)
  have u34 := forceFalse (fun h => c439 left right u25 h u32)
  exact c764 left right u28 u33 u34

private theorem c911 : before m (6, 9) = false → before m (3, 12) = true → before m (8, 15) = true → before m (13, 17) = true → before m (1, 17) = true → before m (3, 9) = true → before m (16, 17) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceTrue (fun h => c656 left right h5 h h0)
  have u1 := forceTrue (fun h => c764 left right h4 h h0)
  have u2 := forceTrue (fun h => c383 left right h2 u0 h)
  have u3 := forceTrue (fun h => c638 left right h1 u1 h)
  have u4 := forceTrue (fun h => c139 left right h3 u2 h)
  exact c199 left right u4 u3 h6

private theorem c912 : before m (7, 12) = true → before m (8, 15) = true → before m (6, 11) = false → before m (13, 17) = true → before m (1, 17) = true → before m (3, 9) = true → before m (3, 10) = true → before m (16, 17) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceTrue (fun h => c442 left right h0 h6 h)
  have u1 := forceTrue (fun h => c911 left right h u0 h1 h3 h4 h5 h7)
  have u2 := forceFalse (fun h => c411 left right h u1 h2)
  have u3 := forceFalse (fun h => c448 left right h u1 h2)
  have u4 := forceTrue (fun h => c387 left right h1 u2 h)
  have u5 := forceTrue (fun h => c446 left right h0 u3 h)
  have u6 := forceTrue (fun h => c139 left right h3 u4 h)
  exact c185 left right u6 u5 h7

private theorem c913 : before m (2, 11) = false → before m (15, 18) = false → before m (3, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c895 left right h h3 h4)
  have u1 := forceTrue (fun h => c55 left right h3 h u0)
  have u2 := forceTrue (fun h => c906 left right h h3 h4)
  have u3 := forceTrue (fun h => c483 left right u1 u2 h)
  have u4 := forceTrue (fun h => c679 left right u3 h h1)
  have u5 := forceTrue (fun h => c57 left right h3 h u0)
  have u6 := forceTrue (fun h => c138 left right u5 h h1)
  have u7 := forceTrue (fun h => c492 left right u1 h h1)
  have u8 := forceTrue (fun h => c53 left right h3 h u0)
  have u9 := forceTrue (fun h => c763 left right u8 h h1)
  have u10 := forceFalse (fun h => c39 left right h3 h h1)
  have u11 := forceTrue (fun h => c618 left right h2 h u0)
  have u12 := forceTrue (fun h => c47 left right h3 u11 h)
  have u13 := forceFalse (fun h => c46 left right h3 u11 h)
  have u14 := forceTrue (fun h => c20 left right h4 h2 h)
  have u15 := forceFalse (fun h => c471 left right h u3 h0)
  have u16 := forceTrue (fun h => c702 left right u2 h0 h)
  have u17 := forceTrue (fun h => c669 left right u3 h0 h)
  have u18 := forceTrue (fun h => c367 left right u17 h u10)
  have u19 := forceFalse (fun h => c912 left right h u18 u15 u6 u9 u12 u14 u0)
  have u20 := forceTrue (fun h => c718 left right u4 u19 h)
  have u21 := forceTrue (fun h => c565 left right u16 h u19)
  have u22 := forceTrue (fun h => c139 left right u6 u20 h)
  have u23 := forceFalse (fun h => c188 left right u22 h u0)
  have u24 := forceTrue (fun h => c501 left right u7 u23 h)
  have u25 := forceFalse (fun h => c374 left right u24 h u0)
  have u26 := forceTrue (fun h => c377 left right u24 h u0)
  have u27 := forceTrue (fun h => c766 left right u9 u25 h)
  have u28 := forceTrue (fun h => c400 left right u26 u14 h)
  have u29 := forceFalse (fun h => c13 left right h4 u27 h)
  have u30 := forceFalse (fun h => c640 left right h u29 u19)
  have u31 := forceFalse (fun h => c593 left right u21 h u29)
  have u32 := forceFalse (fun h => c353 left right u17 h u30)
  have u33 := forceTrue (fun h => c630 left right u28 u30 h)
  have u34 := forceFalse (fun h => c807 left right h u13 u31)
  have u35 := forceTrue (fun h => c652 left right u14 u32 h)
  have u36 := forceTrue (fun h => c302 left right u33 u35 h)
  exact c538 left right u36 u9 u34

private theorem c914 : before m (13, 16) = true → before m (3, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c895 left right h h2 h3)
  have u1 := forceTrue (fun h => c618 left right h1 h u0)
  have u2 := forceFalse (fun h => c46 left right h2 u1 h)
  have u3 := forceTrue (fun h => c20 left right h3 h1 h)
  have u4 := forceFalse (fun h => c18 left right h3 h1 h)
  have u5 := forceTrue (fun h => c55 left right h2 h u0)
  have u6 := forceTrue (fun h => c906 left right h h2 h3)
  have u7 := forceTrue (fun h => c483 left right u5 u6 h)
  have u8 := forceTrue (fun h => c57 left right h2 h u0)
  have u9 := forceTrue (fun h => c56 left right h2 h u0)
  have u10 := forceTrue (fun h => c53 left right h2 h u0)
  have u11 := forceFalse (fun h => c910 left right h h0 h1 h2 h3)
  have u12 := forceFalse (fun h => c5 left right h3 h u11)
  have u13 := forceFalse (fun h => c39 left right h2 h u11)
  have u14 := forceTrue (fun h => c763 left right u10 h u11)
  have u15 := forceTrue (fun h => c490 left right u5 h u11)
  have u16 := forceTrue (fun h => c316 left right u9 h u11)
  have u17 := forceTrue (fun h => c138 left right u8 h u11)
  have u18 := forceTrue (fun h => c679 left right u7 h u11)
  have u19 := forceTrue (fun h => c619 left right h1 h u12)
  have u20 := forceTrue (fun h => c140 left right u17 u19 h)
  have u21 := forceTrue (fun h => c128 left right u8 u19 h)
  have u22 := forceTrue (fun h => c143 left right h0 u19 h)
  have u23 := forceTrue (fun h => c913 left right h u11 h1 h2 h3)
  have u24 := forceFalse (fun h => c41 left right h2 h u23)
  have u25 := forceTrue (fun h => c329 left right u16 h u24)
  have u26 := forceTrue (fun h => c287 left right u22 h u24)
  have u27 := forceFalse (fun h => c185 left right h u25 u0)
  have u28 := forceFalse (fun h => c139 left right u17 h u27)
  have u29 := forceTrue (fun h => c280 left right u20 h u27)
  have u30 := forceTrue (fun h => c847 left right h u28 u13)
  have u31 := forceTrue (fun h => c296 left right u29 u30 h)
  have u32 := forceTrue (fun h => c273 left right u21 u30 h)
  have u33 := forceFalse (fun h => c433 left right u31 h u4)
  have u34 := forceFalse (fun h => c421 left right u32 h u2)
  have u35 := forceTrue (fun h => c713 left right u18 u33 h)
  have u36 := forceTrue (fun h => c570 left right u35 h u28)
  have u37 := forceFalse (fun h => c594 left right u36 h u34)
  have u38 := forceFalse (fun h => c538 left right h u14 u37)
  have u39 := forceFalse (fun h => c302 left right u26 h u38)
  have u40 := forceTrue (fun h => c509 left right u15 u39 h)
  have u41 := forceTrue (fun h => c652 left right u3 h u39)
  exact c383 left right u40 u41 u28

private theorem c915 : before m (3, 17) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c906 left right h h1 h2)
  have u1 := forceFalse (fun h => c895 left right h h1 h2)
  have u2 := forceTrue (fun h => c57 left right h1 h u1)
  have u3 := forceFalse (fun h => c18 left right h2 h0 h)
  have u4 := forceFalse (fun h => c914 left right h h0 h1 h2)
  have u5 := forceTrue (fun h => c709 left right u0 h u4)
  have u6 := forceTrue (fun h => c137 left right u2 u4 h)
  exact c89 left right u6 u5 u3

private theorem c917 : before m (9, 12) = true → before m (6, 12) = false → before m (1, 4) = true → before m (4, 11) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c344 left right h0 h h2)
  have u1 := forceFalse (fun h => c343 left right h0 h h1)
  exact c581 left right h3 u0 u1

private theorem c918 : before m (13, 16) = false → before m (15, 18) = true → before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c906 left right h h2 h3)
  have u1 := forceFalse (fun h => c915 left right h h2 h3)
  have u2 := forceFalse (fun h => c48 left right h2 h u1)
  have u3 := forceTrue (fun h => c698 left right u0 h u2)
  have u4 := forceFalse (fun h => c895 left right h h2 h3)
  have u5 := forceTrue (fun h => c701 left right u0 h u2)
  have u6 := forceFalse (fun h => c41 left right h2 h u5)
  have u7 := forceTrue (fun h => c823 left right h u6 u4)
  have u8 := forceTrue (fun h => c706 left right u0 h u6)
  have u9 := forceTrue (fun h => c720 left right u8 u7 h)
  have u10 := forceTrue (fun h => c743 left right u3 u9 h)
  have u11 := forceTrue (fun h => c707 left right u0 h u2)
  have u12 := forceFalse (fun h => c262 left right h u6 u4)
  have u13 := forceTrue (fun h => c719 left right u11 u12 h)
  have u14 := forceFalse (fun h => c35 left right h2 h u13)
  have u15 := forceTrue (fun h => c848 left right h u6 u4)
  have u16 := forceTrue (fun h => c348 left right u15 u11 h)
  have u17 := forceTrue (fun h => c53 left right h2 h u4)
  have u18 := forceTrue (fun h => c754 left right u17 h u1)
  have u19 := forceTrue (fun h => c703 left right u0 h u2)
  have u20 := forceTrue (fun h => c726 left right u19 u18 h)
  have u21 := forceFalse (fun h => c13 left right h3 h u3)
  have u22 := forceFalse (fun h => c8 left right h3 h u5)
  have u23 := forceFalse (fun h => c781 left right h h0 u4)
  have u24 := forceTrue (fun h => c762 left right u17 u23 h)
  have u25 := forceTrue (fun h => c882 left right h u24 u22 u14 h1 h2 h3)
  have u26 := forceTrue (fun h => c551 left right u24 h u22)
  have u27 := forceTrue (fun h => c547 left right u24 h u21)
  have u28 := forceFalse (fun h => c156 left right u25 h u10)
  have u29 := forceFalse (fun h => c164 left right u25 h u2)
  have u30 := forceTrue (fun h => c791 left right u20 h u29)
  have u31 := forceTrue (fun h => c790 left right u20 h u29)
  have u32 := forceFalse (fun h => c480 left right h u30 u23)
  have u33 := forceFalse (fun h => c463 left right h u30 u23)
  have u34 := forceTrue (fun h => c545 left right u24 u31 h)
  have u35 := forceFalse (fun h => c466 left right h u32 u28)
  have u36 := forceFalse (fun h => c354 left right u34 h u2)
  have u37 := forceFalse (fun h => c656 left right h u36 u32)
  have u38 := forceFalse (fun h => c917 left right h u35 u31 u26)
  have u39 := forceFalse (fun h => c329 left right h u38 u6)
  have u40 := forceTrue (fun h => c332 left right u16 u38 h)
  have u41 := forceFalse (fun h => c283 left right h u15 u39)
  have u42 := forceFalse (fun h => c83 left right h1 u40 h)
  have u43 := forceTrue (fun h => c710 left right u0 h u41)
  have u44 := forceTrue (fun h => c528 left right u43 u27 h)
  have u45 := forceTrue (fun h => c583 left right u44 h u42)
  have u46 := forceFalse (fun h => c585 left right u45 h u37)
  have u47 := forceTrue (fun h => c587 left right u45 u31 h)
  have u48 := forceTrue (fun h => c293 left right u40 u46 h)
  have u49 := forceTrue (fun h => c418 left right u47 h h0)
  have u50 := forceTrue (fun h => c86 left right h1 u48 h)
  exact c396 left right u49 u50 u33

private theorem c919 : before m (3, 12) = true → before m (3, 16) = false → before m (9, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c164 left right h h0 h1)
  have u1 := forceFalse (fun h => c325 left right h h0 h1)
  exact c315 left right h2 u1 u0

private theorem c920 : before m (16, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c895 left right h h0 h1)
  have u1 := forceTrue (fun h => c53 left right h0 h u0)
  have u2 := forceTrue (fun h => c55 left right h0 h u0)
  have u3 := forceTrue (fun h => c56 left right h0 h u0)
  have u4 := forceTrue (fun h => c57 left right h0 h u0)
  have u5 := forceTrue (fun h => c906 left right h h0 h1)
  have u6 := forceFalse (fun h => c915 left right h h0 h1)
  have u7 := forceFalse (fun h => c48 left right h0 h u6)
  have u8 := forceTrue (fun h => c754 left right u1 h u6)
  have u9 := forceTrue (fun h => c707 left right u5 h u7)
  have u10 := forceTrue (fun h => c701 left right u5 h u7)
  have u11 := forceTrue (fun h => c699 left right u5 h u7)
  have u12 := forceTrue (fun h => c703 left right u5 h u7)
  have u13 := forceFalse (fun h => c41 left right h0 h u10)
  have u14 := forceTrue (fun h => c740 left right u11 u8 h)
  have u15 := forceTrue (fun h => c726 left right u12 u8 h)
  have u16 := forceFalse (fun h => c262 left right h u13 u0)
  have u17 := forceFalse (fun h => c199 left right h u15 u0)
  have u18 := forceTrue (fun h => c719 left right u9 u16 h)
  have u19 := forceFalse (fun h => c35 left right h0 h u18)
  have u20 := forceFalse (fun h => c919 left right h u7 u3)
  have u21 := forceTrue (fun h => c839 left right u20 h u19)
  have u22 := forceFalse (fun h => c139 left right h u21 u17)
  have u23 := forceTrue (fun h => c138 left right u4 u22 h)
  have u24 := forceTrue (fun h => c918 left right h u23 h0 h1)
  have u25 := forceFalse (fun h => c141 left right u24 h u13)
  have u26 := forceFalse (fun h => c145 left right u24 h u14)
  have u27 := forceFalse (fun h => c390 left right h u26 u25)
  have u28 := forceFalse (fun h => c367 left right h u27 u19)
  have u29 := forceTrue (fun h => c716 left right u9 h u27)
  have u30 := forceTrue (fun h => c489 left right u2 h u28)
  exact c517 left right u30 u29 u20

private theorem c921 : before m (3, 16) = false → before m (5, 6) = false → before m (5, 12) = false → before m (3, 12) = false → before m (2, 16) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c695 left right h4 h h0)
  have u1 := forceTrue (fun h => c703 left right h4 h h0)
  have u2 := forceTrue (fun h => c726 left right u1 u0 h)
  have u3 := forceTrue (fun h => c730 left right u1 h1 h)
  have u4 := forceTrue (fun h => c791 left right u2 h h3)
  exact c465 left right u3 u4 h2

private theorem c922 : before m (3, 8) = true → before m (3, 12) = false → before m (17, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c920 left right h h2)
  have u1 := forceTrue (fun h => c29 left right h2 h u0)
  have u2 := forceFalse (fun h => c353 left right h h0 h1)
  have u3 := forceFalse (fun h => c369 left right h h0 h1)
  have u4 := forceFalse (fun h => c517 left right h h0 h1)
  have u5 := forceFalse (fun h => c613 left right h h1 u3)
  have u6 := forceFalse (fun h => c489 left right h u4 u2)
  have u7 := forceFalse (fun h => c17 left right h2 h u6)
  have u8 := forceTrue (fun h => c921 left right h u7 u4 h1 u1)
  have u9 := forceFalse (fun h => c189 left right h u8 u5)
  exact c625 left right u8 h1 u9

private theorem c923 : before m (3, 16) = true → before m (3, 12) = false → before m (17, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c922 left right h h1 h2)
  have u1 := forceFalse (fun h => c920 left right h h2)
  have u2 := forceFalse (fun h => c1 left right h2 h u1)
  have u3 := forceTrue (fun h => c29 left right h2 h u1)
  have u4 := forceTrue (fun h => c625 left right h0 h1 h)
  have u5 := forceTrue (fun h => c624 left right h0 u0 h)
  have u6 := forceTrue (fun h => c189 left right u4 h0 h)
  have u7 := forceTrue (fun h => c356 left right u5 u3 h)
  have u8 := forceFalse (fun h => c359 left right u5 h u1)
  have u9 := forceTrue (fun h => c364 left right u5 h u1)
  have u10 := forceTrue (fun h => c19 left right h2 u6 h)
  have u11 := forceTrue (fun h => c20 left right h2 u6 h)
  have u12 := forceTrue (fun h => c21 left right h2 u6 h)
  have u13 := forceTrue (fun h => c615 left right u6 h1 h)
  have u14 := forceTrue (fun h => c612 left right u6 h1 h)
  have u15 := forceTrue (fun h => c610 left right u6 h1 h)
  have u16 := forceTrue (fun h => c667 left right u7 u8 h)
  have u17 := forceFalse (fun h => c592 left right h u10 u0)
  have u18 := forceTrue (fun h => c400 left right u9 u11 h)
  have u19 := forceTrue (fun h => c652 left right u11 u0 h)
  have u20 := forceFalse (fun h => c442 left right h u11 h1)
  have u21 := forceTrue (fun h => c628 left right u12 h1 h)
  have u22 := forceFalse (fun h => c7 left right h2 u13 h)
  have u23 := forceFalse (fun h => c13 left right h2 u14 h)
  have u24 := forceFalse (fun h => c557 left right u15 h u2)
  have u25 := forceTrue (fun h => c558 left right u15 h u20)
  have u26 := forceTrue (fun h => c548 left right u16 h u1)
  have u27 := forceTrue (fun h => c630 left right u18 h1 h)
  have u28 := forceFalse (fun h => c580 left right h u17 u22)
  have u29 := forceFalse (fun h => c804 left right h u24 u23)
  have u30 := forceFalse (fun h => c594 left right u25 h u29)
  have u31 := forceTrue (fun h => c590 left right u26 u17 h)
  have u32 := forceTrue (fun h => c302 left right u27 u19 h)
  have u33 := forceTrue (fun h => c596 left right u25 u28 h)
  have u34 := forceFalse (fun h => c104 left right h u21 u31)
  have u35 := forceFalse (fun h => c538 left right u32 h u30)
  have u36 := forceTrue (fun h => c203 left right u4 h u34)
  have u37 := forceFalse (fun h => c603 left right u6 h u35)
  exact c206 left right u36 u33 u37

private theorem c924 : before m (3, 12) = false → before m (17, 18) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c920 left right h h1)
  have u1 := forceTrue (fun h => c34 left right h1 h u0)
  have u2 := forceTrue (fun h => c29 left right h1 h u0)
  have u3 := forceFalse (fun h => c922 left right h h0 h1)
  have u4 := forceFalse (fun h => c923 left right h h0 h1)
  have u5 := forceTrue (fun h => c707 left right u2 h u4)
  have u6 := forceTrue (fun h => c701 left right u2 h u4)
  have u7 := forceTrue (fun h => c699 left right u2 h u4)
  have u8 := forceTrue (fun h => c703 left right u2 h u4)
  have u9 := forceTrue (fun h => c716 left right u5 u3 h)
  have u10 := forceFalse (fun h => c266 left right h u6 h0)
  have u11 := forceFalse (fun h => c121 left right u1 h u7)
  have u12 := forceFalse (fun h => c170 left right h u8 u0)
  have u13 := forceTrue (fun h => c391 left right u9 u11 h)
  have u14 := forceFalse (fun h => c248 left right h u10 u12)
  exact c117 left right u1 u13 u14

private theorem c926 : before m (11, 16) = false → before m (3, 8) = false → before m (17, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c920 left right h h2)
  have u1 := forceTrue (fun h => c29 left right h2 h u0)
  have u2 := forceTrue (fun h => c924 left right h h2)
  have u3 := forceTrue (fun h => c645 left right u2 h1 h)
  have u4 := forceTrue (fun h => c356 left right u3 u1 h)
  have u5 := forceFalse (fun h => c359 left right u3 h u0)
  have u6 := forceTrue (fun h => c667 left right u4 u5 h)
  have u7 := forceTrue (fun h => c548 left right u6 h u0)
  have u8 := forceTrue (fun h => c33 left right h2 h u0)
  have u9 := forceTrue (fun h => c286 left right u8 u2 h)
  have u10 := forceTrue (fun h => c643 left right u2 h1 h)
  have u11 := forceTrue (fun h => c352 left right u3 u10 h)
  have u12 := forceTrue (fun h => c493 left right u11 h u0)
  have u13 := forceTrue (fun h => c496 left right u12 u9 h)
  have u14 := forceTrue (fun h => c19 left right h2 u13 h)
  have u15 := forceFalse (fun h => c592 left right h u14 h1)
  have u16 := forceTrue (fun h => c590 left right u7 u15 h)
  have u17 := forceTrue (fun h => c700 left right u1 u5 h)
  have u18 := forceTrue (fun h => c644 left right u2 h1 h)
  have u19 := forceFalse (fun h => c159 left right h u18 u0)
  have u20 := forceFalse (fun h => c360 left right u3 h u19)
  have u21 := forceFalse (fun h => c563 left right u17 h u20)
  have u22 := forceTrue (fun h => c498 left right u12 u1 h)
  have u23 := forceTrue (fun h => c689 left right u22 u5 h)
  have u24 := forceFalse (fun h => c13 left right h2 u23 h)
  have u25 := forceFalse (fun h => c804 left right h u21 u24)
  have u26 := forceTrue (fun h => c20 left right h2 u13 h)
  have u27 := forceTrue (fun h => c652 left right u26 h1 h)
  have u28 := forceTrue (fun h => c552 left right u6 h u19)
  have u29 := forceTrue (fun h => c495 left right u11 h u0)
  have u30 := forceFalse (fun h => c1 left right h2 h u0)
  have u31 := forceTrue (fun h => c823 left right h h0 u30)
  have u32 := forceTrue (fun h => c287 left right u8 h h0)
  have u33 := forceTrue (fun h => c330 left right u29 h h0)
  have u34 := forceTrue (fun h => c604 left right u13 u31 h)
  have u35 := forceTrue (fun h => c302 left right u32 u27 h)
  have u36 := forceTrue (fun h => c11 left right h2 u33 h)
  have u37 := forceTrue (fun h => c538 left right u35 u34 h)
  have u38 := forceTrue (fun h => c306 left right u36 u16 h)
  have u39 := forceFalse (fun h => c594 left right h u37 u25)
  have u40 := forceFalse (fun h => c126 left right u38 h u19)
  exact c570 left right u28 u39 u40

private theorem c927 : before m (4, 7) = false → before m (11, 16) = true → before m (6, 9) = true → before m (4, 18) = true → before m (12, 18) = false → before m (8, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c552 left right h3 h h4)
  have u1 := forceFalse (fun h => c242 left right h1 h h0)
  have u2 := forceTrue (fun h => c570 left right u0 h0 h)
  have u3 := forceFalse (fun h => c413 left right h h3 u1)
  have u4 := forceFalse (fun h => c126 left right h u2 h4)
  have u5 := forceTrue (fun h => c361 left right h5 u3 h)
  exact c306 left right u5 h2 u4

private theorem c928 : before m (12, 15) = false → before m (3, 8) = false → before m (17, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c926 left right h h1 h2)
  have u1 := forceFalse (fun h => c920 left right h h2)
  have u2 := forceTrue (fun h => c29 left right h2 h u1)
  have u3 := forceTrue (fun h => c924 left right h h2)
  have u4 := forceTrue (fun h => c645 left right u3 h1 h)
  have u5 := forceTrue (fun h => c356 left right u4 u2 h)
  have u6 := forceFalse (fun h => c359 left right u4 h u1)
  have u7 := forceTrue (fun h => c667 left right u5 u6 h)
  have u8 := forceTrue (fun h => c548 left right u7 h u1)
  have u9 := forceTrue (fun h => c33 left right h2 h u1)
  have u10 := forceTrue (fun h => c286 left right u9 u3 h)
  have u11 := forceTrue (fun h => c643 left right u3 h1 h)
  have u12 := forceTrue (fun h => c352 left right u4 u11 h)
  have u13 := forceTrue (fun h => c493 left right u12 h u1)
  have u14 := forceTrue (fun h => c496 left right u13 u10 h)
  have u15 := forceTrue (fun h => c19 left right h2 u14 h)
  have u16 := forceFalse (fun h => c592 left right h u15 h1)
  have u17 := forceTrue (fun h => c590 left right u8 u16 h)
  have u18 := forceTrue (fun h => c644 left right u3 h1 h)
  have u19 := forceFalse (fun h => c159 left right h u18 u1)
  have u20 := forceTrue (fun h => c494 left right u12 h u19)
  have u21 := forceTrue (fun h => c678 left right u5 h u19)
  have u22 := forceFalse (fun h => c4 left right h2 h u21)
  have u23 := forceTrue (fun h => c619 left right u14 h u22)
  have u24 := forceTrue (fun h => c290 left right u23 u20 h)
  have u25 := forceTrue (fun h => c366 left right u4 h u19)
  have u26 := forceTrue (fun h => c333 left right u24 h h0)
  have u27 := forceTrue (fun h => c387 left right u25 h h0)
  have u28 := forceTrue (fun h => c11 left right h2 u26 h)
  have u29 := forceTrue (fun h => c411 left right u27 u17 h)
  have u30 := forceTrue (fun h => c306 left right u28 u17 h)
  have u31 := forceFalse (fun h => c7 left right h2 h u29)
  have u32 := forceTrue (fun h => c127 left right u30 u0 h)
  exact c230 left right u32 u31 u19

private theorem c929 : before m (3, 8) = false → before m (17, 18) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c920 left right h h1)
  have u1 := forceTrue (fun h => c33 left right h1 h u0)
  have u2 := forceTrue (fun h => c924 left right h h1)
  have u3 := forceTrue (fun h => c286 left right u1 u2 h)
  have u4 := forceTrue (fun h => c29 left right h1 h u0)
  have u5 := forceTrue (fun h => c645 left right u2 h0 h)
  have u6 := forceTrue (fun h => c644 left right u2 h0 h)
  have u7 := forceTrue (fun h => c643 left right u2 h0 h)
  have u8 := forceTrue (fun h => c356 left right u5 u4 h)
  have u9 := forceFalse (fun h => c359 left right u5 h u0)
  have u10 := forceTrue (fun h => c352 left right u5 u7 h)
  have u11 := forceFalse (fun h => c159 left right h u6 u0)
  have u12 := forceTrue (fun h => c700 left right u4 u9 h)
  have u13 := forceTrue (fun h => c667 left right u8 u9 h)
  have u14 := forceTrue (fun h => c493 left right u10 h u0)
  have u15 := forceFalse (fun h => c360 left right u5 h u11)
  have u16 := forceTrue (fun h => c548 left right u13 h u0)
  have u17 := forceTrue (fun h => c498 left right u14 u4 h)
  have u18 := forceTrue (fun h => c496 left right u14 u3 h)
  have u19 := forceFalse (fun h => c563 left right u12 h u15)
  have u20 := forceTrue (fun h => c689 left right u17 u9 h)
  have u21 := forceTrue (fun h => c19 left right h1 u18 h)
  have u22 := forceFalse (fun h => c13 left right h1 u20 h)
  have u23 := forceFalse (fun h => c592 left right h u21 h0)
  have u24 := forceFalse (fun h => c804 left right h u19 u22)
  have u25 := forceTrue (fun h => c590 left right u16 u23 h)
  have u26 := forceTrue (fun h => c926 left right h h0 h1)
  have u27 := forceTrue (fun h => c927 left right h u26 u25 u13 u11 u5)
  have u28 := forceFalse (fun h => c594 left right u27 h u24)
  have u29 := forceTrue (fun h => c928 left right h h0 h1)
  have u30 := forceTrue (fun h => c214 left right u29 h u11)
  have u31 := forceFalse (fun h => c126 left right h u29 u11)
  have u32 := forceTrue (fun h => c661 left right u8 u30 h)
  exact c756 left right u32 u28 u31

private theorem c930 : before m (4, 9) = true → before m (4, 7) = false → before m (4, 10) = false → before m (4, 11) = false → before m (2, 18) = false → before m (2, 8) = true → before m (6, 13) = true → before m (2, 16) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c226 left right h h7 h4)
  have u1 := forceFalse (fun h => c469 left right h h0 h3)
  have u2 := forceFalse (fun h => c451 left right h h0 h2)
  have u3 := forceFalse (fun h => c733 left right h h4 u1)
  have u4 := forceTrue (fun h => c464 left right h6 u1 h)
  have u5 := forceFalse (fun h => c573 left right h h1 u2)
  have u6 := forceTrue (fun h => c702 left right h7 u3 h)
  have u7 := forceFalse (fun h => c747 left right h u3 u0)
  have u8 := forceTrue (fun h => c566 left right u6 u5 h)
  have u9 := forceTrue (fun h => c742 left right h5 u7 h)
  exact c144 left right u8 u4 u9

private theorem c931 : before m (1, 6) = false → before m (9, 18) = false → before m (13, 18) = false → before m (1, 15) = true → before m (11, 12) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c929 left right h h5)
  have u1 := forceFalse (fun h => c263 left right h4 h u0)
  have u2 := forceFalse (fun h => c361 left right h u1 h1)
  have u3 := forceTrue (fun h => c25 left right h5 h u2)
  have u4 := forceFalse (fun h => c11 left right h5 h h1)
  have u5 := forceFalse (fun h => c393 left right h u1 u4)
  have u6 := forceTrue (fun h => c26 left right h5 h h1)
  have u7 := forceTrue (fun h => c32 left right h5 h h2)
  have u8 := forceTrue (fun h => c31 left right h5 h h2)
  have u9 := forceTrue (fun h => c924 left right h h5)
  have u10 := forceFalse (fun h => c920 left right h h5)
  have u11 := forceTrue (fun h => c33 left right h5 h u10)
  have u12 := forceTrue (fun h => c29 left right h5 h u10)
  have u13 := forceFalse (fun h => c756 left right h h0 h2)
  have u14 := forceFalse (fun h => c661 left right h h3 u13)
  have u15 := forceFalse (fun h => c22 left right h5 h u13)
  have u16 := forceFalse (fun h => c226 left right h u12 u14)
  have u17 := forceFalse (fun h => c540 left right h u12 u14)
  have u18 := forceFalse (fun h => c603 left right h h3 u15)
  have u19 := forceTrue (fun h => c272 left right h4 h u16)
  have u20 := forceTrue (fun h => c642 left right u9 h u17)
  have u21 := forceFalse (fun h => c265 left right h4 h u17)
  have u22 := forceFalse (fun h => c554 left right h u9 u18)
  have u23 := forceTrue (fun h => c300 left right u7 u19 h)
  have u24 := forceFalse (fun h => c598 left right h u20 u18)
  have u25 := forceFalse (fun h => c285 left right u11 h u22)
  have u26 := forceFalse (fun h => c441 left right u19 h u24)
  have u27 := forceFalse (fun h => c805 left right h h0 u26)
  have u28 := forceFalse (fun h => c930 left right h u26 u25 u21 u14 u3 u8 u12)
  have u29 := forceTrue (fun h => c737 left right u6 h u28)
  have u30 := forceFalse (fun h => c453 left right h u29 u14)
  have u31 := forceFalse (fun h => c744 left right u29 h u27)
  have u32 := forceTrue (fun h => c437 left right u23 u30 h)
  have u33 := forceFalse (fun h => c417 left right h u31 u28)
  have u34 := forceTrue (fun h => c284 left right u11 u32 h)
  have u35 := forceFalse (fun h => c146 left right h u32 u33)
  exact c379 left right u34 u5 u35

private theorem c932 : before m (6, 9) = true → before m (13, 18) = false → before m (1, 15) = true → before m (11, 12) = true → before m (11, 16) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c32 left right h5 h h1)
  have u1 := forceTrue (fun h => c31 left right h5 h h1)
  have u2 := forceTrue (fun h => c28 left right h5 h h1)
  have u3 := forceTrue (fun h => c929 left right h h5)
  have u4 := forceFalse (fun h => c263 left right h3 h u3)
  have u5 := forceFalse (fun h => c920 left right h h5)
  have u6 := forceTrue (fun h => c33 left right h5 h u5)
  have u7 := forceTrue (fun h => c924 left right h h5)
  have u8 := forceTrue (fun h => c286 left right u6 u7 h)
  have u9 := forceFalse (fun h => c1 left right h5 h u5)
  have u10 := forceTrue (fun h => c29 left right h5 h u5)
  have u11 := forceTrue (fun h => c478 left right h0 u10 h)
  have u12 := forceFalse (fun h => c306 left right h h0 h1)
  have u13 := forceFalse (fun h => c361 left right h u4 u12)
  have u14 := forceTrue (fun h => c931 left right h u12 h1 h2 h3 h5)
  have u15 := forceTrue (fun h => c638 left right u7 u14 h)
  have u16 := forceTrue (fun h => c658 left right u3 u14 h)
  have u17 := forceTrue (fun h => c480 left right h0 u14 h)
  have u18 := forceTrue (fun h => c457 left right u11 u14 h)
  have u19 := forceFalse (fun h => c199 left right h u15 u9)
  have u20 := forceFalse (fun h => c145 left right u18 h u16)
  have u21 := forceTrue (fun h => c779 left right u17 h u19)
  have u22 := forceTrue (fun h => c725 left right u2 h u20)
  have u23 := forceFalse (fun h => c297 left right u0 h u20)
  have u24 := forceTrue (fun h => c462 left right u1 u21 h)
  have u25 := forceTrue (fun h => c268 left right h3 u22 h)
  have u26 := forceTrue (fun h => c444 left right u25 h u23)
  have u27 := forceTrue (fun h => c515 left right u24 h u20)
  have u28 := forceTrue (fun h => c16 left right h5 u27 h)
  have u29 := forceFalse (fun h => c301 left right u0 u27 h)
  have u30 := forceTrue (fun h => c493 left right u28 h u5)
  have u31 := forceTrue (fun h => c483 left right u28 u10 h)
  have u32 := forceTrue (fun h => c663 left right u31 u29 h)
  have u33 := forceTrue (fun h => c731 left right u22 u29 h)
  have u34 := forceTrue (fun h => c496 left right u30 u8 h)
  have u35 := forceFalse (fun h => c545 left right u32 h u13)
  have u36 := forceTrue (fun h => c242 left right h4 u33 h)
  have u37 := forceFalse (fun h => c18 left right h5 u34 h)
  have u38 := forceTrue (fun h => c808 left right u14 u35 h)
  have u39 := forceFalse (fun h => c452 left right u26 h u37)
  exact c593 left right u36 u38 u39

private theorem c933 : before m (12, 15) = true → before m (12, 18) = false → before m (11, 16) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c248 left right h2 h h1)
  have u1 := forceTrue (fun h => c929 left right h h3)
  have u2 := forceTrue (fun h => c214 left right h0 h h1)
  have u3 := forceTrue (fun h => c215 left right h0 h h1)
  have u4 := forceFalse (fun h => c126 left right h h0 h1)
  have u5 := forceTrue (fun h => c28 left right h3 h u4)
  have u6 := forceFalse (fun h => c932 left right h u4 u2 u0 h2 h3)
  have u7 := forceTrue (fun h => c30 left right h3 u6 h)
  have u8 := forceTrue (fun h => c308 left right u7 u3 h)
  have u9 := forceFalse (fun h => c310 left right u7 h u4)
  have u10 := forceTrue (fun h => c661 left right u8 u2 h)
  have u11 := forceTrue (fun h => c724 left right u5 u9 h)
  have u12 := forceTrue (fun h => c756 left right u10 h u4)
  have u13 := forceTrue (fun h => c404 left right u11 u10 h)
  have u14 := forceTrue (fun h => c658 left right u1 u12 h)
  exact c360 left right u13 u14 h1

private theorem c934 : before m (9, 18) = true → before m (13, 18) = false → before m (8, 18) = false → before m (8, 15) = false → before m (2, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c309 left right h0 h4 h)
  have u1 := forceFalse (fun h => c310 left right h0 h h1)
  have u2 := forceTrue (fun h => c676 left right u0 h h2)
  exact c714 left right u2 u1 h3

private theorem c935 : before m (8, 13) = true → before m (15, 17) = false → before m (1, 4) = false → before m (8, 14) = false → before m (8, 15) = false → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c920 left right h h5)
  have u1 := forceFalse (fun h => c91 left right h h1 u0)
  have u2 := forceTrue (fun h => c924 left right h h5)
  have u3 := forceTrue (fun h => c33 left right h5 h u0)
  have u4 := forceTrue (fun h => c284 left right u3 h0 h)
  have u5 := forceFalse (fun h => c291 left right h h0 h4)
  have u6 := forceTrue (fun h => c379 left right u4 h3 h)
  have u7 := forceFalse (fun h => c619 left right h u5 h1)
  have u8 := forceTrue (fun h => c846 left right h u5 u1)
  have u9 := forceTrue (fun h => c146 left right u6 h0 h)
  have u10 := forceFalse (fun h => c554 left right h u2 u7)
  have u11 := forceTrue (fun h => c417 left right u9 h2 h)
  have u12 := forceFalse (fun h => c285 left right u3 h u10)
  exact c451 left right u8 u11 u12

private theorem c936 : before m (3, 17) = false → before m (3, 10) = true → before m (6, 11) = true → before m (15, 18) = false → before m (1, 4) = false → before m (9, 15) = false → before m (11, 16) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceTrue (fun h => c473 left right h2 h h3)
  have u1 := forceFalse (fun h => c920 left right h h7)
  have u2 := forceTrue (fun h => c33 left right h7 h u1)
  have u3 := forceTrue (fun h => c924 left right h h7)
  have u4 := forceTrue (fun h => c286 left right u2 u3 h)
  have u5 := forceFalse (fun h => c496 left right h u4 h0)
  have u6 := forceFalse (fun h => c554 left right h u3 h0)
  have u7 := forceFalse (fun h => c492 left right h u5 h3)
  have u8 := forceFalse (fun h => c243 left right h6 h u6)
  have u9 := forceFalse (fun h => c16 left right h7 h u7)
  have u10 := forceFalse (fun h => c469 left right h2 h u8)
  have u11 := forceTrue (fun h => c651 left right h1 h u9)
  have u12 := forceTrue (fun h => c818 left right h4 u10 h)
  have u13 := forceTrue (fun h => c459 left right u0 u11 h)
  exact c290 left right u13 u12 h5

private theorem c937 : before m (2, 18) = true → before m (13, 18) = false → before m (12, 18) = false → before m (11, 16) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c27 left right h4 h h2)
  have u1 := forceTrue (fun h => c929 left right h h4)
  have u2 := forceFalse (fun h => c933 left right h h2 h3 h4)
  have u3 := forceFalse (fun h => c383 left right h u1 u2)
  have u4 := forceFalse (fun h => c366 left right h u3 h2)
  have u5 := forceFalse (fun h => c934 left right h h1 u4 u3 u0)
  have u6 := forceTrue (fun h => c248 left right h3 h h2)
  have u7 := forceTrue (fun h => c30 left right h4 h u5)
  have u8 := forceFalse (fun h => c932 left right u7 h1 h u6 h3 h4)
  have u9 := forceFalse (fun h => c760 left right h u8 u5)
  have u10 := forceTrue (fun h => c477 left right u7 u1 h)
  have u11 := forceFalse (fun h => c11 left right h4 h u5)
  have u12 := forceFalse (fun h => c333 left right h u11 u2)
  have u13 := forceTrue (fun h => c32 left right h4 h h1)
  have u14 := forceTrue (fun h => c31 left right h4 h h1)
  have u15 := forceFalse (fun h => c12 left right h4 h u4)
  have u16 := forceFalse (fun h => c263 left right u6 h u1)
  have u17 := forceFalse (fun h => c920 left right h h4)
  have u18 := forceTrue (fun h => c676 left right h0 h u4)
  have u19 := forceFalse (fun h => c662 left right h0 h u9)
  have u20 := forceFalse (fun h => c4 left right h4 h u18)
  have u21 := forceTrue (fun h => c718 left right u18 h u2)
  have u22 := forceFalse (fun h => c91 left right h u20 u17)
  have u23 := forceTrue (fun h => c300 left right u13 u21 h)
  have u24 := forceFalse (fun h => c935 left right h u20 u19 u15 u3 h4)
  have u25 := forceTrue (fun h => c464 left right u14 h u24)
  have u26 := forceTrue (fun h => c437 left right u23 h u24)
  have u27 := forceTrue (fun h => c472 left right u25 h u16)
  have u28 := forceTrue (fun h => c475 left right u27 u10 h)
  have u29 := forceTrue (fun h => c936 left right h u28 u25 u22 u19 u12 h3 h4)
  have u30 := forceFalse (fun h => c18 left right h4 u29 h)
  have u31 := forceTrue (fun h => c619 left right u29 h u20)
  have u32 := forceFalse (fun h => c452 left right u26 h u30)
  have u33 := forceFalse (fun h => c290 left right u31 h u12)
  have u34 := forceTrue (fun h => c664 left right h0 u32 h)
  exact c494 left right u34 u33 h2

private theorem c938 : before m (8, 13) = false → before m (7, 13) = true → before m (4, 11) = false → before m (2, 18) = false → before m (2, 13) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c725 left right h4 h h0)
  have u1 := forceTrue (fun h => c437 left right h1 h h0)
  have u2 := forceTrue (fun h => c732 left right u0 h h2)
  exact c453 left right u1 u2 h3

private theorem c939 : before m (13, 18) = false → before m (12, 18) = false → before m (11, 16) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c929 left right h h3)
  have u1 := forceFalse (fun h => c933 left right h h1 h2 h3)
  have u2 := forceFalse (fun h => c383 left right h u0 u1)
  have u3 := forceFalse (fun h => c366 left right h u2 h1)
  have u4 := forceFalse (fun h => c12 left right h3 h u3)
  have u5 := forceTrue (fun h => c25 left right h3 h u3)
  have u6 := forceTrue (fun h => c248 left right h2 h h1)
  have u7 := forceFalse (fun h => c920 left right h h3)
  have u8 := forceTrue (fun h => c34 left right h3 h u7)
  have u9 := forceTrue (fun h => c33 left right h3 h u7)
  have u10 := forceTrue (fun h => c29 left right h3 h u7)
  have u11 := forceTrue (fun h => c28 left right h3 h h0)
  have u12 := forceTrue (fun h => c32 left right h3 h h0)
  have u13 := forceFalse (fun h => c937 left right h h0 h1 h2 h3)
  have u14 := forceFalse (fun h => c6 left right h3 h u13)
  have u15 := forceFalse (fun h => c226 left right h u10 u13)
  have u16 := forceFalse (fun h => c540 left right h u10 u13)
  have u17 := forceFalse (fun h => c92 left right h u8 u14)
  have u18 := forceTrue (fun h => c272 left right u6 h u15)
  have u19 := forceFalse (fun h => c265 left right u6 h u16)
  have u20 := forceTrue (fun h => c300 left right u12 u18 h)
  have u21 := forceTrue (fun h => c938 left right h u20 u19 u13 u11)
  have u22 := forceTrue (fun h => c284 left right u9 u21 h)
  have u23 := forceTrue (fun h => c935 left right u21 u17 h u4 u2 h3)
  have u24 := forceTrue (fun h => c379 left right u22 u4 h)
  have u25 := forceTrue (fun h => c739 left right u5 u23 h)
  exact c145 left right u24 u21 u25

private theorem c940 : before m (12, 18) = false → before m (11, 16) = true → before m (17, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c929 left right h h2)
  have u1 := forceFalse (fun h => c920 left right h h2)
  have u2 := forceTrue (fun h => c29 left right h2 h u1)
  have u3 := forceFalse (fun h => c933 left right h h0 h1 h2)
  have u4 := forceFalse (fun h => c383 left right h u0 u3)
  have u5 := forceFalse (fun h => c366 left right h u4 h0)
  have u6 := forceTrue (fun h => c939 left right h h0 h1 h2)
  have u7 := forceTrue (fun h => c132 left right u6 u2 h)
  have u8 := forceTrue (fun h => c127 left right u6 h1 h)
  have u9 := forceTrue (fun h => c669 left right u7 h u5)
  have u10 := forceTrue (fun h => c230 left right u8 h h0)
  exact c8 left right h2 u10 u9

private theorem c941 : before m (12, 18) = true → before m (17, 18) = true → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c929 left right h h1)
  have u1 := forceTrue (fun h => c924 left right h h1)
  have u2 := forceFalse (fun h => c920 left right h h1)
  have u3 := forceTrue (fun h => c29 left right h1 h u2)
  have u4 := forceFalse (fun h => c159 left right h0 h u2)
  have u5 := forceFalse (fun h => c162 left right h0 h u2)
  have u6 := forceFalse (fun h => c170 left right h0 h u2)
  have u7 := forceFalse (fun h => c172 left right h0 h u2)
  have u8 := forceTrue (fun h => c166 left right h0 u3 h)
  have u9 := forceTrue (fun h => c705 left right u3 u6 h)
  have u10 := forceFalse (fun h => c631 left right u1 h u6)
  have u11 := forceFalse (fun h => c636 left right u1 h u6)
  have u12 := forceFalse (fun h => c634 left right u1 h u6)
  have u13 := forceFalse (fun h => c638 left right u1 h u7)
  have u14 := forceTrue (fun h => c672 left right u8 u6 h)
  have u15 := forceTrue (fun h => c191 left right u9 u1 h)
  have u16 := forceTrue (fun h => c641 left right u1 u10 h)
  have u17 := forceTrue (fun h => c640 left right u1 u12 h)
  have u18 := forceTrue (fun h => c365 left right u14 h u2)
  have u19 := forceFalse (fun h => c263 left right u16 h u0)
  have u20 := forceFalse (fun h => c439 left right u17 h u4)
  have u21 := forceFalse (fun h => c440 left right u17 h u5)
  have u22 := forceTrue (fun h => c393 left right u18 u19 h)
  have u23 := forceFalse (fun h => c764 left right h u13 u20)
  have u24 := forceFalse (fun h => c351 left right h u11 u21)
  have u25 := forceFalse (fun h => c603 left right u15 h u23)
  have u26 := forceFalse (fun h => c106 left right h u22 u24)
  have u27 := forceFalse (fun h => c206 left right h u16 u25)
  exact c203 left right u9 u27 u26

private theorem c942 : before m (12, 15) = false → before m (17, 18) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c941 left right h h1)
  have u1 := forceTrue (fun h => c27 left right h1 h u0)
  have u2 := forceFalse (fun h => c940 left right u0 h h1)
  have u3 := forceFalse (fun h => c920 left right h h1)
  have u4 := forceTrue (fun h => c33 left right h1 h u3)
  have u5 := forceFalse (fun h => c1 left right h1 h u3)
  have u6 := forceTrue (fun h => c848 left right h u2 u5)
  have u7 := forceTrue (fun h => c283 left right u4 u6 h)
  have u8 := forceTrue (fun h => c330 left right u7 h u2)
  have u9 := forceTrue (fun h => c11 left right h1 u8 h)
  have u10 := forceTrue (fun h => c309 left right u9 u1 h)
  have u11 := forceTrue (fun h => c29 left right h1 h u3)
  have u12 := forceTrue (fun h => c708 left right u11 h u2)
  have u13 := forceFalse (fun h => c4 left right h1 h u12)
  have u14 := forceFalse (fun h => c91 left right h u13 u3)
  have u15 := forceTrue (fun h => c823 left right h u2 u5)
  have u16 := forceTrue (fun h => c706 left right u11 h u2)
  have u17 := forceTrue (fun h => c720 left right u16 u15 h)
  have u18 := forceTrue (fun h => c23 left right h1 u17 h)
  have u19 := forceTrue (fun h => c763 left right u18 h u14)
  have u20 := forceTrue (fun h => c781 left right u19 h u5)
  have u21 := forceFalse (fun h => c142 left right u20 h u2)
  have u22 := forceTrue (fun h => c670 left right u10 h u21)
  have u23 := forceTrue (fun h => c924 left right h h1)
  have u24 := forceTrue (fun h => c317 left right u9 h u14)
  have u25 := forceTrue (fun h => c319 left right u24 u23 h)
  have u26 := forceFalse (fun h => c18 left right h1 u25 h)
  have u27 := forceTrue (fun h => c711 left right u11 h u2)
  have u28 := forceTrue (fun h => c527 left right u27 h u13)
  have u29 := forceTrue (fun h => c287 left right u4 h u2)
  have u30 := forceTrue (fun h => c929 left right h h1)
  have u31 := forceFalse (fun h => c383 left right h u30 h0)
  have u32 := forceTrue (fun h => c718 left right u12 h h0)
  have u33 := forceFalse (fun h => c416 left right h u31 u14)
  have u34 := forceFalse (fun h => c366 left right h u31 u0)
  have u35 := forceTrue (fun h => c509 left right u28 h u31)
  have u36 := forceTrue (fun h => c335 left right u8 u32 h)
  have u37 := forceFalse (fun h => c301 left right u29 u35 h)
  have u38 := forceTrue (fun h => c302 left right u29 u35 h)
  have u39 := forceFalse (fun h => c433 left right u36 h u26)
  have u40 := forceTrue (fun h => c663 left right u10 u37 h)
  have u41 := forceTrue (fun h => c731 left right u22 u37 h)
  have u42 := forceTrue (fun h => c538 left right u38 u19 h)
  have u43 := forceFalse (fun h => c545 left right u40 h u34)
  have u44 := forceTrue (fun h => c579 left right u41 h u33)
  have u45 := forceFalse (fun h => c804 left right h u43 u39)
  exact c594 left right u44 u42 u45

private theorem c943 : before m (16, 18) = false → before m (17, 18) = true → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c29 left right h1 h h0)
  have u1 := forceFalse (fun h => c1 left right h1 h h0)
  have u2 := forceTrue (fun h => c33 left right h1 h h0)
  have u3 := forceTrue (fun h => c929 left right h h1)
  have u4 := forceFalse (fun h => c941 left right h h1)
  have u5 := forceTrue (fun h => c27 left right h1 h u4)
  have u6 := forceFalse (fun h => c940 left right u4 h h1)
  have u7 := forceTrue (fun h => c823 left right h u6 u1)
  have u8 := forceTrue (fun h => c848 left right h u6 u1)
  have u9 := forceTrue (fun h => c708 left right u0 h u6)
  have u10 := forceTrue (fun h => c706 left right u0 h u6)
  have u11 := forceTrue (fun h => c283 left right u2 u8 h)
  have u12 := forceFalse (fun h => c4 left right h1 h u9)
  have u13 := forceTrue (fun h => c720 left right u10 u7 h)
  have u14 := forceTrue (fun h => c329 left right u11 h u6)
  have u15 := forceTrue (fun h => c330 left right u11 h u6)
  have u16 := forceFalse (fun h => c91 left right h u12 h0)
  have u17 := forceTrue (fun h => c23 left right h1 u13 h)
  have u18 := forceFalse (fun h => c185 left right h u14 u1)
  have u19 := forceTrue (fun h => c11 left right h1 u15 h)
  have u20 := forceTrue (fun h => c763 left right u17 h u16)
  have u21 := forceTrue (fun h => c309 left right u19 u5 h)
  have u22 := forceFalse (fun h => c218 left right h u20 u18)
  have u23 := forceTrue (fun h => c673 left right u21 h u4)
  have u24 := forceTrue (fun h => c942 left right h h1)
  have u25 := forceFalse (fun h => c126 left right h u24 u4)
  have u26 := forceTrue (fun h => c756 left right u17 h u25)
  have u27 := forceFalse (fun h => c310 left right u19 h u25)
  have u28 := forceTrue (fun h => c658 left right u3 u26 h)
  have u29 := forceTrue (fun h => c724 left right u23 u27 h)
  exact c405 left right u29 u28 u22

private theorem c944 : before m (17, 18) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c920 left right h h0)
  exact c943 left right u0 h0

private theorem c945 : before m (12, 15) = true → before m (12, 18) = false → before m (2, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c687 left right h2 h u0)
  have u2 := forceTrue (fun h => c214 left right h0 h h1)
  have u3 := forceTrue (fun h => c103 left right u1 h0 h)
  have u4 := forceTrue (fun h => c661 left right h2 u2 h)
  exact c197 left right u3 u4 h1

private theorem c946 : before m (12, 17) = true → before m (12, 18) = false → before m (2, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c678 left right h2 h h1)
  have u2 := forceFalse (fun h => c945 left right h h1 h2)
  have u3 := forceTrue (fun h => c717 left right u1 h u2)
  have u4 := forceTrue (fun h => c686 left right h2 h u0)
  have u5 := forceTrue (fun h => c718 left right u1 h u2)
  have u6 := forceTrue (fun h => c275 left right u4 u5 h)
  have u7 := forceTrue (fun h => c424 left right u6 u3 h)
  have u8 := forceTrue (fun h => c683 left right h2 h h1)
  have u9 := forceFalse (fun h => c51 left right h u8 u0)
  have u10 := forceFalse (fun h => c187 left right h0 h h1)
  have u11 := forceFalse (fun h => c197 left right h0 h h1)
  have u12 := forceFalse (fun h => c79 left right h h0 h1)
  have u13 := forceTrue (fun h => c668 left right h2 h u10)
  have u14 := forceFalse (fun h => c661 left right h2 h u11)
  have u15 := forceFalse (fun h => c660 left right h2 h u11)
  have u16 := forceFalse (fun h => c359 left right h u13 u9)
  have u17 := forceTrue (fun h => c633 left right u3 u13 h)
  have u18 := forceFalse (fun h => c385 left right h u13 u14)
  have u19 := forceFalse (fun h => c604 left right u7 h u15)
  have u20 := forceFalse (fun h => c427 left right u6 h u15)
  have u21 := forceFalse (fun h => c184 left right h0 h u15)
  have u22 := forceTrue (fun h => c669 left right h2 h u16)
  have u23 := forceTrue (fun h => c277 left right u4 u17 h)
  have u24 := forceTrue (fun h => c822 left right u19 h h1)
  have u25 := forceTrue (fun h => c201 left right h0 u20 h)
  have u26 := forceTrue (fun h => c647 left right u3 h u21)
  have u27 := forceFalse (fun h => c181 left right h0 u23 h)
  have u28 := forceTrue (fun h => c267 left right u24 u22 h)
  have u29 := forceTrue (fun h => c375 left right u25 u15 h)
  have u30 := forceTrue (fun h => c651 left right u26 h u27)
  have u31 := forceTrue (fun h => c467 left right u28 h u21)
  have u32 := forceFalse (fun h => c291 left right h u29 u18)
  have u33 := forceTrue (fun h => c470 left right u31 u30 h)
  exact c305 left right u33 u32 u12

private theorem c947 : before m (8, 13) = true → before m (11, 14) = true → before m (12, 18) = false → before m (2, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c686 left right h3 h u0)
  have u2 := forceFalse (fun h => c946 left right h h2 h3)
  have u3 := forceTrue (fun h => c281 left right u1 h u2)
  have u4 := forceTrue (fun h => c678 left right h3 h h2)
  have u5 := forceFalse (fun h => c945 left right h h2 h3)
  have u6 := forceTrue (fun h => c717 left right u4 h u5)
  have u7 := forceTrue (fun h => c687 left right h3 h u0)
  have u8 := forceTrue (fun h => c683 left right h3 h h2)
  have u9 := forceTrue (fun h => c108 left right u7 u8 h)
  have u10 := forceFalse (fun h => c51 left right h u8 u0)
  have u11 := forceTrue (fun h => c255 left right h1 h0 h)
  have u12 := forceTrue (fun h => c291 left right u3 h0 h)
  have u13 := forceFalse (fun h => c121 left right u9 u11 h)
  have u14 := forceFalse (fun h => c383 left right u12 h u5)
  have u15 := forceTrue (fun h => c387 left right u12 h u5)
  have u16 := forceTrue (fun h => c667 left right h3 u13 h)
  have u17 := forceTrue (fun h => c668 left right h3 u13 h)
  have u18 := forceFalse (fun h => c536 left right h u6 u14)
  have u19 := forceTrue (fun h => c548 left right u16 h u10)
  have u20 := forceTrue (fun h => c488 left right u17 h u0)
  have u21 := forceTrue (fun h => c494 left right u17 h h2)
  have u22 := forceTrue (fun h => c532 left right u20 u18 h)
  have u23 := forceTrue (fun h => c254 left right h1 u21 h)
  have u24 := forceTrue (fun h => c410 left right u15 u22 h)
  have u25 := forceFalse (fun h => c105 left right u7 u23 h)
  have u26 := forceTrue (fun h => c258 left right h1 u24 h)
  have u27 := forceFalse (fun h => c586 left right u19 h u25)
  exact c481 left right u26 h3 u27

private theorem c948 : before m (1, 17) = false → before m (12, 18) = false → before m (2, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c687 left right h2 h u0)
  have u2 := forceFalse (fun h => c946 left right h h1 h2)
  have u3 := forceFalse (fun h => c102 left right u1 h u2)
  have u4 := forceTrue (fun h => c686 left right h2 h u0)
  have u5 := forceTrue (fun h => c280 left right u4 h u2)
  have u6 := forceTrue (fun h => c678 left right h2 h h1)
  have u7 := forceFalse (fun h => c945 left right h h1 h2)
  have u8 := forceTrue (fun h => c717 left right u6 h u7)
  have u9 := forceTrue (fun h => c718 left right u6 h u7)
  have u10 := forceTrue (fun h => c275 left right u4 u9 h)
  have u11 := forceTrue (fun h => c424 left right u10 u8 h)
  have u12 := forceTrue (fun h => c683 left right h2 h h1)
  have u13 := forceFalse (fun h => c51 left right h u12 u0)
  have u14 := forceTrue (fun h => c673 left right h2 h h1)
  have u15 := forceFalse (fun h => c604 left right u11 h h0)
  have u16 := forceFalse (fun h => c606 left right u11 h h0)
  have u17 := forceTrue (fun h => c824 left right u15 h u13)
  have u18 := forceTrue (fun h => c819 left right u16 h u2)
  have u19 := forceTrue (fun h => c249 left right u17 h u3)
  have u20 := forceFalse (fun h => c947 left right h u19 h1 h2)
  have u21 := forceTrue (fun h => c724 left right u14 h u20)
  have u22 := forceFalse (fun h => c105 left right u1 h u21)
  have u23 := forceFalse (fun h => c295 left right u5 h u22)
  have u24 := forceFalse (fun h => c503 left right h u23 u2)
  have u25 := forceTrue (fun h => c467 left right u18 h u23)
  have u26 := forceTrue (fun h => c609 left right u11 h u24)
  exact c257 left right u19 u25 u26

private theorem c949 : before m (12, 18) = false → before m (2, 18) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c687 left right h1 h u0)
  have u2 := forceTrue (fun h => c686 left right h1 h u0)
  have u3 := forceTrue (fun h => c685 left right h1 h u0)
  have u4 := forceTrue (fun h => c683 left right h1 h h0)
  have u5 := forceTrue (fun h => c673 left right h1 h h0)
  have u6 := forceTrue (fun h => c678 left right h1 h h0)
  have u7 := forceTrue (fun h => c108 left right u1 u4 h)
  have u8 := forceFalse (fun h => c945 left right h h0 h1)
  have u9 := forceFalse (fun h => c946 left right h h0 h1)
  have u10 := forceTrue (fun h => c456 left right u3 h u9)
  have u11 := forceTrue (fun h => c280 left right u2 h u9)
  have u12 := forceTrue (fun h => c948 left right h h0 h1)
  have u13 := forceTrue (fun h => c660 left right h1 u12 h)
  have u14 := forceTrue (fun h => c779 left right u12 h u9)
  have u15 := forceTrue (fun h => c757 left right u13 h u0)
  have u16 := forceTrue (fun h => c455 left right u3 u15 h)
  have u17 := forceFalse (fun h => c70 left right h u4 u16)
  have u18 := forceTrue (fun h => c780 left right u12 h u17)
  have u19 := forceTrue (fun h => c781 left right u12 h u17)
  have u20 := forceTrue (fun h => c324 left right u18 u14 h)
  have u21 := forceTrue (fun h => c295 left right u11 u20 h)
  have u22 := forceFalse (fun h => c104 left right u1 u21 h)
  have u23 := forceFalse (fun h => c105 left right u1 u21 h)
  have u24 := forceTrue (fun h => c461 left right u10 u22 h)
  have u25 := forceTrue (fun h => c724 left right u5 u23 h)
  have u26 := forceTrue (fun h => c714 left right u6 u23 h)
  have u27 := forceFalse (fun h => c121 left right u7 u24 h)
  have u28 := forceFalse (fun h => c145 left right u19 u25 h)
  have u29 := forceTrue (fun h => c146 left right u19 u25 h)
  have u30 := forceFalse (fun h => c383 left right u26 h u8)
  have u31 := forceTrue (fun h => c700 left right u4 u27 h)
  have u32 := forceFalse (fun h => c563 left right u31 h u28)
  have u33 := forceTrue (fun h => c417 left right u29 u32 h)
  have u34 := forceFalse (fun h => c656 left right h u30 u22)
  have u35 := forceTrue (fun h => c809 left right u15 u32 h)
  exact c585 left right u33 u35 u34

private theorem c950 : before m (12, 17) = false → before m (1, 17) = true → before m (2, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c949 left right h h2)
  have u2 := forceFalse (fun h => c171 left right u1 h u0)
  have u3 := forceTrue (fun h => c687 left right h2 h u0)
  have u4 := forceFalse (fun h => c103 left right u3 h h0)
  have u5 := forceTrue (fun h => c776 left right h1 h h0)
  exact c785 left right u5 u2 u4

private theorem c951 : before m (12, 15) = false → before m (6, 12) = false → before m (1, 10) = true → before m (4, 18) = true → before m (9, 18) = true → before m (9, 12) = true → before m (8, 13) = true → before m (12, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c171 left right h7 h u0)
  have u2 := forceFalse (fun h => c345 left right h5 h u1)
  have u3 := forceTrue (fun h => c314 left right h4 h u0)
  have u4 := forceFalse (fun h => c120 left right h u3 u2)
  have u5 := forceTrue (fun h => c155 left right h7 h5 h)
  have u6 := forceTrue (fun h => c175 left right h7 h0 h)
  have u7 := forceTrue (fun h => c176 left right h7 h0 h)
  have u8 := forceFalse (fun h => c785 left right h u1 h0)
  have u9 := forceFalse (fun h => c129 left right u6 h u0)
  have u10 := forceFalse (fun h => c36 left right u5 u7 h)
  have u11 := forceFalse (fun h => c783 left right h u8 u4)
  have u12 := forceTrue (fun h => c407 left right h6 h u9)
  have u13 := forceFalse (fun h => c331 left right h u10 u4)
  have u14 := forceFalse (fun h => c622 left right h h2 u11)
  have u15 := forceTrue (fun h => c413 left right u12 h3 h)
  have u16 := forceTrue (fun h => c346 left right h5 h u13)
  have u17 := forceFalse (fun h => c919 left right h u14 h4)
  have u18 := forceFalse (fun h => c917 left right h5 h1 h u15)
  exact c790 left right u16 u18 u17

private theorem c952 : before m (9, 12) = true → before m (8, 13) = true → before m (2, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c949 left right h h2)
  have u2 := forceFalse (fun h => c171 left right u1 h u0)
  have u3 := forceTrue (fun h => c671 left right h2 u2 h)
  have u4 := forceTrue (fun h => c601 left right u3 h u0)
  have u5 := forceTrue (fun h => c685 left right h2 h u0)
  have u6 := forceTrue (fun h => c153 left right u1 h0 h)
  have u7 := forceTrue (fun h => c155 left right u1 h0 h)
  have u8 := forceTrue (fun h => c154 left right u1 h0 h)
  have u9 := forceFalse (fun h => c345 left right h0 h u2)
  have u10 := forceTrue (fun h => c757 left right u6 h u0)
  have u11 := forceTrue (fun h => c487 left right u8 h u0)
  have u12 := forceTrue (fun h => c488 left right u8 h u0)
  have u13 := forceTrue (fun h => c681 left right h2 u9 h)
  have u14 := forceTrue (fun h => c684 left right h2 u9 h)
  have u15 := forceTrue (fun h => c680 left right h2 u9 h)
  have u16 := forceTrue (fun h => c606 left right u4 u10 h)
  have u17 := forceTrue (fun h => c455 left right u5 u10 h)
  have u18 := forceTrue (fun h => c531 left right u12 u16 h)
  have u19 := forceTrue (fun h => c314 left right u13 h u0)
  have u20 := forceTrue (fun h => c338 left right u19 u17 h)
  have u21 := forceTrue (fun h => c950 left right h u16 h2)
  have u22 := forceFalse (fun h => c186 left right u21 h u11)
  have u23 := forceFalse (fun h => c343 left right h0 h u22)
  have u24 := forceFalse (fun h => c86 left right u14 h u23)
  have u25 := forceFalse (fun h => c715 left right h u2 u24)
  have u26 := forceTrue (fun h => c951 left right h u22 u18 u15 u13 h0 h1 u1)
  have u27 := forceFalse (fun h => c212 left right u26 h u25)
  have u28 := forceTrue (fun h => c208 left right u26 u19 h)
  have u29 := forceFalse (fun h => c210 left right u26 h u24)
  have u30 := forceFalse (fun h => c36 left right u7 h u28)
  have u31 := forceFalse (fun h => c627 left right h u27 u29)
  have u32 := forceFalse (fun h => c82 left right u14 h u30)
  have u33 := forceTrue (fun h => c788 left right u20 h u31)
  have u34 := forceTrue (fun h => c550 left right u15 h u32)
  have u35 := forceTrue (fun h => c790 left right u33 h u27)
  exact c917 left right h0 u22 u35 u34

private theorem c953 : before m (2, 16) = false → before m (12, 15) = true → before m (9, 12) = false → before m (2, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c949 left right h h3)
  have u2 := forceFalse (fun h => c171 left right u1 h u0)
  have u3 := forceTrue (fun h => c671 left right h3 u2 h)
  have u4 := forceTrue (fun h => c601 left right u3 h u0)
  have u5 := forceTrue (fun h => c681 left right h3 h0 h)
  have u6 := forceTrue (fun h => c684 left right h3 h0 h)
  have u7 := forceFalse (fun h => c311 left right u5 h u0)
  have u8 := forceTrue (fun h => c314 left right u5 h u0)
  have u9 := forceTrue (fun h => c339 left right u8 h2 h)
  have u10 := forceTrue (fun h => c207 left right h1 u9 h)
  have u11 := forceFalse (fun h => c84 left right u6 u10 h)
  have u12 := forceFalse (fun h => c83 left right u6 u10 h)
  have u13 := forceFalse (fun h => c647 left right h u11 h2)
  have u14 := forceTrue (fun h => c665 left right h3 h u12)
  have u15 := forceTrue (fun h => c610 left right u4 u13 h)
  have u16 := forceFalse (fun h => c304 left right h u4 u13)
  have u17 := forceFalse (fun h => c586 left right h u14 u7)
  have u18 := forceTrue (fun h => c560 left right u15 h u16)
  exact c583 left right u18 u17 u12

private theorem c954 : before m (2, 16) = true → before m (1, 6) = true → before m (9, 12) = false → before m (2, 18) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c949 left right h h3)
  have u2 := forceFalse (fun h => c171 left right u1 h u0)
  have u3 := forceTrue (fun h => c671 left right h3 u2 h)
  have u4 := forceTrue (fun h => c601 left right u3 h u0)
  have u5 := forceTrue (fun h => c672 left right h3 u2 h)
  have u6 := forceFalse (fun h => c51 left right h h0 u0)
  have u7 := forceTrue (fun h => c704 left right h0 u2 h)
  have u8 := forceFalse (fun h => c172 left right u1 h u6)
  have u9 := forceFalse (fun h => c564 left right u7 h u8)
  have u10 := forceFalse (fun h => c638 left right h h1 u8)
  have u11 := forceTrue (fun h => c809 left right h1 u9 h)
  have u12 := forceTrue (fun h => c818 left right u9 h h2)
  have u13 := forceFalse (fun h => c353 left right u5 h u10)
  have u14 := forceTrue (fun h => c614 left right u4 u10 h)
  have u15 := forceFalse (fun h => c592 left right h u11 u13)
  have u16 := forceTrue (fun h => c152 left right u1 u14 h)
  have u17 := forceTrue (fun h => c590 left right u12 u15 h)
  exact c307 left right u16 u17 u0

private theorem c955 : before m (1, 6) = true → before m (8, 13) = true → before m (2, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c952 left right h h1 h2)
  have u2 := forceTrue (fun h => c949 left right h h2)
  have u3 := forceFalse (fun h => c171 left right u2 h u0)
  have u4 := forceTrue (fun h => c685 left right h2 h u0)
  have u5 := forceTrue (fun h => c455 left right u4 h0 h)
  have u6 := forceFalse (fun h => c954 left right h h0 u1 h2)
  have u7 := forceTrue (fun h => c681 left right h2 u6 h)
  have u8 := forceTrue (fun h => c680 left right h2 u6 h)
  have u9 := forceFalse (fun h => c953 left right u6 h u1 h2)
  have u10 := forceFalse (fun h => c311 left right u7 h u0)
  have u11 := forceTrue (fun h => c314 left right u7 h u0)
  have u12 := forceTrue (fun h => c175 left right u2 u9 h)
  have u13 := forceFalse (fun h => c785 left right h u3 u9)
  have u14 := forceFalse (fun h => c120 left right h u11 u6)
  have u15 := forceTrue (fun h => c340 left right u11 u1 h)
  have u16 := forceTrue (fun h => c338 left right u11 u5 h)
  have u17 := forceFalse (fun h => c129 left right u12 h u0)
  have u18 := forceFalse (fun h => c130 left right u12 h u0)
  have u19 := forceFalse (fun h => c783 left right h u13 u14)
  have u20 := forceTrue (fun h => c407 left right h1 h u17)
  have u21 := forceFalse (fun h => c396 left right h1 h u18)
  have u22 := forceFalse (fun h => c246 left right h u16 u19)
  have u23 := forceTrue (fun h => c413 left right u20 u8 h)
  have u24 := forceTrue (fun h => c581 left right u23 h u21)
  have u25 := forceFalse (fun h => c151 left right u2 h u22)
  have u26 := forceFalse (fun h => c586 left right u24 h u10)
  have u27 := forceFalse (fun h => c256 left right u15 h u25)
  have u28 := forceTrue (fun h => c665 left right h2 u26 h)
  have u29 := forceFalse (fun h => c438 left right h u27 u17)
  exact c395 left right h1 u28 u29

private theorem c956 : before m (10, 13) = false → before m (8, 13) = true → before m (2, 18) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c949 left right h h2)
  have u2 := forceFalse (fun h => c955 left right h h1 h2)
  have u3 := forceFalse (fun h => c757 left right h u2 u0)
  have u4 := forceFalse (fun h => c161 left right u1 h u3)
  have u5 := forceFalse (fun h => c171 left right u1 h u0)
  have u6 := forceTrue (fun h => c671 left right h2 u5 h)
  have u7 := forceTrue (fun h => c601 left right u6 h u0)
  have u8 := forceFalse (fun h => c516 left right h u4 h0)
  have u9 := forceFalse (fun h => c397 left right h1 h u8)
  have u10 := forceTrue (fun h => c827 left right h u9 h0)
  have u11 := forceFalse (fun h => c500 left right h u9 h0)
  have u12 := forceFalse (fun h => c636 left right h u10 u5)
  exact c611 left right u7 u12 u11

private theorem c957 : before m (8, 13) = true → before m (2, 18) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c949 left right h h1)
  have u2 := forceFalse (fun h => c171 left right u1 h u0)
  have u3 := forceTrue (fun h => c671 left right h1 u2 h)
  have u4 := forceTrue (fun h => c601 left right u3 h u0)
  have u5 := forceTrue (fun h => c672 left right h1 u2 h)
  have u6 := forceFalse (fun h => c952 left right h h0 h1)
  have u7 := forceFalse (fun h => c955 left right h h0 h1)
  have u8 := forceFalse (fun h => c757 left right h u7 u0)
  have u9 := forceFalse (fun h => c661 left right h1 h u8)
  have u10 := forceFalse (fun h => c660 left right h1 h u8)
  have u11 := forceFalse (fun h => c662 left right h1 h u8)
  have u12 := forceFalse (fun h => c604 left right u4 h u10)
  have u13 := forceTrue (fun h => c818 left right u11 h u6)
  have u14 := forceTrue (fun h => c956 left right h h0 h1)
  have u15 := forceFalse (fun h => c129 left right h u14 u0)
  have u16 := forceTrue (fun h => c175 left right u1 h u15)
  have u17 := forceTrue (fun h => c953 left right h u16 u6 h1)
  have u18 := forceFalse (fun h => c206 left right u16 h u9)
  have u19 := forceFalse (fun h => c51 left right h u17 u0)
  have u20 := forceFalse (fun h => c359 left right u5 h u19)
  have u21 := forceTrue (fun h => c668 left right h1 u20 h)
  have u22 := forceTrue (fun h => c830 left right u20 h u18)
  have u23 := forceTrue (fun h => c488 left right u21 h u0)
  have u24 := forceFalse (fun h => c412 left right u22 h u12)
  have u25 := forceTrue (fun h => c532 left right u23 u24 h)
  have u26 := forceTrue (fun h => c410 left right u22 u25 h)
  have u27 := forceTrue (fun h => c471 left right u26 h1 h)
  have u28 := forceFalse (fun h => c631 left right h u27 u2)
  have u29 := forceTrue (fun h => c614 left right u4 u28 h)
  have u30 := forceTrue (fun h => c152 left right u1 u29 h)
  have u31 := forceFalse (fun h => c311 left right u30 h u0)
  have u32 := forceTrue (fun h => c314 left right u30 h u0)
  have u33 := forceFalse (fun h => c586 left right u13 h u31)
  have u34 := forceTrue (fun h => c340 left right u32 u6 h)
  have u35 := forceFalse (fun h => c481 left right h h1 u33)
  exact c258 left right u34 u26 u35

private theorem c959 : before m (12, 15) = true → before m (2, 18) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c949 left right h h1)
  have u2 := forceFalse (fun h => c171 left right u1 h u0)
  have u3 := forceTrue (fun h => c672 left right h1 u2 h)
  have u4 := forceFalse (fun h => c957 left right h h1)
  have u5 := forceTrue (fun h => c364 left right u3 u4 h)
  have u6 := forceFalse (fun h => c51 left right u5 h u0)
  have u7 := forceTrue (fun h => c681 left right h1 u6 h)
  have u8 := forceTrue (fun h => c314 left right u7 h u0)
  have u9 := forceFalse (fun h => c307 left right u7 h u0)
  have u10 := forceTrue (fun h => c680 left right h1 u6 h)
  have u11 := forceTrue (fun h => c684 left right h1 u6 h)
  have u12 := forceTrue (fun h => c687 left right h1 h u0)
  have u13 := forceTrue (fun h => c103 left right u12 h0 h)
  have u14 := forceTrue (fun h => c953 left right u6 h0 h h1)
  have u15 := forceTrue (fun h => c208 left right h0 u8 h)
  have u16 := forceTrue (fun h => c184 left right u13 u14 h)
  have u17 := forceTrue (fun h => c154 left right u1 u14 h)
  have u18 := forceFalse (fun h => c36 left right u5 h u15)
  have u19 := forceTrue (fun h => c764 left right u16 h u9)
  have u20 := forceTrue (fun h => c487 left right u17 h u0)
  have u21 := forceFalse (fun h => c88 left right u11 h u18)
  have u22 := forceFalse (fun h => c82 left right u11 h u18)
  have u23 := forceFalse (fun h => c186 left right u13 h u20)
  have u24 := forceFalse (fun h => c354 left right u3 h u21)
  have u25 := forceTrue (fun h => c550 left right u10 h u22)
  have u26 := forceFalse (fun h => c343 left right u14 h u23)
  have u27 := forceFalse (fun h => c917 left right u14 u23 h u25)
  have u28 := forceFalse (fun h => c656 left right h u24 u9)
  have u29 := forceTrue (fun h => c581 left right u25 h u26)
  have u30 := forceTrue (fun h => c809 left right u19 u27 h)
  exact c585 left right u29 u30 u28

private theorem c960 : before m (2, 18) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c686 left right h0 h u0)
  have u2 := forceTrue (fun h => c949 left right h h0)
  have u3 := forceFalse (fun h => c171 left right u2 h u0)
  have u4 := forceTrue (fun h => c671 left right h0 u3 h)
  have u5 := forceTrue (fun h => c672 left right h0 u3 h)
  have u6 := forceTrue (fun h => c601 left right u4 h u0)
  have u7 := forceFalse (fun h => c957 left right h h0)
  have u8 := forceTrue (fun h => c364 left right u5 u7 h)
  have u9 := forceFalse (fun h => c51 left right u8 h u0)
  have u10 := forceFalse (fun h => c43 left right u8 h u0)
  have u11 := forceTrue (fun h => c681 left right h0 u9 h)
  have u12 := forceTrue (fun h => c682 left right h0 u9 h)
  have u13 := forceTrue (fun h => c680 left right h0 u9 h)
  have u14 := forceTrue (fun h => c314 left right u11 h u0)
  have u15 := forceFalse (fun h => c120 left right h u14 u9)
  have u16 := forceFalse (fun h => c959 left right h h0)
  have u17 := forceTrue (fun h => c176 left right u2 u16 h)
  have u18 := forceFalse (fun h => c35 left right u8 u17 h)
  have u19 := forceFalse (fun h => c36 left right u8 u17 h)
  have u20 := forceFalse (fun h => c150 left right h u18 u15)
  have u21 := forceFalse (fun h => c331 left right h u19 u15)
  have u22 := forceTrue (fun h => c840 left right h u7 u20)
  have u23 := forceFalse (fun h => c418 left right h u7 u20)
  have u24 := forceTrue (fun h => c820 left right h u7 u20)
  have u25 := forceFalse (fun h => c241 left right h u14 u21)
  have u26 := forceFalse (fun h => c224 left right u12 h u25)
  have u27 := forceTrue (fun h => c362 left right u5 h u25)
  have u28 := forceTrue (fun h => c550 left right u13 h u25)
  have u29 := forceFalse (fun h => c919 left right h u26 u11)
  have u30 := forceFalse (fun h => c354 left right u5 h u26)
  have u31 := forceFalse (fun h => c342 left right h u27 u7)
  have u32 := forceTrue (fun h => c223 left right u12 u28 h)
  have u33 := forceTrue (fun h => c613 left right u6 u29 h)
  have u34 := forceTrue (fun h => c802 left right u24 h u30)
  have u35 := forceTrue (fun h => c341 left right u14 u31 h)
  have u36 := forceTrue (fun h => c594 left right u32 u34 h)
  have u37 := forceTrue (fun h => c376 left right u33 h u10)
  have u38 := forceFalse (fun h => c274 left right u1 u37 h)
  have u39 := forceFalse (fun h => c537 left right u22 h u38)
  have u40 := forceFalse (fun h => c481 left right h h0 u39)
  have u41 := forceTrue (fun h => c804 left right u36 h u39)
  have u42 := forceFalse (fun h => c258 left right u35 h u40)
  have u43 := forceFalse (fun h => c587 left right h u41 u23)
  exact c581 left right u28 u43 u42

private theorem c961 : before m (5, 8) = false → before m (7, 13) = false → before m (16, 18) = true → before m (11, 12) = false → before m (11, 16) = false → before m (16, 17) = true → before m (5, 13) = false → before m (1, 6) = false → before m (12, 13) = true → before m (10, 13) = false → before m (2, 17) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c76 left right h5 h0 h)
  have u2 := forceTrue (fun h => c220 left right h8 h0 h)
  have u3 := forceFalse (fun h => c370 left right u1 h h10)
  have u4 := forceFalse (fun h => c397 left right u2 h h6)
  have u5 := forceFalse (fun h => c395 left right u2 h h1)
  have u6 := forceFalse (fun h => c641 left right h u3 h3)
  have u7 := forceTrue (fun h => c827 left right h u4 h9)
  have u8 := forceFalse (fun h => c500 left right h u4 h9)
  have u9 := forceFalse (fun h => c576 left right h u7 u3)
  have u10 := forceFalse (fun h => c611 left right h u6 u8)
  have u11 := forceFalse (fun h => c550 left right h u9 h4)
  have u12 := forceFalse (fun h => c597 left right h u9 h4)
  have u13 := forceTrue (fun h => c826 left right h u10 u0)
  have u14 := forceTrue (fun h => c52 left right h2 h u11)
  have u15 := forceFalse (fun h => c805 left right h h7 u12)
  have u16 := forceTrue (fun h => c751 left right u13 h u5)
  exact c744 left right u16 u14 u15

private theorem c962 : before m (9, 14) = true → before m (14, 17) = true → before m (16, 17) = true → before m (5, 13) = false → before m (1, 6) = false → before m (12, 13) = true → before m (9, 12) = false → before m (1, 17) = false → before m (13, 18) = true → before m (12, 18) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c65 left right h2 h h7)
  have u3 := forceFalse (fun h => c129 left right h8 h u1)
  have u4 := forceFalse (fun h => c165 left right h9 h u0)
  have u5 := forceFalse (fun h => c166 left right h9 h u0)
  have u6 := forceFalse (fun h => c104 left right h1 h0 h)
  have u7 := forceTrue (fun h => c340 left right h0 h6 h)
  have u8 := forceFalse (fun h => c241 left right h h0 u2)
  have u9 := forceTrue (fun h => c136 left right h8 u6 h)
  have u10 := forceTrue (fun h => c261 left right u7 h u1)
  have u11 := forceFalse (fun h => c151 left right h9 h u8)
  have u12 := forceTrue (fun h => c313 left right u9 u5 h)
  have u13 := forceFalse (fun h => c235 left right u10 h h7)
  have u14 := forceFalse (fun h => c256 left right u7 h u11)
  have u15 := forceFalse (fun h => c438 left right h u14 u3)
  have u16 := forceTrue (fun h => c961 left right h u15 u12 u11 u8 h2 h3 h4 h5 u3 u4)
  have u17 := forceFalse (fun h => c412 left right h u16 u13)
  have u18 := forceFalse (fun h => c407 left right h u17 u3)
  have u19 := forceTrue (fun h => c219 left right h5 h u18)
  have u20 := forceFalse (fun h => c427 left right h u19 h7)
  have u21 := forceFalse (fun h => c556 left right h u19 h7)
  have u22 := forceFalse (fun h => c577 left right h u19 u13)
  have u23 := forceTrue (fun h => c112 left right h1 h u20)
  have u24 := forceTrue (fun h => c73 left right h2 h u21)
  have u25 := forceFalse (fun h => c597 left right h u22 u8)
  have u26 := forceTrue (fun h => c745 left right u23 h u25)
  exact c748 left right u26 u24 h4

private theorem c963 : before m (12, 18) = true → before m (12, 15) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c171 left right h0 h u1)
  have u3 := forceFalse (fun h => c158 left right h0 h u0)
  have u4 := forceFalse (fun h => c166 left right h0 h u0)
  have u5 := forceFalse (fun h => c165 left right h0 h u0)
  have u6 := forceFalse (fun h => c168 left right h0 h u0)
  have u7 := forceTrue (fun h => c175 left right h0 h1 h)
  have u8 := forceFalse (fun h => c785 left right h u2 h1)
  have u9 := forceFalse (fun h => c772 left right h u8 u5)
  have u10 := forceFalse (fun h => c129 left right u7 h u1)
  have u11 := forceFalse (fun h => c758 left right h u8 u0)
  have u12 := forceFalse (fun h => c153 left right h0 h u11)
  have u13 := forceFalse (fun h => c161 left right h0 h u11)
  have u14 := forceTrue (fun h => c173 left right h0 u11 h)
  have u15 := forceFalse (fun h => c133 left right u7 h u11)
  have u16 := forceFalse (fun h => c134 left right u7 h u11)
  have u17 := forceFalse (fun h => c516 left right h u13 u10)
  have u18 := forceTrue (fun h => c819 left right u15 u3 h)
  have u19 := forceTrue (fun h => c817 left right u16 u4 h)
  have u20 := forceTrue (fun h => c203 left right u18 h1 h)
  have u21 := forceFalse (fun h => c962 left right h u20 u19 u17 u15 u14 u12 u9 u7 h0)
  have u22 := forceFalse (fun h => c314 left right h u21 u1)
  have u23 := forceTrue (fun h => c135 left right u7 h u22)
  have u24 := forceFalse (fun h => c403 left right h u23 u6)
  have u25 := forceTrue (fun h => c219 left right u14 h u24)
  have u26 := forceFalse (fun h => c556 left right h u25 u9)
  have u27 := forceTrue (fun h => c73 left right u19 h u26)
  have u28 := forceFalse (fun h => c69 left right u19 h u26)
  have u29 := forceFalse (fun h => c748 left right h u27 u15)
  exact c736 left right u23 u29 u28

private theorem c964 : before m (2, 9) = true → before m (8, 13) = false → before m (2, 6) = false → before m (1, 4) = true → before m (2, 16) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c147 left right h h0 h4)
  have u1 := forceTrue (fun h => c736 left right h0 h2 h)
  have u2 := forceFalse (fun h => c418 left right h h1 u0)
  exact c587 left right u1 h3 u2

private theorem c965 : before m (5, 12) = false → before m (1, 15) = false → before m (5, 10) = true → before m (2, 7) = false → before m (8, 13) = false → before m (12, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c829 left right h3 h u0)
  have u2 := forceTrue (fun h => c422 left right u1 h2 h)
  have u3 := forceFalse (fun h => c440 left right h h2 h0)
  have u4 := forceTrue (fun h => c501 left right u2 h0 h)
  have u5 := forceFalse (fun h => c640 left right h h3 u3)
  have u6 := forceTrue (fun h => c375 left right u4 h h4)
  have u7 := forceFalse (fun h => c616 left right h u5 h5)
  exact c773 left right u6 h1 u7

private theorem c966 : before m (10, 13) = false → before m (13, 16) = true → before m (2, 7) = false → before m (9, 12) = false → before m (8, 13) = false → before m (1, 6) = false → before m (2, 16) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c148 left right h1 h h6)
  have u2 := forceTrue (fun h => c829 left right h2 h u0)
  have u3 := forceFalse (fun h => c963 left right h h7)
  have u4 := forceTrue (fun h => c827 left right u1 h h0)
  have u5 := forceTrue (fun h => c422 left right u2 u4 h)
  have u6 := forceTrue (fun h => c503 left right u5 h3 h)
  have u7 := forceFalse (fun h => c196 left right u6 h h6)
  have u8 := forceFalse (fun h => c785 left right h u7 h7)
  have u9 := forceTrue (fun h => c965 left right h u8 u4 h2 h4 u3)
  have u10 := forceTrue (fun h => c188 left right u6 u9 h)
  have u11 := forceTrue (fun h => c63 left right u10 h1 h)
  have u12 := forceTrue (fun h => c773 left right u11 u8 h)
  have u13 := forceTrue (fun h => c767 left right u11 h h0)
  have u14 := forceTrue (fun h => c616 left right u12 h u3)
  have u15 := forceFalse (fun h => c607 left right u12 h h5)
  have u16 := forceFalse (fun h => c632 left right u14 h u7)
  exact c798 left right u13 u15 u16

private theorem c967 : before m (4, 9) = true → before m (8, 13) = false → before m (1, 4) = true → before m (1, 6) = false → before m (2, 16) = false → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c748 left right h h2 h3)
  have u2 := forceFalse (fun h => c964 left right h h1 u1 h2 h4)
  have u3 := forceFalse (fun h => c314 left right h h5 u0)
  have u4 := forceFalse (fun h => c963 left right h h6)
  have u5 := forceFalse (fun h => c344 left right h h0 h2)
  have u6 := forceFalse (fun h => c586 left right h0 h u2)
  have u7 := forceTrue (fun h => c587 left right h0 h2 h)
  have u8 := forceTrue (fun h => c418 left right u7 h1 h)
  have u9 := forceTrue (fun h => c966 left right h u8 u6 u5 h1 h3 h4 h6)
  have u10 := forceFalse (fun h => c298 left right u9 h h1)
  have u11 := forceFalse (fun h => c361 left right h u10 u3)
  have u12 := forceFalse (fun h => c545 left right h h2 u11)
  have u13 := forceFalse (fun h => c582 left right h u12 u10)
  have u14 := forceFalse (fun h => c449 left right h h0 u13)
  have u15 := forceFalse (fun h => c435 left right h u14 h5)
  have u16 := forceFalse (fun h => c446 left right h u14 u5)
  have u17 := forceFalse (fun h => c752 left right h u6 u15)
  have u18 := forceFalse (fun h => c640 left right h u6 u16)
  have u19 := forceTrue (fun h => c826 left right u17 h u0)
  exact c616 left right u19 u18 u4

private theorem c968 : before m (3, 12) = false → before m (7, 17) = true → before m (11, 12) = true → before m (10, 13) = true → before m (15, 17) = true → before m (8, 13) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c963 left right h h6)
  have u1 := forceFalse (fun h => c616 left right h h0 u0)
  have u2 := forceFalse (fun h => c786 left right h h0 h6)
  have u3 := forceTrue (fun h => c270 left right h2 h0 h)
  have u4 := forceFalse (fun h => c773 left right h u2 u1)
  have u5 := forceFalse (fun h => c96 left right h4 h u1)
  have u6 := forceTrue (fun h => c240 left right u3 h3 h)
  have u7 := forceFalse (fun h => c375 left right h u4 h5)
  have u8 := forceFalse (fun h => c427 left right h1 h u4)
  have u9 := forceTrue (fun h => c95 left right h4 u6 h)
  have u10 := forceFalse (fun h => c201 left right h u8 u7)
  exact c281 left right u9 u5 u10

private theorem c969 : before m (7, 17) = true → before m (11, 12) = true → before m (10, 13) = true → before m (15, 17) = true → before m (8, 13) = false → before m (1, 4) = true → before m (1, 6) = false → before m (2, 16) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceFalse (fun h => c748 left right h h5 h6)
  have u1 := forceFalse (fun h => c964 left right h h4 u0 h5 h7)
  have u2 := forceFalse (fun h => c298 left right h2 h h4)
  have u3 := forceFalse (fun h => c387 left right h u2 h8)
  have u4 := forceFalse (fun h => c714 left right h u1 u3)
  have u5 := forceTrue (fun h => c968 left right h h0 h1 h2 h3 h4 h8)
  have u6 := forceTrue (fun h => c424 left right h0 u5 h)
  have u7 := forceFalse (fun h => c607 left right u6 h h6)
  have u8 := forceTrue (fun h => c813 left right h5 u7 h)
  have u9 := forceTrue (fun h => c637 left right u5 u8 h)
  have u10 := forceFalse (fun h => c196 left right h u9 h7)
  have u11 := forceTrue (fun h => c425 left right h0 u9 h)
  exact c691 left right u11 u4 u10

private theorem c970 : before m (10, 13) = true → before m (4, 9) = false → before m (15, 17) = true → before m (14, 17) = true → before m (8, 13) = false → before m (1, 4) = true → before m (1, 6) = false → before m (2, 16) = false → before m (9, 18) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c748 left right h h5 h6)
  have u2 := forceFalse (fun h => c963 left right h h9)
  have u3 := forceFalse (fun h => c297 left right h0 h h4)
  have u4 := forceFalse (fun h => c298 left right h0 h h4)
  have u5 := forceFalse (fun h => c361 left right h u4 h8)
  have u6 := forceFalse (fun h => c545 left right h h5 u5)
  have u7 := forceFalse (fun h => c582 left right h u6 u4)
  have u8 := forceFalse (fun h => c796 left right h h6 u7)
  have u9 := forceTrue (fun h => c822 left right u8 h u2)
  have u10 := forceFalse (fun h => c969 left right h u9 h0 h2 h4 h5 h6 h7 h9)
  have u11 := forceFalse (fun h => c107 left right h3 h u10)
  have u12 := forceTrue (fun h => c112 left right h3 h u10)
  have u13 := forceFalse (fun h => c444 left right h u11 u3)
  have u14 := forceTrue (fun h => c745 left right u12 u1 h)
  have u15 := forceTrue (fun h => c272 left right u9 u13 h)
  have u16 := forceTrue (fun h => c597 left right u14 u7 h)
  have u17 := forceFalse (fun h => c476 left right h u14 h1)
  have u18 := forceFalse (fun h => c227 left right u15 h u0)
  have u19 := forceTrue (fun h => c240 left right u16 h0 h)
  have u20 := forceFalse (fun h => c458 left right h h7 u17)
  have u21 := forceFalse (fun h => c634 left right h u12 u18)
  have u22 := forceFalse (fun h => c149 left right h h6 u20)
  have u23 := forceFalse (fun h => c616 left right h u21 u2)
  have u24 := forceTrue (fun h => c288 left right u19 h u22)
  exact c96 left right h2 u24 u23

private theorem c971 : before m (3, 12) = false → before m (16, 17) = true → before m (15, 17) = true → before m (1, 6) = false → before m (12, 18) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c616 left right h h0 h4)
  have u2 := forceFalse (fun h => c791 left right h h3 h0)
  have u3 := forceFalse (fun h => c654 left right h u1 u0)
  have u4 := forceFalse (fun h => c96 left right h2 h u1)
  have u5 := forceTrue (fun h => c75 left right h1 u2 h)
  have u6 := forceTrue (fun h => c838 left right u3 u4 h)
  exact c79 left right u6 u5 h4

private theorem c972 : before m (2, 7) = true → before m (10, 13) = false → before m (4, 9) = false → before m (15, 17) = true → before m (8, 13) = false → before m (1, 4) = true → before m (1, 6) = false → before m (2, 16) = false → before m (12, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c748 left right h h5 h6)
  have u2 := forceFalse (fun h => c964 left right h h4 u1 h5 h7)
  have u3 := forceFalse (fun h => c453 left right h h0 u0)
  have u4 := forceTrue (fun h => c745 left right h0 u1 h)
  have u5 := forceFalse (fun h => c583 left right h h2 u3)
  have u6 := forceFalse (fun h => c476 left right h u4 h2)
  have u7 := forceFalse (fun h => c528 left right h u4 u5)
  have u8 := forceFalse (fun h => c458 left right h h7 u6)
  have u9 := forceFalse (fun h => c764 left right h h6 u6)
  have u10 := forceFalse (fun h => c814 left right h h6 u6)
  have u11 := forceFalse (fun h => c539 left right h u7 h1)
  have u12 := forceFalse (fun h => c149 left right h h6 u8)
  have u13 := forceFalse (fun h => c375 left right h u9 h4)
  have u14 := forceTrue (fun h => c817 left right u10 h7 h)
  have u15 := forceTrue (fun h => c820 left right h h4 u12)
  have u16 := forceFalse (fun h => c98 left right h3 h u13)
  have u17 := forceFalse (fun h => c360 left right h u15 h8)
  have u18 := forceFalse (fun h => c714 left right h u2 u16)
  have u19 := forceFalse (fun h => c545 left right h h5 u17)
  have u20 := forceTrue (fun h => c971 left right h u14 h3 h6 h8)
  have u21 := forceTrue (fun h => c634 left right u20 h0 h)
  have u22 := forceTrue (fun h => c642 left right u20 h u19)
  have u23 := forceFalse (fun h => c196 left right h u21 h7)
  have u24 := forceTrue (fun h => c730 left right u21 u11 h)
  have u25 := forceFalse (fun h => c691 left right h u18 u23)
  have u26 := forceTrue (fun h => c466 left right u24 u6 h)
  have u27 := forceFalse (fun h => c602 left right h h0 u25)
  have u28 := forceTrue (fun h => c441 left right u26 u4 h)
  exact c598 left right u28 u22 u27

private theorem c973 : before m (2, 12) = true → before m (2, 7) = false → before m (4, 9) = false → before m (2, 16) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c829 left right h1 h u0)
  have u2 := forceFalse (fun h => c196 left right h h0 h3)
  have u3 := forceTrue (fun h => c425 left right u1 h0 h)
  have u4 := forceFalse (fun h => c559 left right h h2 u2)
  exact c688 left right u3 h1 u4

private theorem c974 : before m (3, 12) = true → before m (2, 12) = false → before m (1, 4) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c639 left right h0 h h1)
  have u1 := forceFalse (fun h => c637 left right h0 h h1)
  exact c813 left right h2 u0 u1

private theorem c975 : before m (8, 13) = false → before m (1, 4) = true → before m (1, 6) = false → before m (2, 16) = false → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c748 left right h h1 h2)
  have u2 := forceFalse (fun h => c314 left right h h4 u0)
  have u3 := forceFalse (fun h => c333 left right h h4 h5)
  have u4 := forceFalse (fun h => c963 left right h h5)
  have u5 := forceFalse (fun h => c964 left right h h0 u1 h1 h3)
  have u6 := forceTrue (fun h => c831 left right u5 h4 h)
  have u7 := forceTrue (fun h => c832 left right u5 u3 h)
  have u8 := forceFalse (fun h => c967 left right h h0 h1 h2 h3 h4 h5)
  have u9 := forceFalse (fun h => c970 left right h u8 u7 u6 h0 h1 h2 h3 u2 h5)
  have u10 := forceFalse (fun h => c972 left right h u9 u8 u7 h0 h1 h2 h3 u4)
  have u11 := forceTrue (fun h => c829 left right u10 h u0)
  have u12 := forceFalse (fun h => c973 left right h u10 u8 h3)
  have u13 := forceFalse (fun h => c785 left right h u12 h5)
  have u14 := forceFalse (fun h => c974 left right h u12 h1)
  have u15 := forceFalse (fun h => c616 left right h u14 u4)
  have u16 := forceFalse (fun h => c791 left right h h2 u14)
  have u17 := forceFalse (fun h => c628 left right h u14 h4)
  have u18 := forceFalse (fun h => c971 left right u14 h u7 h2 u4)
  have u19 := forceFalse (fun h => c773 left right h u13 u15)
  have u20 := forceFalse (fun h => c654 left right h u15 u0)
  have u21 := forceFalse (fun h => c96 left right u7 h u15)
  have u22 := forceFalse (fun h => c788 left right h u16 u17)
  have u23 := forceTrue (fun h => c817 left right h h3 u18)
  have u24 := forceFalse (fun h => c377 left right h h0 u18)
  have u25 := forceFalse (fun h => c427 left right u11 h u19)
  have u26 := forceFalse (fun h => c806 left right h u22 u10)
  have u27 := forceFalse (fun h => c201 left right h u25 u24)
  have u28 := forceFalse (fun h => c799 left right h u26 u20)
  have u29 := forceFalse (fun h => c281 left right h u21 u27)
  exact c815 left right u23 u28 u29

private theorem c976 : before m (3, 12) = false → before m (1, 6) = false → before m (2, 16) = false → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c963 left right h h4)
  have u2 := forceFalse (fun h => c616 left right h h0 u1)
  have u3 := forceFalse (fun h => c717 left right h h0 h4)
  have u4 := forceFalse (fun h => c791 left right h h1 h0)
  have u5 := forceFalse (fun h => c628 left right h h0 h3)
  have u6 := forceFalse (fun h => c654 left right h u2 u0)
  have u7 := forceTrue (fun h => c834 left right u3 h u0)
  have u8 := forceFalse (fun h => c788 left right h u4 u5)
  have u9 := forceFalse (fun h => c971 left right h0 h u7 h1 u1)
  have u10 := forceFalse (fun h => c96 left right u7 h u2)
  have u11 := forceFalse (fun h => c750 left right h h2 u9)
  have u12 := forceTrue (fun h => c817 left right h h2 u9)
  have u13 := forceTrue (fun h => c838 left right u6 u10 h)
  have u14 := forceFalse (fun h => c734 left right h u11 u6)
  have u15 := forceFalse (fun h => c79 left right u13 h u1)
  have u16 := forceFalse (fun h => c281 left right h u10 u15)
  have u17 := forceTrue (fun h => c815 left right u12 h u16)
  have u18 := forceTrue (fun h => c828 left right u11 h u16)
  have u19 := forceTrue (fun h => c799 left right u17 h u6)
  have u20 := forceFalse (fun h => c530 left right u18 h u14)
  exact c806 left right u19 u8 u20

private theorem c977 : before m (1, 4) = true → before m (1, 6) = false → before m (2, 16) = false → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c976 left right h h1 h2 h3 h4)
  have u2 := forceTrue (fun h => c975 left right h h0 h1 h2 h3 h4)
  have u3 := forceTrue (fun h => c974 left right u1 h h0)
  have u4 := forceFalse (fun h => c357 left right h u3 u0)
  have u5 := forceFalse (fun h => c227 left right h u3 u0)
  have u6 := forceTrue (fun h => c645 left right u1 h u4)
  have u7 := forceTrue (fun h => c401 left right u2 u6 h)
  have u8 := forceFalse (fun h => c621 left right u7 h h2)
  have u9 := forceFalse (fun h => c747 left right h u8 u5)
  have u10 := forceTrue (fun h => c729 left right u3 u8 h)
  have u11 := forceTrue (fun h => c973 left right u3 u9 h h2)
  exact c344 left right u10 u11 h0

private theorem c978 : before m (2, 12) = true → before m (3, 17) = true → before m (7, 17) = true → before m (2, 16) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c196 left right h h0 h3)
  have u1 := forceTrue (fun h => c425 left right h2 h0 h)
  have u2 := forceTrue (fun h => c617 left right h1 h u0)
  have u3 := forceTrue (fun h => c690 left right u1 h u0)
  exact c620 left right u2 u3 h3

private theorem c979 : before m (12, 17) = false → before m (11, 17) = true → before m (2, 12) = false → before m (3, 17) = true → before m (7, 17) = true → before m (1, 6) = false → before m (9, 14) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceTrue (fun h => c816 left right h h2 h0)
  have u1 := forceTrue (fun h => c428 left right h4 h h0)
  have u2 := forceTrue (fun h => c238 left right h1 h h0)
  have u3 := forceTrue (fun h => c814 left right u0 h5 h)
  have u4 := forceTrue (fun h => c435 left right u1 h h6)
  have u5 := forceFalse (fun h => c254 left right u2 h h6)
  have u6 := forceTrue (fun h => c448 left right u4 u3 h)
  have u7 := forceFalse (fun h => c503 left right h u5 h0)
  have u8 := forceFalse (fun h => c257 left right u2 u6 h)
  exact c609 left right h3 u8 u7

private theorem c981 : before m (8, 15) = true → before m (2, 15) = false → before m (5, 18) = false → before m (3, 12) = true → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c386 left right h0 h1 h)
  have u1 := forceFalse (fun h => c383 left right h0 h h4)
  have u2 := forceFalse (fun h => c352 left right u0 h h2)
  exact c643 left right h3 u1 u2

private theorem c982 : before m (9, 12) = false → before m (8, 15) = false → before m (11, 16) = true → before m (8, 17) = true → before m (15, 18) = false → before m (12, 17) = true → before m (11, 12) = true → before m (7, 12) = true → before m (1, 4) = false → before m (3, 12) = true → before m (1, 6) = false → before m (2, 16) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c757 left right h h10 u0)
  have u2 := forceTrue (fun h => c647 left right h9 h h0)
  have u3 := forceTrue (fun h => c446 left right h7 h h0)
  have u4 := forceTrue (fun h => c818 left right h8 h h0)
  have u5 := forceTrue (fun h => c449 left right u3 u4 h)
  have u6 := forceTrue (fun h => c265 left right h6 u5 h)
  have u7 := forceFalse (fun h => c543 left right u6 h u1)
  have u8 := forceTrue (fun h => c375 left right h3 u7 h)
  have u9 := forceFalse (fun h => c291 left right h u8 h1)
  have u10 := forceFalse (fun h => c251 left right h u8 h1)
  have u11 := forceFalse (fun h => c305 left right h u9 h4)
  have u12 := forceTrue (fun h => c250 left right h2 u10 h)
  have u13 := forceTrue (fun h => c149 left right u12 h10 h)
  have u14 := forceFalse (fun h => c63 left right h u12 u7)
  have u15 := forceTrue (fun h => c458 left right u13 h11 h)
  have u16 := forceFalse (fun h => c188 left right h5 h u14)
  have u17 := forceTrue (fun h => c448 left right u3 u15 h)
  have u18 := forceFalse (fun h => c440 left right h7 h u16)
  have u19 := forceFalse (fun h => c470 left right u17 h u11)
  exact c651 left right u2 u19 u18

private theorem c983 : before m (7, 16) = true → before m (12, 17) = true → before m (2, 7) = false → before m (1, 4) = false → before m (3, 12) = true → before m (1, 6) = false → before m (2, 16) = false → before m (9, 15) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c804 left right h h3 h2)
  have u2 := forceTrue (fun h => c829 left right h2 h u0)
  have u3 := forceTrue (fun h => c424 left right u2 h4 h)
  have u4 := forceFalse (fun h => c978 left right h u3 u2 h6)
  have u5 := forceFalse (fun h => c633 left right h4 h u4)
  have u6 := forceFalse (fun h => c803 left right h u1 u5)
  have u7 := forceTrue (fun h => c201 left right h1 u6 h)
  have u8 := forceFalse (fun h => c963 left right h h8)
  have u9 := forceFalse (fun h => c79 left right h h1 u8)
  have u10 := forceFalse (fun h => c187 left right h1 h u8)
  have u11 := forceFalse (fun h => c607 left right u3 h h5)
  have u12 := forceFalse (fun h => c632 left right h4 h u4)
  have u13 := forceFalse (fun h => c798 left right h u11 u12)
  have u14 := forceFalse (fun h => c631 left right h4 h u4)
  have u15 := forceTrue (fun h => c641 left right h4 u14 h)
  have u16 := forceTrue (fun h => c640 left right h4 h2 h)
  have u17 := forceFalse (fun h => c757 left right h h5 u0)
  have u18 := forceFalse (fun h => c430 left right h0 h h6)
  have u19 := forceTrue (fun h => c431 left right h0 u14 h)
  have u20 := forceFalse (fun h => c981 left right h u18 u10 h4 h8)
  have u21 := forceTrue (fun h => c982 left right h u20 u19 u7 u9 h1 u15 u16 h3 h4 h5 h6)
  have u22 := forceFalse (fun h => c290 left right h u21 h7)
  have u23 := forceTrue (fun h => c184 left right h1 u21 h)
  have u24 := forceTrue (fun h => c838 left right h u22 u9)
  have u25 := forceFalse (fun h => c305 left right h u22 u9)
  have u26 := forceTrue (fun h => c846 left right h u22 u9)
  have u27 := forceFalse (fun h => c543 left right h u23 u17)
  have u28 := forceTrue (fun h => c767 left right u23 u13 h)
  have u29 := forceTrue (fun h => c765 left right u23 h5 h)
  have u30 := forceFalse (fun h => c531 left right h u23 u13)
  have u31 := forceFalse (fun h => c595 left right h h2 u27)
  have u32 := forceTrue (fun h => c240 left right u19 u28 h)
  have u33 := forceFalse (fun h => c450 left right u26 h u30)
  have u34 := forceTrue (fun h => c651 left right u24 h u30)
  have u35 := forceTrue (fun h => c288 left right u32 u22 h)
  have u36 := forceFalse (fun h => c588 left right h u31 u33)
  have u37 := forceFalse (fun h => c470 left right h u34 u25)
  have u38 := forceFalse (fun h => c417 left right h h3 u36)
  have u39 := forceTrue (fun h => c464 left right u29 u37 h)
  exact c146 left right u35 u39 u38

private theorem c984 : before m (12, 17) = true → before m (2, 7) = false → before m (12, 15) = false → before m (1, 4) = false → before m (3, 12) = true → before m (1, 6) = false → before m (2, 16) = false → before m (9, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c983 left right h h0 h1 h3 h4 h5 h6 h7 h2)
  have u1 := forceTrue (fun h => c190 left right h0 h4 h)
  exact c623 left right u1 h1 u0

private theorem c985 : before m (2, 7) = false → before m (1, 6) = false → before m (2, 16) = false → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c977 left right h h1 h2 h3 h4)
  have u2 := forceTrue (fun h => c976 left right h h1 h2 h3 h4)
  have u3 := forceFalse (fun h => c333 left right h h3 h4)
  have u4 := forceTrue (fun h => c829 left right h0 h u0)
  have u5 := forceTrue (fun h => c424 left right u4 u2 h)
  have u6 := forceFalse (fun h => c978 left right h u5 u4 h2)
  have u7 := forceFalse (fun h => c631 left right u2 h u6)
  have u8 := forceTrue (fun h => c641 left right u2 u7 h)
  have u9 := forceTrue (fun h => c269 left right u8 u6 h)
  have u10 := forceTrue (fun h => c979 left right h u9 u6 u5 u4 h1 h3)
  exact c984 left right u10 h0 h4 u1 u2 h1 h2 u3

private theorem c986 : before m (1, 6) = false → before m (2, 16) = false → before m (12, 15) = false → before m (9, 14) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceTrue (fun h => c976 left right h h0 h1 h3 h2)
  have u3 := forceFalse (fun h => c977 left right h h0 h1 h3 h2)
  have u4 := forceTrue (fun h => c985 left right h h0 h1 h3 h2)
  have u5 := forceFalse (fun h => c453 left right h u4 u1)
  have u6 := forceTrue (fun h => c634 left right u2 u4 h)
  have u7 := forceFalse (fun h => c196 left right h u6 h1)
  have u8 := forceFalse (fun h => c357 left right h u6 u1)
  have u9 := forceFalse (fun h => c227 left right h u6 u1)
  have u10 := forceTrue (fun h => c645 left right u2 h u8)
  have u11 := forceTrue (fun h => c747 left right u4 h u9)
  have u12 := forceFalse (fun h => c621 left right h u11 h1)
  have u13 := forceFalse (fun h => c617 left right h u12 u7)
  have u14 := forceFalse (fun h => c401 left right h u10 u12)
  have u15 := forceFalse (fun h => c554 left right h u2 u13)
  have u16 := forceFalse (fun h => c654 left right h u13 u0)
  have u17 := forceFalse (fun h => c437 left right h u5 u14)
  have u18 := forceFalse (fun h => c73 left right h u3 u15)
  have u19 := forceTrue (fun h => c646 left right u2 u16 h)
  have u20 := forceFalse (fun h => c529 left right h u10 u16)
  have u21 := forceFalse (fun h => c300 left right h u19 u17)
  have u22 := forceFalse (fun h => c750 left right h h1 u18)
  exact c827 left right u22 u20 u21

private theorem c987 : before m (2, 7) = true → before m (12, 17) = false → before m (3, 12) = true → before m (1, 6) = true → before m (2, 16) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c453 left right h h0 u0)
  have u3 := forceTrue (fun h => c634 left right h2 h0 h)
  have u4 := forceFalse (fun h => c357 left right h u3 u0)
  have u5 := forceFalse (fun h => c227 left right h u3 u0)
  have u6 := forceTrue (fun h => c645 left right h2 h u4)
  have u7 := forceTrue (fun h => c747 left right h0 h u5)
  have u8 := forceFalse (fun h => c383 left right h u6 h5)
  have u9 := forceTrue (fun h => c658 left right u6 h3 h)
  have u10 := forceFalse (fun h => c621 left right h u7 h4)
  have u11 := forceTrue (fun h => c733 left right u7 u0 h)
  have u12 := forceFalse (fun h => c373 left right h u9 h1)
  have u13 := forceFalse (fun h => c617 left right h u10 h1)
  have u14 := forceFalse (fun h => c401 left right h u6 u10)
  have u15 := forceFalse (fun h => c654 left right h u13 u1)
  have u16 := forceFalse (fun h => c437 left right h u2 u14)
  have u17 := forceTrue (fun h => c646 left right h2 u15 h)
  have u18 := forceFalse (fun h => c529 left right h u6 u15)
  have u19 := forceFalse (fun h => c300 left right h u17 u16)
  have u20 := forceFalse (fun h => c539 left right h u18 u19)
  have u21 := forceTrue (fun h => c812 left right h3 h u20)
  have u22 := forceTrue (fun h => c773 left right u21 h u13)
  have u23 := forceTrue (fun h => c778 left right u21 h u12)
  have u24 := forceFalse (fun h => c414 left right h u22 u8)
  have u25 := forceTrue (fun h => c468 left right u11 u23 h)
  exact c526 left right u25 u18 u24

private theorem c988 : before m (12, 17) = false → before m (3, 12) = true → before m (12, 15) = false → before m (1, 6) = true → before m (2, 16) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c987 left right h h0 h1 h3 h4 h2)
  have u2 := forceTrue (fun h => c829 left right u1 h u0)
  have u3 := forceTrue (fun h => c424 left right u2 h1 h)
  have u4 := forceTrue (fun h => c606 left right u3 h3 h)
  have u5 := forceFalse (fun h => c978 left right h u3 u2 h4)
  have u6 := forceTrue (fun h => c776 left right u4 h h0)
  exact c785 left right u6 u5 h2

private theorem c989 : before m (3, 12) = true → before m (2, 16) = false → before m (12, 15) = false → before m (1, 6) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c988 left right h h0 h2 h3 h1)
  have u1 := forceFalse (fun h => c196 left right u0 h h1)
  have u2 := forceFalse (fun h => c974 left right h0 u1 h)
  have u3 := forceFalse (fun h => c635 left right h0 h u1)
  exact c808 left right h3 u2 u3

private theorem c990 : before m (2, 12) = false → before m (10, 17) = false → before m (12, 17) = false → before m (1, 14) = false → before m (3, 10) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c816 left right h h0 h2)
  have u1 := forceFalse (fun h => c749 left right h h0 h2)
  have u2 := forceTrue (fun h => c815 left right u0 h h1)
  have u3 := forceFalse (fun h => c734 left right h u1 h4)
  have u4 := forceTrue (fun h => c828 left right u1 h h1)
  have u5 := forceTrue (fun h => c799 left right u2 h h4)
  have u6 := forceFalse (fun h => c530 left right u4 h u3)
  exact c806 left right u5 h3 u6

private theorem c991 : before m (2, 16) = false → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceFalse (fun h => c963 left right h h2)
  have u3 := forceTrue (fun h => c986 left right h h0 h2 h1)
  have u4 := forceFalse (fun h => c989 left right h h0 h2 u3)
  have u5 := forceFalse (fun h => c616 left right h u4 u2)
  have u6 := forceFalse (fun h => c717 left right h u4 h2)
  have u7 := forceFalse (fun h => c786 left right h u4 h2)
  have u8 := forceFalse (fun h => c693 left right h h0 u5)
  have u9 := forceFalse (fun h => c654 left right h u5 u0)
  have u10 := forceFalse (fun h => c659 left right h u5 u0)
  have u11 := forceTrue (fun h => c834 left right u6 h u0)
  have u12 := forceFalse (fun h => c773 left right h u7 u5)
  have u13 := forceFalse (fun h => c96 left right u11 h u5)
  have u14 := forceFalse (fun h => c789 left right h u12 h1)
  have u15 := forceFalse (fun h => c480 left right h u3 u12)
  have u16 := forceTrue (fun h => c838 left right u9 u13 h)
  have u17 := forceTrue (fun h => c811 left right u3 u14 h)
  have u18 := forceFalse (fun h => c79 left right u16 h u2)
  have u19 := forceFalse (fun h => c281 left right h u13 u18)
  have u20 := forceTrue (fun h => c990 left right h u19 u18 u14 u9)
  have u21 := forceTrue (fun h => c727 left right u20 h u4)
  have u22 := forceFalse (fun h => c227 left right h u20 u1)
  have u23 := forceFalse (fun h => c425 left right h u20 u8)
  have u24 := forceTrue (fun h => c750 left right u21 h0 h)
  have u25 := forceTrue (fun h => c836 left right u10 h u22)
  have u26 := forceTrue (fun h => c112 left right u17 h u23)
  have u27 := forceTrue (fun h => c78 left right u24 h u18)
  have u28 := forceFalse (fun h => c443 left right h u26 u4)
  have u29 := forceTrue (fun h => c343 left right u27 u25 h)
  exact c466 left right u29 u15 u28

private theorem c992 : before m (15, 18) = true → before m (11, 14) = false → before m (12, 17) = false → before m (14, 16) = true → before m (2, 16) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceFalse (fun h => c51 left right h h4 u0)
  have u3 := forceFalse (fun h => c90 left right h0 h u1)
  have u4 := forceTrue (fun h => c91 left right h0 h u2)
  have u5 := forceTrue (fun h => c708 left right h4 u3 h)
  have u6 := forceTrue (fun h => c92 left right u4 h3 h)
  have u7 := forceTrue (fun h => c249 left right u5 h1 h)
  exact c102 left right u6 u7 h2

private theorem c993 : before m (3, 17) = false → before m (2, 11) = true → before m (12, 17) = false → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c991 left right h h3 h4)
  have u2 := forceTrue (fun h => c712 left right u1 h3 h)
  have u3 := forceFalse (fun h => c333 left right h h3 h4)
  have u4 := forceFalse (fun h => c654 left right h h0 u0)
  have u5 := forceFalse (fun h => c232 left right h h1 h0)
  have u6 := forceFalse (fun h => c261 left right h u5 u0)
  have u7 := forceFalse (fun h => c992 left right h u6 h2 u2 u1)
  have u8 := forceTrue (fun h => c838 left right u4 h u7)
  have u9 := forceFalse (fun h => c96 left right h u8 h0)
  have u10 := forceFalse (fun h => c290 left right u8 h u3)
  have u11 := forceTrue (fun h => c834 left right h u9 u0)
  have u12 := forceFalse (fun h => c647 left right h u4 u10)
  exact c717 left right u11 u12 h4

private theorem c994 : before m (2, 7) = true → before m (12, 17) = false → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c991 left right h h2 h3)
  have u2 := forceFalse (fun h => c226 left right h u1 u0)
  have u3 := forceFalse (fun h => c434 left right h h0 u0)
  have u4 := forceFalse (fun h => c453 left right h h0 u0)
  have u5 := forceTrue (fun h => c747 left right h0 h u2)
  have u6 := forceTrue (fun h => c993 left right h u5 h1 h2 h3)
  have u7 := forceTrue (fun h => c602 left right u6 h0 h)
  have u8 := forceTrue (fun h => c691 left right u7 h h1)
  have u9 := forceTrue (fun h => c718 left right u8 h h3)
  have u10 := forceFalse (fun h => c90 left right h u8 u0)
  have u11 := forceFalse (fun h => c296 left right h u9 u3)
  have u12 := forceTrue (fun h => c846 left right u4 h u10)
  exact c294 left right u12 u11 h3

private theorem c995 : before m (12, 17) = false → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceTrue (fun h => c991 left right h h1 h2)
  have u3 := forceFalse (fun h => c540 left right h u2 u0)
  have u4 := forceTrue (fun h => c705 left right u2 h h0)
  have u5 := forceFalse (fun h => c994 left right h h0 h1 h2)
  have u6 := forceTrue (fun h => c829 left right u5 h u1)
  have u7 := forceFalse (fun h => c595 left right h u5 u3)
  have u8 := forceTrue (fun h => c425 left right u6 u4 h)
  have u9 := forceFalse (fun h => c570 left right h u7 h2)
  have u10 := forceTrue (fun h => c691 left right u8 h h0)
  exact c713 left right u10 u5 u9

private theorem c996 : before m (2, 7) = false → before m (2, 15) = true → before m (4, 18) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c595 left right h h0 h2)
  have u1 := forceTrue (fun h => c713 left right h1 h0 h)
  exact c570 left right u1 u0 h3

private theorem c997 : before m (2, 15) = true → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c963 left right h h2)
  have u2 := forceTrue (fun h => c995 left right h h1 h2)
  have u3 := forceFalse (fun h => c79 left right h u2 u1)
  have u4 := forceTrue (fun h => c991 left right h h1 h2)
  have u5 := forceFalse (fun h => c540 left right h u4 u0)
  have u6 := forceTrue (fun h => c718 left right h0 h h2)
  have u7 := forceTrue (fun h => c996 left right h h0 u5 h2)
  have u8 := forceFalse (fun h => c434 left right h u7 u0)
  have u9 := forceFalse (fun h => c453 left right h u7 u0)
  have u10 := forceFalse (fun h => c296 left right h u6 u8)
  have u11 := forceTrue (fun h => c846 left right u9 h u3)
  exact c294 left right u11 u10 h2

private theorem c998 : before m (2, 7) = true → before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c991 left right h h1 h2)
  have u2 := forceFalse (fun h => c226 left right h u1 u0)
  have u3 := forceFalse (fun h => c963 left right h h2)
  have u4 := forceFalse (fun h => c997 left right h h1 h2)
  have u5 := forceTrue (fun h => c708 left right u1 u4 h)
  have u6 := forceTrue (fun h => c248 left right u5 h u3)
  have u7 := forceTrue (fun h => c272 left right u6 h u2)
  have u8 := forceTrue (fun h => c995 left right h h1 h2)
  have u9 := forceFalse (fun h => c79 left right h u8 u3)
  have u10 := forceFalse (fun h => c434 left right h h0 u0)
  have u11 := forceFalse (fun h => c453 left right h h0 u0)
  have u12 := forceFalse (fun h => c296 left right h u7 u10)
  have u13 := forceTrue (fun h => c846 left right u11 h u9)
  exact c294 left right u13 u12 h2

private theorem c999 : before m (9, 12) = false → before m (2, 11) = false → before m (4, 11) = false → before m (7, 12) = true → before m (3, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c729 left right h h1 h0)
  have u1 := forceTrue (fun h => c446 left right h3 h h0)
  have u2 := forceFalse (fun h => c974 left right h4 u0 h)
  have u3 := forceFalse (fun h => c449 left right u1 h h2)
  exact c818 left right u2 u3 h0

private theorem c1000 : before m (9, 14) = false → before m (12, 15) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c963 left right h h1)
  have u2 := forceTrue (fun h => c991 left right h h0 h1)
  have u3 := forceFalse (fun h => c226 left right h u2 u0)
  have u4 := forceFalse (fun h => c356 left right h u2 u0)
  have u5 := forceFalse (fun h => c540 left right h u2 u0)
  have u6 := forceTrue (fun h => c995 left right h h0 h1)
  have u7 := forceFalse (fun h => c997 left right h h0 h1)
  have u8 := forceTrue (fun h => c707 left right u2 u7 h)
  have u9 := forceTrue (fun h => c708 left right u2 u7 h)
  have u10 := forceTrue (fun h => c709 left right u2 u7 h)
  have u11 := forceTrue (fun h => c189 left right u6 u8 h)
  have u12 := forceTrue (fun h => c624 left right u8 h u4)
  have u13 := forceTrue (fun h => c248 left right u9 h u1)
  have u14 := forceTrue (fun h => c616 left right u11 h u1)
  have u15 := forceTrue (fun h => c272 left right u13 h u3)
  have u16 := forceFalse (fun h => c265 left right u13 h u5)
  have u17 := forceFalse (fun h => c998 left right h h0 h1)
  have u18 := forceFalse (fun h => c732 left right h u17 u16)
  have u19 := forceTrue (fun h => c999 left right h u18 u16 u15 u14)
  have u20 := forceTrue (fun h => c345 left right u19 u2 h)
  have u21 := forceTrue (fun h => c193 left right u6 u20 h)
  have u22 := forceTrue (fun h => c195 left right u6 u20 h)
  have u23 := forceTrue (fun h => c657 left right u12 u21 h)
  have u24 := forceTrue (fun h => c725 left right u22 u18 h)
  have u25 := forceTrue (fun h => c742 left right u23 u17 h)
  exact c144 left right u10 u24 u25

private theorem c1001 : before m (2, 12) = true → before m (2, 15) = false → before m (7, 17) = true → before m (9, 14) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c425 left right h2 h0 h)
  have u1 := forceTrue (fun h => c691 left right u0 h1 h)
  have u2 := forceTrue (fun h => c692 left right u0 h1 h)
  have u3 := forceTrue (fun h => c194 left right u1 h0 h)
  exact c105 left right u2 h3 u3

private theorem c1002 : before m (3, 12) = true → before m (4, 9) = false → before m (9, 10) = true → before m (12, 17) = true → before m (2, 12) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c974 left right h0 h4 h)
  have u1 := forceFalse (fun h => c636 left right h0 h h4)
  have u2 := forceFalse (fun h => c639 left right h0 h h4)
  have u3 := forceFalse (fun h => c632 left right h0 h h4)
  have u4 := forceTrue (fun h => c818 left right u0 h1 h)
  have u5 := forceTrue (fun h => c351 left right h2 u1 h)
  have u6 := forceFalse (fun h => c798 left right h u2 u3)
  have u7 := forceTrue (fun h => c184 left right h3 u4 h)
  exact c531 left right u5 u7 u6

private theorem c1003 : before m (12, 17) = true → before m (2, 12) = false → before m (15, 17) = true → before m (4, 7) = false → before m (7, 12) = true → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c1000 left right h h5)
  have u1 := forceFalse (fun h => c963 left right h h5)
  have u2 := forceFalse (fun h => c79 left right h h0 u1)
  have u3 := forceTrue (fun h => c203 left right h0 h5 h)
  have u4 := forceFalse (fun h => c104 left right u3 u0 h)
  have u5 := forceTrue (fun h => c106 left right u3 u0 h)
  have u6 := forceFalse (fun h => c589 left right h h3 u4)
  have u7 := forceFalse (fun h => c1002 left right h u6 u5 h0 h1)
  have u8 := forceFalse (fun h => c616 left right h u7 u1)
  have u9 := forceFalse (fun h => c442 left right h4 h u7)
  have u10 := forceFalse (fun h => c96 left right h2 h u8)
  exact c838 left right u9 u10 u2

private theorem c1004 : before m (4, 18) = false → before m (7, 12) = true → before m (2, 7) = false → before m (12, 15) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c829 left right h2 h u0)
  have u2 := forceTrue (fun h => c1000 left right h h3)
  have u3 := forceFalse (fun h => c595 left right h h2 h0)
  have u4 := forceFalse (fun h => c996 left right h2 h h0 h3)
  have u5 := forceTrue (fun h => c834 left right u4 h u0)
  have u6 := forceFalse (fun h => c1001 left right h u4 u1 u2)
  have u7 := forceFalse (fun h => c785 left right h u6 h3)
  have u8 := forceFalse (fun h => c1003 left right h u6 u5 u3 h1 h3)
  have u9 := forceTrue (fun h => c816 left right h u6 u8)
  have u10 := forceFalse (fun h => c776 left right h u7 u8)
  have u11 := forceTrue (fun h => c338 left right u2 u9 h)
  have u12 := forceFalse (fun h => c233 left right h u11 u10)
  have u13 := forceFalse (fun h => c111 left right h u11 u10)
  have u14 := forceFalse (fun h => c99 left right u5 h u12)
  exact c429 left right u1 u14 u13

private theorem c1005 : before m (4, 18) = true → before m (12, 15) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c1000 left right h h1)
  have u2 := forceFalse (fun h => c963 left right h h1)
  have u3 := forceFalse (fun h => c541 left right h0 h u0)
  have u4 := forceFalse (fun h => c542 left right h0 h u0)
  have u5 := forceFalse (fun h => c540 left right h0 h u0)
  have u6 := forceFalse (fun h => c785 left right h u3 h1)
  have u7 := forceTrue (fun h => c833 left right u4 h u2)
  have u8 := forceFalse (fun h => c120 left right h u1 u5)
  have u9 := forceFalse (fun h => c758 left right h u6 u0)
  have u10 := forceTrue (fun h => c269 left right u7 u3 h)
  have u11 := forceFalse (fun h => c543 left right h0 h u9)
  have u12 := forceFalse (fun h => c233 left right u10 h u11)
  have u13 := forceFalse (fun h => c338 left right u1 h u12)
  have u14 := forceTrue (fun h => c825 left right u12 u8 h)
  have u15 := forceTrue (fun h => c816 left right u13 u3 h)
  have u16 := forceFalse (fun h => c65 left right u14 h u11)
  have u17 := forceTrue (fun h => c179 left right u15 u7 h)
  exact c241 left right u17 u1 u16

private theorem c1006 : before m (2, 7) = false → before m (12, 15) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c1005 left right h h1)
  have u2 := forceTrue (fun h => c1000 left right h h1)
  have u3 := forceFalse (fun h => c963 left right h h1)
  have u4 := forceTrue (fun h => c829 left right h0 h u0)
  have u5 := forceFalse (fun h => c996 left right h0 h u1 h1)
  have u6 := forceFalse (fun h => c1004 left right u1 h h0 h1)
  have u7 := forceTrue (fun h => c834 left right u5 h u0)
  have u8 := forceFalse (fun h => c1001 left right h u5 u4 u2)
  have u9 := forceFalse (fun h => c640 left right h h0 u6)
  have u10 := forceFalse (fun h => c785 left right h u8 h1)
  have u11 := forceFalse (fun h => c616 left right h u9 u3)
  have u12 := forceFalse (fun h => c629 left right h u11 u0)
  have u13 := forceFalse (fun h => c654 left right h u11 u0)
  have u14 := forceFalse (fun h => c96 left right u7 h u11)
  have u15 := forceFalse (fun h => c773 left right h u10 u11)
  have u16 := forceTrue (fun h => c838 left right u13 u14 h)
  have u17 := forceFalse (fun h => c427 left right u4 h u15)
  have u18 := forceFalse (fun h => c79 left right u16 h u3)
  have u19 := forceFalse (fun h => c792 left right h u17 u8)
  have u20 := forceTrue (fun h => c816 left right h u8 u18)
  have u21 := forceFalse (fun h => c788 left right h u19 u12)
  exact c338 left right u2 u20 u21

private theorem c1007 : before m (2, 12) = false → before m (12, 15) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceTrue (fun h => c1000 left right h h1)
  have u3 := forceTrue (fun h => c1006 left right h h1)
  have u4 := forceFalse (fun h => c434 left right h u3 u0)
  have u5 := forceFalse (fun h => c335 left right u2 h u4)
  have u6 := forceFalse (fun h => c718 left right h u5 h1)
  have u7 := forceTrue (fun h => c834 left right u6 h u1)
  have u8 := forceFalse (fun h => c963 left right h h1)
  have u9 := forceFalse (fun h => c634 left right h u3 h0)
  have u10 := forceFalse (fun h => c616 left right h u9 u8)
  have u11 := forceFalse (fun h => c654 left right h u10 u1)
  have u12 := forceFalse (fun h => c96 left right u7 h u10)
  have u13 := forceTrue (fun h => c838 left right u11 u12 h)
  have u14 := forceFalse (fun h => c79 left right u13 h u8)
  have u15 := forceFalse (fun h => c749 left right h h0 u14)
  have u16 := forceFalse (fun h => c281 left right h u12 u14)
  have u17 := forceFalse (fun h => c734 left right h u15 u11)
  have u18 := forceTrue (fun h => c828 left right u15 h u16)
  exact c530 left right u18 u3 u17

private theorem c1008 : before m (12, 15) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c963 left right h h0)
  have u3 := forceTrue (fun h => c1000 left right h h0)
  have u4 := forceTrue (fun h => c1006 left right h h0)
  have u5 := forceFalse (fun h => c434 left right h u4 u0)
  have u6 := forceFalse (fun h => c335 left right u3 h u5)
  have u7 := forceFalse (fun h => c718 left right h u6 h0)
  have u8 := forceTrue (fun h => c1007 left right h h0)
  have u9 := forceFalse (fun h => c227 left right h u8 u0)
  have u10 := forceTrue (fun h => c337 left right u3 u8 h)
  have u11 := forceFalse (fun h => c272 left right h u6 u9)
  have u12 := forceTrue (fun h => c747 left right u4 h u9)
  have u13 := forceFalse (fun h => c260 left right h u11 u2)
  have u14 := forceFalse (fun h => c248 left right h u11 u2)
  have u15 := forceTrue (fun h => c822 left right h u11 u2)
  have u16 := forceTrue (fun h => c733 left right u12 u0 h)
  have u17 := forceTrue (fun h => c340 left right u3 h u13)
  have u18 := forceFalse (fun h => c708 left right h u7 u14)
  have u19 := forceTrue (fun h => c720 left right u10 u15 h)
  have u20 := forceTrue (fun h => c343 left right u17 u16 h)
  have u21 := forceFalse (fun h => c196 left right h u8 u18)
  have u22 := forceFalse (fun h => c620 left right h u10 u18)
  have u23 := forceTrue (fun h => c466 left right u20 h u6)
  have u24 := forceFalse (fun h => c617 left right h u22 u21)
  have u25 := forceFalse (fun h => c629 left right h u24 u1)
  have u26 := forceFalse (fun h => c654 left right h u24 u1)
  have u27 := forceTrue (fun h => c788 left right u19 h u25)
  have u28 := forceFalse (fun h => c646 left right h u26 u6)
  have u29 := forceTrue (fun h => c791 left right u27 h u28)
  have u30 := forceFalse (fun h => c786 left right h u28 h0)
  have u31 := forceTrue (fun h => c480 left right u23 u29 h)
  exact c776 left right u31 u30 u21

private theorem c1009 : before m (5, 10) = true → before m (1, 11) = true → before m (11, 16) = false → before m (2, 5) = true → before m (11, 14) = false → before m (3, 10) = false → before m (3, 14) = false → before m (6, 11) = true → before m (12, 17) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c103 left right h u0 h8)
  have u2 := forceTrue (fun h => c534 left right h0 h u1)
  have u3 := forceFalse (fun h => c529 left right h0 h h5)
  have u4 := forceTrue (fun h => c512 left right u2 h3 h)
  have u5 := forceTrue (fun h => c837 left right u3 h h2)
  have u6 := forceFalse (fun h => c336 left right u4 h h6)
  have u7 := forceTrue (fun h => c341 left right u4 h h4)
  have u8 := forceTrue (fun h => c342 left right u7 u5 h)
  have u9 := forceTrue (fun h => c797 left right h1 h u6)
  have u10 := forceTrue (fun h => c405 left right u8 u9 h)
  have u11 := forceTrue (fun h => c396 left right u8 h7 h)
  have u12 := forceTrue (fun h => c802 left right u9 h u3)
  have u13 := forceFalse (fun h => c218 left right u10 h h8)
  exact c463 left right u11 u12 u13

private theorem c1010 : before m (3, 12) = false → before m (3, 17) = false → before m (2, 7) = true → before m (12, 17) = false → before m (2, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c227 left right h h4 u0)
  have u3 := forceTrue (fun h => c747 left right h2 h u2)
  have u4 := forceFalse (fun h => c232 left right h u3 h1)
  have u5 := forceFalse (fun h => c261 left right h u4 u1)
  have u6 := forceFalse (fun h => c654 left right h h1 u1)
  have u7 := forceFalse (fun h => c629 left right h h1 u1)
  have u8 := forceTrue (fun h => c733 left right u3 u0 h)
  have u9 := forceFalse (fun h => c434 left right h h2 u0)
  have u10 := forceFalse (fun h => c171 left right h h4 u1)
  have u11 := forceTrue (fun h => c727 left right h4 h h0)
  have u12 := forceFalse (fun h => c443 left right h h2 h0)
  have u13 := forceFalse (fun h => c271 left right h h0 u2)
  have u14 := forceFalse (fun h => c625 left right h h0 h3)
  have u15 := forceFalse (fun h => c248 left right h u13 u10)
  have u16 := forceTrue (fun h => c822 left right h u13 u10)
  have u17 := forceFalse (fun h => c1009 left right h u16 u15 u11 u5 u6 u7 u8 h3)
  have u18 := forceFalse (fun h => c513 left right h u17 u9)
  have u19 := forceFalse (fun h => c522 left right h u17 u12)
  have u20 := forceFalse (fun h => c779 left right h u19 h3)
  have u21 := forceFalse (fun h => c77 left right h u19 h3)
  have u22 := forceFalse (fun h => c801 left right h u20 u17)
  have u23 := forceTrue (fun h => c750 left right u11 h u21)
  have u24 := forceTrue (fun h => c848 left right h u15 u21)
  have u25 := forceTrue (fun h => c821 left right u22 h u21)
  have u26 := forceTrue (fun h => c699 left right u23 h u14)
  have u27 := forceTrue (fun h => c711 left right u23 h u15)
  have u28 := forceTrue (fun h => c283 left right u25 u24 h)
  have u29 := forceTrue (fun h => c526 left right u27 u17 h)
  have u30 := forceTrue (fun h => c326 left right u28 u18 h)
  have u31 := forceTrue (fun h => c330 left right u28 h u15)
  have u32 := forceTrue (fun h => c334 left right u31 u29 h)
  exact c121 left right u30 u32 u26

private theorem c1011 : before m (3, 17) = false → before m (2, 7) = true → before m (12, 17) = false → before m (2, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceFalse (fun h => c944 left right h)
  have u3 := forceFalse (fun h => c227 left right h h3 u1)
  have u4 := forceTrue (fun h => c747 left right h1 h u3)
  have u5 := forceTrue (fun h => c733 left right u4 u1 h)
  have u6 := forceFalse (fun h => c171 left right h h3 u2)
  have u7 := forceFalse (fun h => c80 left right h u0 u6)
  have u8 := forceFalse (fun h => c453 left right h h1 u1)
  have u9 := forceTrue (fun h => c846 left right u8 h u7)
  have u10 := forceFalse (fun h => c434 left right h h1 u1)
  have u11 := forceFalse (fun h => c428 left right h u10 h2)
  have u12 := forceFalse (fun h => c103 left right h u0 h2)
  have u13 := forceFalse (fun h => c541 left right h h3 u1)
  have u14 := forceFalse (fun h => c357 left right h h3 u1)
  have u15 := forceFalse (fun h => c654 left right h h0 u2)
  have u16 := forceFalse (fun h => c659 left right h h0 u2)
  have u17 := forceTrue (fun h => c1010 left right h h0 h1 h2 h3)
  have u18 := forceTrue (fun h => c642 left right u17 h u13)
  have u19 := forceFalse (fun h => c554 left right h u17 h0)
  have u20 := forceTrue (fun h => c646 left right u17 u15 h)
  have u21 := forceTrue (fun h => c645 left right u17 h u14)
  have u22 := forceTrue (fun h => c647 left right u17 u15 h)
  have u23 := forceFalse (fun h => c598 left right h u18 h0)
  have u24 := forceFalse (fun h => c335 left right h u20 u10)
  have u25 := forceFalse (fun h => c275 left right h u20 u11)
  have u26 := forceFalse (fun h => c529 left right h u21 u15)
  have u27 := forceTrue (fun h => c290 left right u9 u22 h)
  have u28 := forceFalse (fun h => c441 left right u20 h u23)
  have u29 := forceTrue (fun h => c843 left right h u24 u12)
  have u30 := forceTrue (fun h => c828 left right h u26 u25)
  have u31 := forceTrue (fun h => c477 left right u29 u21 h)
  have u32 := forceTrue (fun h => c655 left right u31 u16 h)
  have u33 := forceTrue (fun h => c469 left right u5 u32 h)
  have u34 := forceFalse (fun h => c69 left right h u32 u19)
  have u35 := forceFalse (fun h => c242 left right h u33 u28)
  have u36 := forceTrue (fun h => c750 left right u30 h u34)
  have u37 := forceFalse (fun h => c330 left right h u24 u35)
  have u38 := forceTrue (fun h => c712 left right u36 u24 h)
  exact c119 left right u38 u27 u37

private theorem c1013 : before m (5, 10) = false → before m (5, 11) = true → before m (7, 13) = false → before m (5, 12) = true → before m (2, 16) = true → before m (3, 8) = true → before m (12, 18) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceTrue (fun h => c522 left right h3 h0 h)
  have u1 := forceTrue (fun h => c710 left right h4 h0 h)
  have u2 := forceTrue (fun h => c526 left right h1 h0 h)
  have u3 := forceFalse (fun h => c300 left right h u0 h2)
  have u4 := forceTrue (fun h => c287 left right u1 u3 h)
  have u5 := forceFalse (fun h => c263 left right h u2 h5)
  exact c248 left right u4 u5 h6

private theorem c1014 : before m (11, 12) = true → before m (5, 14) = true → before m (2, 11) = true → before m (7, 14) = false → before m (2, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c541 left right h h4 u0)
  have u2 := forceFalse (fun h => c227 left right h h4 u0)
  have u3 := forceTrue (fun h => c272 left right h0 h u2)
  have u4 := forceFalse (fun h => c265 left right h0 h u1)
  have u5 := forceFalse (fun h => c335 left right h u3 h3)
  have u6 := forceTrue (fun h => c731 left right h2 h u4)
  exact c512 left right h1 u6 u5

private theorem c1015 : before m (9, 14) = false → before m (9, 15) = true → before m (11, 16) = false → before m (2, 16) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c712 left right h3 h0 h)
  have u1 := forceFalse (fun h => c330 left right h h0 h2)
  exact c119 left right u0 h1 u1

private theorem c1016 : before m (2, 7) = true → before m (12, 17) = false → before m (2, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c960 left right h)
  have u3 := forceFalse (fun h => c103 left right h u1 h1)
  have u4 := forceFalse (fun h => c171 left right h h2 u0)
  have u5 := forceFalse (fun h => c80 left right h u1 u4)
  have u6 := forceTrue (fun h => c215 left right u1 h u4)
  have u7 := forceTrue (fun h => c214 left right u1 h u4)
  have u8 := forceFalse (fun h => c541 left right h h2 u2)
  have u9 := forceFalse (fun h => c227 left right h h2 u2)
  have u10 := forceFalse (fun h => c357 left right h h2 u2)
  have u11 := forceFalse (fun h => c434 left right h h0 u2)
  have u12 := forceFalse (fun h => c453 left right h h0 u2)
  have u13 := forceTrue (fun h => c747 left right h0 h u9)
  have u14 := forceFalse (fun h => c428 left right h u11 h1)
  have u15 := forceTrue (fun h => c846 left right u12 h u5)
  have u16 := forceTrue (fun h => c733 left right u13 u2 h)
  have u17 := forceTrue (fun h => c1011 left right h h0 h1 h2)
  have u18 := forceTrue (fun h => c616 left right u17 h u4)
  have u19 := forceTrue (fun h => c617 left right u17 h h1)
  have u20 := forceTrue (fun h => c603 left right u17 u7 h)
  have u21 := forceTrue (fun h => c645 left right u18 h u10)
  have u22 := forceTrue (fun h => c621 left right u19 u13 h)
  have u23 := forceFalse (fun h => c218 left right h u20 h1)
  have u24 := forceTrue (fun h => c779 left right u20 h h1)
  have u25 := forceTrue (fun h => c766 left right u20 h u14)
  have u26 := forceFalse (fun h => c405 left right h u25 u23)
  have u27 := forceFalse (fun h => c373 left right h u25 h1)
  have u28 := forceFalse (fun h => c437 left right h u12 u26)
  have u29 := forceTrue (fun h => c778 left right u20 h u27)
  have u30 := forceTrue (fun h => c468 left right u16 u29 h)
  have u31 := forceTrue (fun h => c1013 left right h u30 u28 u24 u22 u21 u4)
  have u32 := forceTrue (fun h => c534 left right u31 h u3)
  have u33 := forceFalse (fun h => c1014 left right h u32 u13 u11 h2)
  have u34 := forceFalse (fun h => c260 left right h u33 u4)
  have u35 := forceFalse (fun h => c248 left right h u33 u4)
  have u36 := forceTrue (fun h => c648 left right u18 h u33)
  have u37 := forceFalse (fun h => c394 left right h u26 u34)
  have u38 := forceTrue (fun h => c348 left right u36 u6 h)
  have u39 := forceTrue (fun h => c1015 left right h u38 u35 u22)
  have u40 := forceFalse (fun h => c335 left right u39 h u11)
  have u41 := forceFalse (fun h => c334 left right u39 h u37)
  have u42 := forceFalse (fun h => c582 left right h u8 u41)
  have u43 := forceFalse (fun h => c879 left right u22 u42 u40 u16 u35 h)
  have u44 := forceTrue (fun h => c731 left right u13 h u42)
  have u45 := forceTrue (fun h => c781 left right u20 h u43)
  have u46 := forceFalse (fun h => c301 left right h u31 u44)
  have u47 := forceTrue (fun h => c143 left right u45 u15 h)
  exact c287 left right u47 u46 u35

private theorem c1017 : before m (11, 16) = false → before m (9, 15) = true → before m (7, 16) = true → before m (3, 8) = true → before m (10, 15) = true → before m (2, 16) = true → before m (5, 10) = true → before m (12, 13) = false → before m (1, 17) = true → before m (4, 7) = false → before m (2, 7) = false → before m (14, 17) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c431 left right h2 h h0)
  have u2 := forceFalse (fun h => c239 left right h h0 h11)
  have u3 := forceTrue (fun h => c1015 left right h h1 h0 h5)
  have u4 := forceTrue (fun h => c732 left right u1 h10 h)
  have u5 := forceFalse (fun h => c261 left right h u2 u0)
  have u6 := forceTrue (fun h => c341 left right u3 h u5)
  have u7 := forceTrue (fun h => c579 left right u4 h9 h)
  have u8 := forceTrue (fun h => c342 left right u6 u7 h)
  have u9 := forceFalse (fun h => c405 left right u8 h h7)
  have u10 := forceFalse (fun h => c398 left right u8 h h7)
  have u11 := forceFalse (fun h => c658 left right h3 h u9)
  have u12 := forceFalse (fun h => c742 left right h h10 u10)
  have u13 := forceFalse (fun h => c538 left right h h8 u11)
  have u14 := forceFalse (fun h => c657 left right h3 h u12)
  have u15 := forceFalse (fun h => c302 left right h h6 u13)
  have u16 := forceTrue (fun h => c697 left right h5 u14 h)
  have u17 := forceFalse (fun h => c287 left right h u15 h0)
  exact c143 left right u16 h4 u17

private theorem c1018 : before m (12, 17) = false → before m (2, 12) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c944 left right h)
  have u3 := forceFalse (fun h => c171 left right h h1 u2)
  have u4 := forceTrue (fun h => c214 left right u1 h u3)
  have u5 := forceFalse (fun h => c93 left right h u1 u3)
  have u6 := forceFalse (fun h => c541 left right h h1 u0)
  have u7 := forceFalse (fun h => c357 left right h h1 u0)
  have u8 := forceFalse (fun h => c103 left right h u1 h0)
  have u9 := forceFalse (fun h => c1016 left right h h0 h1)
  have u10 := forceTrue (fun h => c829 left right u9 h u2)
  have u11 := forceTrue (fun h => c728 left right h1 u9 h)
  have u12 := forceFalse (fun h => c595 left right h u9 u6)
  have u13 := forceTrue (fun h => c425 left right u10 h1 h)
  have u14 := forceTrue (fun h => c426 left right u10 u4 h)
  have u15 := forceTrue (fun h => c423 left right u10 u11 h)
  have u16 := forceTrue (fun h => c690 left right u13 h h0)
  have u17 := forceFalse (fun h => c218 left right h u14 h0)
  have u18 := forceTrue (fun h => c559 left right u15 h h0)
  have u19 := forceTrue (fun h => c558 left right u15 u12 h)
  have u20 := forceTrue (fun h => c722 left right u16 u9 h)
  have u21 := forceTrue (fun h => c588 left right u18 u12 h)
  have u22 := forceTrue (fun h => c450 left right u20 u21 h)
  have u23 := forceTrue (fun h => c422 left right u10 u22 h)
  have u24 := forceTrue (fun h => c531 left right u22 u14 h)
  have u25 := forceTrue (fun h => c503 left right u23 h h0)
  have u26 := forceFalse (fun h => c344 left right u25 u18 h)
  have u27 := forceFalse (fun h => c804 left right h u26 u9)
  have u28 := forceTrue (fun h => c799 left right u24 u27 h)
  have u29 := forceTrue (fun h => c654 left right u28 h u2)
  have u30 := forceTrue (fun h => c442 left right u19 u28 h)
  have u31 := forceTrue (fun h => c978 left right h1 u29 u10 h)
  have u32 := forceTrue (fun h => c617 left right u29 h h0)
  have u33 := forceTrue (fun h => c619 left right u29 h u5)
  have u34 := forceTrue (fun h => c645 left right u30 h u7)
  have u35 := forceTrue (fun h => c623 left right u32 u9 h)
  have u36 := forceTrue (fun h => c290 left right u33 u25 h)
  have u37 := forceTrue (fun h => c1017 left right h u36 u35 u34 u33 u31 u22 u17 u14 u12 u9 u8)
  have u38 := forceFalse (fun h => c242 left right u37 h u12)
  have u39 := forceTrue (fun h => c561 left right u15 u38 h)
  have u40 := forceTrue (fun h => c562 left right u15 u38 h)
  have u41 := forceFalse (fun h => c373 left right u39 h h0)
  have u42 := forceTrue (fun h => c279 left right u40 u24 h)
  exact c658 left right u34 u42 u41

private theorem c1019 : before m (2, 7) = false → before m (11, 12) = true → before m (2, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceTrue (fun h => c1018 left right h h2)
  have u4 := forceTrue (fun h => c193 left right u3 h2 h)
  have u5 := forceFalse (fun h => c171 left right h h2 u1)
  have u6 := forceFalse (fun h => c93 left right h u2 u5)
  have u7 := forceFalse (fun h => c227 left right h h2 u0)
  have u8 := forceTrue (fun h => c271 left right h1 h u7)
  have u9 := forceTrue (fun h => c191 left right u3 u8 h)
  have u10 := forceTrue (fun h => c619 left right u9 h u6)
  have u11 := forceTrue (fun h => c180 left right u3 u10 h)
  have u12 := forceFalse (fun h => c276 left right u11 h u4)
  have u13 := forceFalse (fun h => c357 left right h h2 u0)
  have u14 := forceTrue (fun h => c645 left right u8 h u13)
  have u15 := forceTrue (fun h => c657 left right u14 u4 h)
  have u16 := forceFalse (fun h => c541 left right h h2 u0)
  have u17 := forceFalse (fun h => c265 left right h1 h u16)
  have u18 := forceTrue (fun h => c195 left right u3 h2 h)
  have u19 := forceTrue (fun h => c194 left right u3 h2 h)
  have u20 := forceTrue (fun h => c196 left right u3 h2 h)
  have u21 := forceFalse (fun h => c595 left right h h0 u16)
  have u22 := forceTrue (fun h => c737 left right u19 h0 h)
  have u23 := forceFalse (fun h => c732 left right h h0 u17)
  have u24 := forceTrue (fun h => c742 left right u15 h0 h)
  have u25 := forceTrue (fun h => c588 left right u22 u21 h)
  have u26 := forceTrue (fun h => c702 left right u20 u23 h)
  have u27 := forceTrue (fun h => c725 left right u18 u23 h)
  have u28 := forceFalse (fun h => c144 left right h u27 u24)
  have u29 := forceFalse (fun h => c450 left right h u25 u12)
  have u30 := forceTrue (fun h => c566 left right u26 h u28)
  exact c573 left right u30 u21 u29

private theorem c1020 : before m (9, 15) = true → before m (2, 6) = true → before m (1, 2) = false → before m (4, 9) = false → before m (16, 17) = true → before m (8, 14) = false → before m (14, 16) = true → before m (6, 11) = true → before m (8, 12) = true → before m (10, 16) = true → before m (5, 10) = false → before m (12, 17) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have u0 := forceTrue (fun h => c182 left right h11 h0 h)
  have u1 := forceTrue (fun h => c318 left right u0 h7 h)
  have u2 := forceTrue (fun h => c119 left right h6 h0 h)
  have u3 := forceFalse (fun h => c455 left right u1 h h2)
  have u4 := forceTrue (fun h => c66 left right h4 u2 h)
  have u5 := forceFalse (fun h => c748 left right h1 h u3)
  have u6 := forceTrue (fun h => c500 left right u4 h10 h)
  have u7 := forceFalse (fun h => c417 left right h u5 h3)
  have u8 := forceTrue (fun h => c297 left right u6 h8 h)
  have u9 := forceFalse (fun h => c146 left right h u8 u7)
  have u10 := forceTrue (fun h => c284 left right h9 u8 h)
  exact c379 left right u10 h5 u9

private theorem c1021 : before m (11, 12) = true → before m (2, 12) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c960 left right h)
  have u3 := forceTrue (fun h => c1018 left right h h1)
  have u4 := forceTrue (fun h => c193 left right u3 h1 h)
  have u5 := forceTrue (fun h => c194 left right u3 h1 h)
  have u6 := forceTrue (fun h => c196 left right u3 h1 h)
  have u7 := forceFalse (fun h => c171 left right h h1 u0)
  have u8 := forceFalse (fun h => c93 left right h u1 u7)
  have u9 := forceFalse (fun h => c541 left right h h1 u2)
  have u10 := forceFalse (fun h => c227 left right h h1 u2)
  have u11 := forceFalse (fun h => c357 left right h h1 u2)
  have u12 := forceTrue (fun h => c272 left right h0 h u10)
  have u13 := forceFalse (fun h => c265 left right h0 h u9)
  have u14 := forceTrue (fun h => c271 left right h0 h u10)
  have u15 := forceTrue (fun h => c191 left right u3 u14 h)
  have u16 := forceTrue (fun h => c645 left right u14 h u11)
  have u17 := forceTrue (fun h => c619 left right u15 h u8)
  have u18 := forceFalse (fun h => c263 left right h0 h u16)
  have u19 := forceTrue (fun h => c180 left right u3 u17 h)
  have u20 := forceFalse (fun h => c276 left right u19 h u4)
  have u21 := forceTrue (fun h => c710 left right u6 u20 h)
  have u22 := forceTrue (fun h => c1019 left right h h0 h1)
  have u23 := forceFalse (fun h => c434 left right h u22 u2)
  have u24 := forceFalse (fun h => c453 left right h u22 u2)
  have u25 := forceTrue (fun h => c747 left right u22 h u10)
  have u26 := forceFalse (fun h => c335 left right h u12 u23)
  have u27 := forceTrue (fun h => c444 left right u12 u24 h)
  have u28 := forceTrue (fun h => c445 left right u12 u24 h)
  have u29 := forceTrue (fun h => c733 left right u25 u2 h)
  have u30 := forceTrue (fun h => c712 left right u6 u26 h)
  have u31 := forceFalse (fun h => c393 left right h u18 u26)
  have u32 := forceTrue (fun h => c185 left right u3 u28 h)
  have u33 := forceFalse (fun h => c469 left right u29 h u13)
  have u34 := forceFalse (fun h => c70 left right u32 u6 h)
  have u35 := forceTrue (fun h => c736 left right u5 h u33)
  have u36 := forceFalse (fun h => c1020 left right h u35 u34 u33 u32 u31 u30 u29 u27 u21 u20 u3)
  exact c290 left right u17 u28 u36

private theorem c1022 : before m (9, 15) = false → before m (2, 12) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c171 left right h h1 u0)
  have u3 := forceFalse (fun h => c1021 left right h h1)
  have u4 := forceTrue (fun h => c822 left right h u3 u2)
  have u5 := forceTrue (fun h => c1018 left right h h1)
  have u6 := forceTrue (fun h => c196 left right u5 h1 h)
  have u7 := forceFalse (fun h => c248 left right h u3 u2)
  have u8 := forceTrue (fun h => c706 left right u6 h u7)
  have u9 := forceTrue (fun h => c720 left right u8 u4 h)
  have u10 := forceFalse (fun h => c80 left right h u1 u2)
  have u11 := forceFalse (fun h => c208 left right u1 h h0)
  have u12 := forceFalse (fun h => c349 left right h h0 u10)
  have u13 := forceTrue (fun h => c712 left right u6 u11 h)
  have u14 := forceTrue (fun h => c848 left right u12 u7 h)
  exact c61 left right u14 u13 u9

private theorem c1023 : before m (5, 10) = false → before m (2, 12) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceTrue (fun h => c1018 left right h h1)
  have u3 := forceTrue (fun h => c1022 left right h h1)
  have u4 := forceTrue (fun h => c182 left right u2 u3 h)
  have u5 := forceTrue (fun h => c194 left right u2 h1 h)
  have u6 := forceTrue (fun h => c196 left right u2 h1 h)
  have u7 := forceFalse (fun h => c171 left right h h1 u0)
  have u8 := forceFalse (fun h => c1021 left right h h1)
  have u9 := forceFalse (fun h => c248 left right h u8 u7)
  have u10 := forceTrue (fun h => c1015 left right h u3 u9 u6)
  have u11 := forceFalse (fun h => c105 left right h u10 u5)
  have u12 := forceTrue (fun h => c322 left right u4 h u11)
  have u13 := forceFalse (fun h => c260 left right h u8 u7)
  have u14 := forceTrue (fun h => c340 left right u10 h u13)
  have u15 := forceTrue (fun h => c185 left right u2 u14 h)
  have u16 := forceFalse (fun h => c62 left right u15 h u11)
  have u17 := forceTrue (fun h => c326 left right u12 h u16)
  have u18 := forceTrue (fun h => c706 left right u6 h u9)
  have u19 := forceFalse (fun h => c541 left right h h1 u1)
  have u20 := forceTrue (fun h => c513 left right u17 h0 h)
  have u21 := forceFalse (fun h => c434 left right u20 h u1)
  have u22 := forceFalse (fun h => c595 left right h u21 u19)
  have u23 := forceTrue (fun h => c737 left right u5 u21 h)
  have u24 := forceTrue (fun h => c722 left right u18 u21 h)
  have u25 := forceTrue (fun h => c588 left right u23 u22 h)
  exact c450 left right u24 u25 h0

private theorem c1024 : before m (2, 12) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c171 left right h h0 u1)
  have u3 := forceFalse (fun h => c93 left right h u0 u2)
  have u4 := forceFalse (fun h => c80 left right h u0 u2)
  have u5 := forceTrue (fun h => c1018 left right h h0)
  have u6 := forceTrue (fun h => c193 left right u5 h0 h)
  have u7 := forceTrue (fun h => c1023 left right h h0)
  have u8 := forceFalse (fun h => c276 left right h u7 u6)
  have u9 := forceFalse (fun h => c180 left right u5 h u8)
  have u10 := forceFalse (fun h => c619 left right h u9 u3)
  have u11 := forceTrue (fun h => c838 left right h u9 u4)
  exact c654 left right u11 u10 u1

private theorem c1025 : before m (2, 16) = true → before m (2, 8) = false → before m (16, 17) = true → before m (8, 18) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c1024 left right h)
  have u1 := forceTrue (fun h => c703 left right h0 u0 h)
  have u2 := forceTrue (fun h => c71 left right h2 h0 h)
  have u3 := forceTrue (fun h => c624 left right u1 h h3)
  exact c657 left right u3 u2 h1

private theorem c1026 : before m (2, 9) = true → before m (2, 7) = false → before m (5, 10) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceFalse (fun h => c1024 left right h)
  have u4 := forceTrue (fun h => c829 left right h1 h u0)
  have u5 := forceTrue (fun h => c422 left right u4 h2 h)
  have u6 := forceFalse (fun h => c358 left right h h0 u1)
  have u7 := forceFalse (fun h => c484 left right h h0 u1)
  have u8 := forceTrue (fun h => c738 left right h0 u3 h)
  have u9 := forceFalse (fun h => c160 left right h u5 u7)
  have u10 := forceFalse (fun h => c197 left right u8 h u9)
  have u11 := forceFalse (fun h => c93 left right h u2 u9)
  have u12 := forceTrue (fun h => c214 left right u2 h u9)
  have u13 := forceTrue (fun h => c215 left right u2 h u9)
  have u14 := forceTrue (fun h => c426 left right u4 u12 h)
  have u15 := forceTrue (fun h => c192 left right u8 u13 h)
  have u16 := forceFalse (fun h => c543 left right h u14 u10)
  have u17 := forceTrue (fun h => c688 left right u15 h1 h)
  have u18 := forceFalse (fun h => c595 left right h h1 u16)
  have u19 := forceTrue (fun h => c558 left right u17 u18 h)
  have u20 := forceTrue (fun h => c440 left right u19 h2 h)
  have u21 := forceTrue (fun h => c188 left right u8 u20 h)
  have u22 := forceFalse (fun h => c519 left right u20 h u3)
  have u23 := forceFalse (fun h => c1025 left right h u22 u21 u6)
  have u24 := forceFalse (fun h => c245 left right h u13 u23)
  have u25 := forceTrue (fun h => c694 left right u15 u23 h)
  have u26 := forceTrue (fun h => c239 left right u25 u24 h)
  have u27 := forceFalse (fun h => c116 left right h u25 u24)
  exact c115 left right u26 u27 u11

private theorem c1027 : before m (12, 18) = false → before m (12, 17) = true → before m (2, 16) = false → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c93 left right h u0 h0)
  have u2 := forceTrue (fun h => c215 left right u0 h h0)
  have u3 := forceTrue (fun h => c192 left right h1 u2 h)
  have u4 := forceFalse (fun h => c245 left right h u2 h2)
  have u5 := forceTrue (fun h => c694 left right u3 h2 h)
  have u6 := forceTrue (fun h => c239 left right u5 u4 h)
  have u7 := forceFalse (fun h => c116 left right h u5 u4)
  exact c115 left right u6 u7 u1

private theorem c1028 : before m (8, 18) = false → before m (5, 18) = true → before m (2, 15) = false → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c212 left right u0 h h2)
  have u2 := forceFalse (fun h => c386 left right h h2 h0)
  have u3 := forceTrue (fun h => c216 left right u0 h u2)
  have u4 := forceTrue (fun h => c489 left right h1 h h0)
  exact c517 left right u4 u3 u1

private theorem c1029 : before m (10, 15) = true → before m (9, 16) = false → before m (12, 18) = true → before m (7, 10) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceFalse (fun h => c167 left right h2 h u1)
  have u4 := forceFalse (fun h => c212 left right u2 h u3)
  have u5 := forceTrue (fun h => c834 left right u3 h u0)
  have u6 := forceTrue (fun h => c96 left right u5 h0 h)
  have u7 := forceFalse (fun h => c83 left right h h0 h3)
  have u8 := forceTrue (fun h => c614 left right u6 u4 h)
  have u9 := forceFalse (fun h => c316 left right h h1 u7)
  exact c152 left right h2 u8 u9

private theorem c1030 : before m (5, 12) = true → before m (12, 18) = true → before m (4, 9) = true → before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceFalse (fun h => c944 left right h)
  have u3 := forceFalse (fun h => c167 left right h1 h u1)
  have u4 := forceFalse (fun h => c212 left right u0 h u3)
  have u5 := forceFalse (fun h => c453 left right h3 h u1)
  have u6 := forceTrue (fun h => c829 left right u5 h u2)
  have u7 := forceTrue (fun h => c422 left right u6 h4 h)
  have u8 := forceTrue (fun h => c160 left right h1 u7 h)
  have u9 := forceTrue (fun h => c1028 left right h u8 u3)
  have u10 := forceFalse (fun h => c353 left right u9 h u4)
  have u11 := forceTrue (fun h => c216 left right u0 u10 h)
  have u12 := forceTrue (fun h => c161 left right h1 h0 h)
  have u13 := forceTrue (fun h => c162 left right h1 h0 h)
  have u14 := forceTrue (fun h => c755 left right u12 h u1)
  have u15 := forceTrue (fun h => c761 left right u12 h u1)
  have u16 := forceFalse (fun h => c43 left right u13 h u2)
  have u17 := forceFalse (fun h => c344 left right h h2 u14)
  have u18 := forceTrue (fun h => c531 left right h4 u15 h)
  have u19 := forceFalse (fun h => c328 left right h u17 u16)
  have u20 := forceFalse (fun h => c1029 left right h u19 h1 h3)
  have u21 := forceTrue (fun h => c388 left right u11 h u20)
  have u22 := forceTrue (fun h => c409 left right u21 h3 h)
  have u23 := forceFalse (fun h => c156 left right h1 u22 h)
  have u24 := forceFalse (fun h => c442 left right u22 h u4)
  exact c799 left right u18 u23 u24

private theorem c1031 : before m (12, 18) = true → before m (16, 17) = true → before m (2, 16) = false → before m (4, 9) = true → before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceFalse (fun h => c944 left right h)
  have u3 := forceTrue (fun h => c69 left right h1 h3 h)
  have u4 := forceFalse (fun h => c453 left right h4 h u1)
  have u5 := forceTrue (fun h => c829 left right u4 h u2)
  have u6 := forceTrue (fun h => c422 left right u5 h5 h)
  have u7 := forceFalse (fun h => c167 left right h0 h u1)
  have u8 := forceTrue (fun h => c160 left right h0 u6 h)
  have u9 := forceTrue (fun h => c834 left right u7 h u2)
  have u10 := forceFalse (fun h => c212 left right u0 h u7)
  have u11 := forceTrue (fun h => c1028 left right h u8 u7)
  have u12 := forceFalse (fun h => c353 left right u11 h u10)
  have u13 := forceTrue (fun h => c216 left right u0 u12 h)
  have u14 := forceFalse (fun h => c1030 left right h h0 h3 h4 h5)
  have u15 := forceFalse (fun h => c440 left right h h5 u14)
  have u16 := forceTrue (fun h => c558 left right u3 h u15)
  have u17 := forceFalse (fun h => c409 left right h h4 u15)
  have u18 := forceTrue (fun h => c595 left right u16 u4 h)
  have u19 := forceTrue (fun h => c388 left right u13 u17 h)
  have u20 := forceTrue (fun h => c96 left right u9 u19 h)
  have u21 := forceTrue (fun h => c1029 left right u19 h h0 h4)
  have u22 := forceTrue (fun h => c614 left right u20 u10 h)
  have u23 := forceTrue (fun h => c65 left right h1 u21 h)
  have u24 := forceTrue (fun h => c152 left right h0 u22 h)
  have u25 := forceTrue (fun h => c543 left right u18 u23 h)
  have u26 := forceTrue (fun h => c313 left right u24 h2 h)
  have u27 := forceTrue (fun h => c755 left right u25 h u1)
  have u28 := forceFalse (fun h => c43 left right u26 h u2)
  have u29 := forceFalse (fun h => c344 left right h h3 u27)
  exact c328 left right u21 u29 u28

private theorem c1032 : before m (16, 17) = true → before m (2, 16) = false → before m (4, 9) = true → before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c1024 left right h)
  have u3 := forceFalse (fun h => c453 left right h3 h u0)
  have u4 := forceTrue (fun h => c829 left right u3 h u1)
  have u5 := forceTrue (fun h => c422 left right u4 h4 h)
  have u6 := forceFalse (fun h => c1031 left right h h0 h1 h2 h3 h4)
  have u7 := forceFalse (fun h => c1027 left right u6 h h1)
  have u8 := forceTrue (fun h => c503 left right u5 h u7)
  have u9 := forceTrue (fun h => c75 left right h0 h u7)
  have u10 := forceTrue (fun h => c77 left right h0 h u7)
  have u11 := forceFalse (fun h => c344 left right u8 h2 h)
  have u12 := forceTrue (fun h => c792 left right u9 h u2)
  have u13 := forceFalse (fun h => c519 left right u10 h u2)
  have u14 := forceFalse (fun h => c804 left right h u11 u3)
  exact c803 left right u12 u14 u13

private theorem c1033 : before m (12, 18) = false → before m (16, 17) = false → before m (2, 16) = false → before m (4, 9) = true → before m (5, 17) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceTrue (fun h => c215 left right u0 h h0)
  have u2 := forceFalse (fun h => c1027 left right h0 h h2)
  have u3 := forceFalse (fun h => c245 left right h u1 h2)
  have u4 := forceFalse (fun h => c103 left right h u0 u2)
  have u5 := forceTrue (fun h => c503 left right h4 h u2)
  have u6 := forceTrue (fun h => c823 left right h u3 h1)
  have u7 := forceFalse (fun h => c239 left right h u3 u4)
  have u8 := forceFalse (fun h => c344 left right u5 h3 h)
  have u9 := forceTrue (fun h => c795 left right u6 u8 h)
  have u10 := forceTrue (fun h => c502 left right h4 h u7)
  exact c504 left right u10 u9 h2

private theorem c1034 : before m (2, 16) = false → before m (4, 9) = true → before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c944 left right h)
  have u3 := forceFalse (fun h => c453 left right h2 h u0)
  have u4 := forceTrue (fun h => c829 left right u3 h u2)
  have u5 := forceTrue (fun h => c422 left right u4 h3 h)
  have u6 := forceFalse (fun h => c1032 left right h h0 h1 h2 h3)
  have u7 := forceTrue (fun h => c1033 left right h u6 h0 h1 u5)
  have u8 := forceFalse (fun h => c167 left right u7 h u0)
  have u9 := forceTrue (fun h => c160 left right u7 u5 h)
  have u10 := forceFalse (fun h => c1030 left right h u7 h1 h2 h3)
  have u11 := forceTrue (fun h => c834 left right u8 h u2)
  have u12 := forceFalse (fun h => c212 left right u1 h u8)
  have u13 := forceTrue (fun h => c1028 left right h u9 u8)
  have u14 := forceFalse (fun h => c440 left right h h3 u10)
  have u15 := forceTrue (fun h => c501 left right u5 u10 h)
  have u16 := forceFalse (fun h => c353 left right u13 h u12)
  have u17 := forceFalse (fun h => c409 left right h h2 u14)
  have u18 := forceTrue (fun h => c377 left right u15 h u6)
  have u19 := forceTrue (fun h => c216 left right u1 u16 h)
  have u20 := forceTrue (fun h => c388 left right u19 u17 h)
  have u21 := forceTrue (fun h => c397 left right u18 h3 h)
  have u22 := forceTrue (fun h => c96 left right u11 u20 h)
  have u23 := forceTrue (fun h => c516 left right u21 u10 h)
  have u24 := forceTrue (fun h => c614 left right u22 u12 h)
  have u25 := forceFalse (fun h => c129 left right h u23 u2)
  have u26 := forceTrue (fun h => c152 left right u7 u24 h)
  have u27 := forceFalse (fun h => c57 left right h u25 u6)
  exact c313 left right u26 h0 u27

private theorem c1035 : before m (2, 16) = true → before m (2, 7) = false → before m (5, 10) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c1024 left right h)
  have u2 := forceFalse (fun h => c1026 left right h h1 h2)
  have u3 := forceFalse (fun h => c540 left right h h0 u0)
  have u4 := forceTrue (fun h => c705 left right h0 u1 h)
  have u5 := forceTrue (fun h => c704 left right h0 u1 h)
  have u6 := forceFalse (fun h => c72 left right h h0 u2)
  have u7 := forceFalse (fun h => c595 left right h h1 u3)
  have u8 := forceFalse (fun h => c188 left right u4 h u6)
  have u9 := forceTrue (fun h => c565 left right u5 u7 h)
  exact c440 left right u9 h2 u8

private theorem c1036 : before m (5, 12) = false → before m (16, 17) = false → before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceFalse (fun h => c453 left right h2 h u0)
  have u4 := forceFalse (fun h => c1035 left right h u3 h3)
  have u5 := forceTrue (fun h => c829 left right u3 h u1)
  have u6 := forceTrue (fun h => c422 left right u5 h3 h)
  have u7 := forceFalse (fun h => c440 left right h h3 h0)
  have u8 := forceTrue (fun h => c501 left right u6 h0 h)
  have u9 := forceFalse (fun h => c640 left right h u3 u7)
  have u10 := forceFalse (fun h => c409 left right h h2 u7)
  have u11 := forceFalse (fun h => c369 left right u8 h u9)
  have u12 := forceTrue (fun h => c377 left right u8 h h1)
  have u13 := forceTrue (fun h => c216 left right u2 u11 h)
  have u14 := forceTrue (fun h => c397 left right u12 h3 h)
  have u15 := forceTrue (fun h => c408 left right u12 u10 h)
  have u16 := forceTrue (fun h => c388 left right u13 u10 h)
  have u17 := forceTrue (fun h => c516 left right u14 h0 h)
  have u18 := forceTrue (fun h => c262 left right u15 h h1)
  have u19 := forceFalse (fun h => c129 left right h u17 u1)
  have u20 := forceFalse (fun h => c245 left right u18 h u4)
  have u21 := forceFalse (fun h => c57 left right h u19 h1)
  have u22 := forceTrue (fun h => c834 left right u20 h u1)
  have u23 := forceTrue (fun h => c215 left right u2 u20 h)
  have u24 := forceFalse (fun h => c313 left right h u4 u21)
  have u25 := forceTrue (fun h => c96 left right u22 u16 h)
  have u26 := forceFalse (fun h => c152 left right u23 h u24)
  exact c614 left right u25 u9 u26

private theorem c1037 : before m (7, 12) = false → before m (13, 16) = true → before m (12, 13) = false → before m (1, 17) = true → before m (8, 15) = true → before m (4, 17) = false → before m (2, 16) = false → before m (7, 10) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c1024 left right h)
  have u3 := forceFalse (fun h => c453 left right h7 h u0)
  have u4 := forceFalse (fun h => c640 left right h u3 h0)
  have u5 := forceFalse (fun h => c409 left right h h7 h0)
  have u6 := forceFalse (fun h => c610 left right h u4 h5)
  have u7 := forceTrue (fun h => c388 left right h4 u5 h)
  have u8 := forceFalse (fun h => c96 left right h u7 u6)
  have u9 := forceTrue (fun h => c768 left right h3 h u6)
  have u10 := forceTrue (fun h => c834 left right h u8 u1)
  have u11 := forceTrue (fun h => c792 left right u9 h u2)
  have u12 := forceFalse (fun h => c245 left right h u10 h6)
  have u13 := forceFalse (fun h => c405 left right h u11 h2)
  have u14 := forceFalse (fun h => c141 left right h1 h u12)
  exact c390 left right h4 u13 u14

private theorem c1038 : before m (2, 15) = true → before m (14, 17) = false → before m (2, 16) = false → before m (5, 17) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c1024 left right h)
  have u2 := forceFalse (fun h => c167 left right h h0 u0)
  have u3 := forceFalse (fun h => c245 left right h h0 h2)
  have u4 := forceFalse (fun h => c239 left right h u3 h1)
  have u5 := forceFalse (fun h => c269 left right h u1 u4)
  have u6 := forceTrue (fun h => c502 left right h3 h u4)
  have u7 := forceTrue (fun h => c833 left right h u5 u2)
  exact c504 left right u6 u7 h2

private theorem c1039 : before m (16, 17) = false → before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceFalse (fun h => c1024 left right h)
  have u3 := forceTrue (fun h => c1008 left right h)
  have u4 := forceFalse (fun h => c453 left right h1 h u1)
  have u5 := forceFalse (fun h => c1035 left right h u4 h2)
  have u6 := forceFalse (fun h => c1034 left right u5 h h1 h2)
  have u7 := forceTrue (fun h => c829 left right u4 h u0)
  have u8 := forceTrue (fun h => c422 left right u7 h2 h)
  have u9 := forceTrue (fun h => c1036 left right h h0 h1 h2)
  have u10 := forceFalse (fun h => c188 left right h u9 h0)
  have u11 := forceFalse (fun h => c519 left right u9 h u2)
  have u12 := forceFalse (fun h => c103 left right h u3 u10)
  have u13 := forceTrue (fun h => c213 left right u3 h u10)
  have u14 := forceFalse (fun h => c559 left right h u6 u10)
  have u15 := forceTrue (fun h => c784 left right u13 u11 h)
  have u16 := forceTrue (fun h => c426 left right u7 u13 h)
  have u17 := forceFalse (fun h => c218 left right h u16 u10)
  have u18 := forceTrue (fun h => c531 left right h2 u16 h)
  have u19 := forceTrue (fun h => c781 left right u16 h h0)
  have u20 := forceTrue (fun h => c1037 left right h u19 u17 u16 u15 u14 u5 h1)
  have u21 := forceFalse (fun h => c1038 left right h u12 u5 u8)
  have u22 := forceTrue (fun h => c215 left right u3 u21 h)
  have u23 := forceFalse (fun h => c212 left right u3 h u21)
  have u24 := forceFalse (fun h => c156 left right u22 u20 h)
  have u25 := forceFalse (fun h => c442 left right u20 h u23)
  exact c799 left right u18 u24 u25

private theorem c1042 : before m (1, 17) = true → before m (1, 12) = false → before m (2, 15) = false → before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceTrue (fun h => c215 left right u2 h2 h)
  have u4 := forceFalse (fun h => c165 left right u3 h u0)
  have u5 := forceTrue (fun h => c834 left right h2 h u1)
  have u6 := forceFalse (fun h => c212 left right u2 h h2)
  have u7 := forceFalse (fun h => c453 left right h3 h u0)
  have u8 := forceTrue (fun h => c829 left right u7 h u1)
  have u9 := forceTrue (fun h => c422 left right u8 h4 h)
  have u10 := forceTrue (fun h => c160 left right u3 u9 h)
  have u11 := forceTrue (fun h => c1028 left right h u10 h2)
  have u12 := forceFalse (fun h => c353 left right u11 h u6)
  have u13 := forceTrue (fun h => c216 left right u2 u12 h)
  have u14 := forceTrue (fun h => c98 left right u5 u13 h)
  have u15 := forceFalse (fun h => c370 left right u14 h u4)
  have u16 := forceFalse (fun h => c158 left right u3 h u0)
  have u17 := forceTrue (fun h => c1039 left right h h3 h4)
  have u18 := forceFalse (fun h => c1035 left right h u7 h4)
  have u19 := forceFalse (fun h => c1034 left right u18 h h3 h4)
  have u20 := forceTrue (fun h => c531 left right h4 h0 h)
  have u21 := forceTrue (fun h => c768 left right h0 h1 h)
  have u22 := forceTrue (fun h => c610 left right u21 u6 h)
  have u23 := forceTrue (fun h => c614 left right u21 u6 h)
  have u24 := forceTrue (fun h => c152 left right u3 u23 h)
  have u25 := forceFalse (fun h => c307 left right u24 h u1)
  have u26 := forceTrue (fun h => c313 left right u24 u18 h)
  have u27 := forceTrue (fun h => c314 left right u24 h u1)
  have u28 := forceFalse (fun h => c458 left right h u18 u25)
  have u29 := forceFalse (fun h => c656 left right h u12 u25)
  have u30 := forceFalse (fun h => c59 left right u17 h u27)
  have u31 := forceFalse (fun h => c47 left right u26 h u29)
  have u32 := forceTrue (fun h => c378 left right u14 h u30)
  have u33 := forceTrue (fun h => c392 left right u32 u20 h)
  have u34 := forceTrue (fun h => c788 left right u33 h1 h)
  have u35 := forceFalse (fun h => c244 left right h u34 u31)
  have u36 := forceTrue (fun h => c627 left right u34 u6 h)
  have u37 := forceFalse (fun h => c431 left right h u15 u35)
  have u38 := forceTrue (fun h => c210 left right u2 u36 h)
  have u39 := forceFalse (fun h => c157 left right u3 h u37)
  have u40 := forceTrue (fun h => c460 left right u38 u16 h)
  have u41 := forceTrue (fun h => c558 left right u22 h u39)
  have u42 := forceTrue (fun h => c1029 left right u40 h u3 h3)
  have u43 := forceTrue (fun h => c597 left right u41 h u35)
  have u44 := forceFalse (fun h => c323 left right u42 h u28)
  exact c581 left right u43 u19 u44

private theorem c1043 : before m (1, 17) = false → before m (2, 15) = false → before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c960 left right h)
  have u3 := forceFalse (fun h => c212 left right u1 h h1)
  have u4 := forceFalse (fun h => c453 left right h2 h u2)
  have u5 := forceTrue (fun h => c829 left right u4 h u0)
  have u6 := forceTrue (fun h => c422 left right u5 h3 h)
  have u7 := forceTrue (fun h => c215 left right u1 h1 h)
  have u8 := forceTrue (fun h => c160 left right u7 u6 h)
  have u9 := forceTrue (fun h => c1028 left right h u8 h1)
  have u10 := forceFalse (fun h => c353 left right u9 h u3)
  have u11 := forceTrue (fun h => c216 left right u1 u10 h)
  have u12 := forceTrue (fun h => c1039 left right h h2 h3)
  have u13 := forceFalse (fun h => c761 left right h h0 u2)
  have u14 := forceFalse (fun h => c65 left right u12 h h0)
  have u15 := forceFalse (fun h => c161 left right u7 h u13)
  have u16 := forceFalse (fun h => c1029 left right h u14 u7 h2)
  have u17 := forceFalse (fun h => c440 left right h h3 u15)
  have u18 := forceTrue (fun h => c388 left right u11 h u16)
  exact c409 left right u18 h2 u17

private theorem c1044 : before m (2, 15) = false → before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceFalse (fun h => c1024 left right h)
  have u4 := forceFalse (fun h => c453 left right h1 h u1)
  have u5 := forceTrue (fun h => c829 left right u4 h u0)
  have u6 := forceTrue (fun h => c422 left right u5 h2 h)
  have u7 := forceTrue (fun h => c834 left right h0 h u0)
  have u8 := forceTrue (fun h => c215 left right u2 h0 h)
  have u9 := forceFalse (fun h => c212 left right u2 h h0)
  have u10 := forceFalse (fun h => c158 left right u8 h u1)
  have u11 := forceTrue (fun h => c160 left right u8 u6 h)
  have u12 := forceFalse (fun h => c485 left right u11 h u1)
  have u13 := forceTrue (fun h => c1028 left right h u11 h0)
  have u14 := forceFalse (fun h => c353 left right u13 h u9)
  have u15 := forceTrue (fun h => c216 left right u2 u14 h)
  have u16 := forceTrue (fun h => c1043 left right h h0 h1 h2)
  have u17 := forceTrue (fun h => c1042 left right u16 h h0 h1 h2)
  have u18 := forceTrue (fun h => c792 left right u17 h u3)
  have u19 := forceTrue (fun h => c790 left right u17 h u9)
  have u20 := forceTrue (fun h => c794 left right u17 h u9)
  have u21 := forceTrue (fun h => c172 left right u8 u17 h)
  have u22 := forceTrue (fun h => c803 left right u18 h u12)
  have u23 := forceFalse (fun h => c42 left right u21 h u20)
  have u24 := forceFalse (fun h => c156 left right u8 h u22)
  have u25 := forceFalse (fun h => c409 left right h h1 u24)
  have u26 := forceTrue (fun h => c388 left right u15 u25 h)
  have u27 := forceTrue (fun h => c96 left right u7 u26 h)
  have u28 := forceTrue (fun h => c1029 left right u26 h u8 h1)
  have u29 := forceTrue (fun h => c610 left right u27 u9 h)
  have u30 := forceTrue (fun h => c329 left right u28 h u23)
  have u31 := forceTrue (fun h => c558 left right u29 h u24)
  have u32 := forceFalse (fun h => c917 left right u30 u10 u19 h)
  exact c597 left right u31 u32 u23

private theorem c1045 : before m (7, 10) = true → before m (5, 10) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceFalse (fun h => c453 left right h0 h u1)
  have u4 := forceTrue (fun h => c829 left right u3 h u0)
  have u5 := forceTrue (fun h => c422 left right u4 h1 h)
  have u6 := forceFalse (fun h => c1035 left right h u3 h1)
  have u7 := forceTrue (fun h => c1044 left right h h0 h1)
  have u8 := forceFalse (fun h => c167 left right h u7 u1)
  have u9 := forceTrue (fun h => c1038 left right u7 h u6 u5)
  have u10 := forceFalse (fun h => c1027 left right u8 h u6)
  exact c103 left right u9 u2 u10

private theorem c1046 : before m (2, 16) = false → before m (5, 17) = true → before m (2, 15) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c167 left right h h2 u0)
  have u3 := forceTrue (fun h => c1038 left right h2 h h0 h1)
  have u4 := forceFalse (fun h => c1027 left right u2 h h0)
  exact c103 left right u3 u1 u4

private theorem c1047 : before m (2, 16) = true → before m (12, 18) = false → before m (5, 10) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c1024 left right h)
  have u1 := forceTrue (fun h => c705 left right h0 u0 h)
  have u2 := forceTrue (fun h => c703 left right h0 u0 h)
  have u3 := forceTrue (fun h => c1035 left right h0 h h2)
  have u4 := forceTrue (fun h => c189 left right u1 u2 h)
  have u5 := forceFalse (fun h => c634 left right h u3 u0)
  exact c616 left right u4 u5 h1

private theorem c1048 : before m (2, 15) = true → before m (5, 10) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c1024 left right h)
  have u3 := forceFalse (fun h => c944 left right h)
  have u4 := forceFalse (fun h => c167 left right h h0 u0)
  have u5 := forceFalse (fun h => c1047 left right h u4 h1)
  have u6 := forceFalse (fun h => c245 left right h h0 u5)
  have u7 := forceFalse (fun h => c1027 left right u4 h u5)
  have u8 := forceFalse (fun h => c1046 left right u5 h h0)
  have u9 := forceFalse (fun h => c103 left right h u1 u7)
  have u10 := forceFalse (fun h => c749 left right h u2 u7)
  have u11 := forceFalse (fun h => c422 left right h h1 u8)
  have u12 := forceFalse (fun h => c239 left right h u6 u9)
  have u13 := forceTrue (fun h => c829 left right h u11 u3)
  have u14 := forceFalse (fun h => c694 left right h u5 u12)
  have u15 := forceTrue (fun h => c530 left right h1 u13 h)
  have u16 := forceFalse (fun h => c602 left right h u13 u14)
  have u17 := forceTrue (fun h => c734 left right u15 u10 h)
  exact c654 left right u17 u16 u3

private theorem c1049 : before m (5, 17) = false → before m (5, 10) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceFalse (fun h => c1024 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceFalse (fun h => c1048 left right h h1)
  have u4 := forceFalse (fun h => c212 left right u2 h u3)
  have u5 := forceTrue (fun h => c834 left right u3 h u0)
  have u6 := forceFalse (fun h => c1045 left right h h1)
  have u7 := forceTrue (fun h => c533 left right h1 h u6)
  have u8 := forceFalse (fun h => c422 left right h h1 h0)
  have u9 := forceFalse (fun h => c611 left right h u4 h0)
  have u10 := forceTrue (fun h => c829 left right h u8 u0)
  have u11 := forceFalse (fun h => c654 left right h u9 u0)
  have u12 := forceFalse (fun h => c96 left right u5 h u9)
  have u13 := forceTrue (fun h => c530 left right h1 u10 h)
  have u14 := forceTrue (fun h => c537 left right u7 u10 h)
  have u15 := forceFalse (fun h => c529 left right h1 h u11)
  have u16 := forceTrue (fun h => c734 left right u13 h u11)
  have u17 := forceFalse (fun h => c519 left right h u14 u1)
  have u18 := forceTrue (fun h => c216 left right u2 u15 h)
  have u19 := forceFalse (fun h => c301 left right h h1 u16)
  have u20 := forceTrue (fun h => c389 left right u18 h u12)
  have u21 := forceFalse (fun h => c516 left right h u17 u19)
  exact c397 left right u20 h1 u21

private theorem c1051 : before m (4, 11) = false → before m (5, 10) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c960 left right h)
  have u3 := forceFalse (fun h => c1024 left right h)
  have u4 := forceFalse (fun h => c1048 left right h h1)
  have u5 := forceTrue (fun h => c215 left right u1 u4 h)
  have u6 := forceFalse (fun h => c166 left right u5 h u2)
  have u7 := forceFalse (fun h => c212 left right u1 h u4)
  have u8 := forceFalse (fun h => c1045 left right h h1)
  have u9 := forceTrue (fun h => c1049 left right h h1)
  have u10 := forceTrue (fun h => c160 left right u5 u9 h)
  have u11 := forceFalse (fun h => c486 left right u10 h u2)
  have u12 := forceFalse (fun h => c751 left right h u11 u8)
  have u13 := forceTrue (fun h => c826 left right u12 h u0)
  have u14 := forceTrue (fun h => c614 left right u13 u7 h)
  have u15 := forceTrue (fun h => c152 left right u5 u14 h)
  have u16 := forceTrue (fun h => c313 left right u15 u6 h)
  have u17 := forceTrue (fun h => c314 left right u15 h u0)
  have u18 := forceTrue (fun h => c208 left right u1 u17 h)
  have u19 := forceFalse (fun h => c36 left right u16 h u18)
  have u20 := forceFalse (fun h => c304 left right h u13 u7)
  have u21 := forceTrue (fun h => c610 left right u13 u7 h)
  have u22 := forceTrue (fun h => c560 left right u21 h u20)
  have u23 := forceTrue (fun h => c583 left right u22 h u8)
  have u24 := forceFalse (fun h => c307 left right u15 h u0)
  have u25 := forceTrue (fun h => c589 left right u23 h u24)
  have u26 := forceTrue (fun h => c597 left right u25 h0 h)
  have u27 := forceTrue (fun h => c596 left right u25 h0 h)
  have u28 := forceTrue (fun h => c241 left right u26 u17 h)
  have u29 := forceFalse (fun h => c264 left right u27 h u3)
  have u30 := forceTrue (fun h => c327 left right u28 h u19)
  exact c508 left right u30 u4 u29

private theorem c1052 : before m (11, 16) = true → before m (5, 10) = true → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceFalse (fun h => c944 left right h)
  have u3 := forceTrue (fun h => c1051 left right h h1)
  have u4 := forceFalse (fun h => c1045 left right h h1)
  have u5 := forceFalse (fun h => c1048 left right h h1)
  have u6 := forceTrue (fun h => c215 left right u0 u5 h)
  have u7 := forceTrue (fun h => c1049 left right h h1)
  have u8 := forceTrue (fun h => c160 left right u6 u7 h)
  have u9 := forceFalse (fun h => c486 left right u8 h u1)
  have u10 := forceFalse (fun h => c751 left right h u9 u4)
  have u11 := forceTrue (fun h => c826 left right u10 h u2)
  have u12 := forceFalse (fun h => c166 left right u6 h u1)
  have u13 := forceFalse (fun h => c212 left right u0 h u5)
  have u14 := forceTrue (fun h => c614 left right u11 u13 h)
  have u15 := forceTrue (fun h => c152 left right u6 u14 h)
  have u16 := forceTrue (fun h => c313 left right u15 u12 h)
  have u17 := forceTrue (fun h => c1028 left right h u8 u5)
  have u18 := forceFalse (fun h => c353 left right u17 h u13)
  have u19 := forceFalse (fun h => c307 left right u15 h u2)
  have u20 := forceFalse (fun h => c656 left right h u18 u19)
  have u21 := forceFalse (fun h => c47 left right u16 h u20)
  have u22 := forceTrue (fun h => c618 left right u11 u21 h)
  have u23 := forceTrue (fun h => c314 left right u15 h u2)
  have u24 := forceTrue (fun h => c487 left right u8 h u2)
  have u25 := forceTrue (fun h => c241 left right h0 u23 h)
  have u26 := forceFalse (fun h => c42 left right u16 h0 h)
  have u27 := forceTrue (fun h => c65 left right u22 u25 h)
  have u28 := forceFalse (fun h => c578 left right u3 h u26)
  exact c538 left right u24 u27 u28

private theorem c1053 : before m (7, 10) = false → before m (5, 10) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c960 left right h)
  have u3 := forceTrue (fun h => c533 left right h1 h h0)
  have u4 := forceFalse (fun h => c1048 left right h h1)
  have u5 := forceTrue (fun h => c215 left right u1 u4 h)
  have u6 := forceFalse (fun h => c212 left right u1 h u4)
  have u7 := forceFalse (fun h => c166 left right u5 h u2)
  have u8 := forceFalse (fun h => c165 left right u5 h u2)
  have u9 := forceTrue (fun h => c1049 left right h h1)
  have u10 := forceTrue (fun h => c160 left right u5 u9 h)
  have u11 := forceFalse (fun h => c486 left right u10 h u2)
  have u12 := forceTrue (fun h => c1028 left right h u10 u4)
  have u13 := forceFalse (fun h => c751 left right h u11 h0)
  have u14 := forceFalse (fun h => c353 left right u12 h u6)
  have u15 := forceTrue (fun h => c826 left right u13 h u0)
  have u16 := forceTrue (fun h => c610 left right u15 u6 h)
  have u17 := forceFalse (fun h => c304 left right h u15 u6)
  have u18 := forceTrue (fun h => c614 left right u15 u6 h)
  have u19 := forceTrue (fun h => c560 left right u16 h u17)
  have u20 := forceFalse (fun h => c555 left right u16 h u8)
  have u21 := forceTrue (fun h => c152 left right u5 u18 h)
  have u22 := forceTrue (fun h => c583 left right u19 h h0)
  have u23 := forceFalse (fun h => c307 left right u21 h u0)
  have u24 := forceTrue (fun h => c313 left right u21 u7 h)
  have u25 := forceTrue (fun h => c314 left right u21 h u0)
  have u26 := forceFalse (fun h => c656 left right h u14 u23)
  have u27 := forceFalse (fun h => c43 left right u24 h u0)
  have u28 := forceTrue (fun h => c208 left right u1 u25 h)
  have u29 := forceFalse (fun h => c585 left right u22 h u26)
  have u30 := forceFalse (fun h => c1052 left right h h1)
  have u31 := forceTrue (fun h => c837 left right u14 h u30)
  have u32 := forceTrue (fun h => c412 left right u31 u3 h)
  have u33 := forceTrue (fun h => c795 left right u32 h u20)
  have u34 := forceFalse (fun h => c344 left right h u22 u33)
  have u35 := forceTrue (fun h => c587 left right u22 u33 h)
  have u36 := forceTrue (fun h => c332 left right u28 u34 h)
  have u37 := forceTrue (fun h => c340 left right u25 u34 h)
  have u38 := forceFalse (fun h => c328 left right h u34 u27)
  have u39 := forceFalse (fun h => c143 left right h u36 u27)
  have u40 := forceTrue (fun h => c293 left right u36 u29 h)
  have u41 := forceFalse (fun h => c204 left right h u37 u30)
  have u42 := forceTrue (fun h => c316 left right u21 u38 h)
  have u43 := forceTrue (fun h => c418 left right u35 h u39)
  have u44 := forceTrue (fun h => c177 left right u5 u41 h)
  have u45 := forceTrue (fun h => c86 left right u42 u40 h)
  have u46 := forceTrue (fun h => c396 left right u43 u45 h)
  exact c130 left right u44 u46 u0

private theorem c1054 : before m (5, 10) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1045 left right h h0)
  exact c1053 left right u0 h0

private theorem c1055 : before m (5, 18) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1054 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  exact c488 left right h0 u0 u1

private theorem c1056 : before m (2, 15) = false → before m (9, 15) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c944 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c1055 left right h)
  have u3 := forceTrue (fun h => c834 left right h0 h u0)
  have u4 := forceTrue (fun h => c215 left right u1 h0 h)
  have u5 := forceFalse (fun h => c212 left right u1 h h0)
  have u6 := forceFalse (fun h => c160 left right u4 h u2)
  have u7 := forceFalse (fun h => c154 left right u4 h u2)
  have u8 := forceFalse (fun h => c611 left right h u5 u6)
  have u9 := forceTrue (fun h => c332 left right h1 u7 h)
  exact c96 left right u3 u9 u8

private theorem c1057 : before m (9, 14) = true → before m (9, 16) = false → before m (11, 16) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c1024 left right h)
  have u3 := forceFalse (fun h => c1054 left right h)
  have u4 := forceTrue (fun h => c208 left right u1 h0 h)
  have u5 := forceFalse (fun h => c119 left right h u4 h1)
  have u6 := forceTrue (fun h => c1056 left right h u4)
  have u7 := forceFalse (fun h => c167 left right h u6 u0)
  have u8 := forceFalse (fun h => c93 left right h u1 u7)
  have u9 := forceFalse (fun h => c115 left right h u5 u8)
  have u10 := forceFalse (fun h => c239 left right h h2 u9)
  have u11 := forceFalse (fun h => c322 left right h h1 u9)
  have u12 := forceFalse (fun h => c269 left right h u2 u10)
  have u13 := forceTrue (fun h => c833 left right h u12 u7)
  have u14 := forceFalse (fun h => c183 left right h h0 u11)
  have u15 := forceFalse (fun h => c705 left right h u2 u14)
  have u16 := forceFalse (fun h => c749 left right h u2 u14)
  have u17 := forceFalse (fun h => c694 left right h u15 u10)
  have u18 := forceTrue (fun h => c828 left right u16 u3 h)
  exact c278 left right u18 u13 u17

private theorem c1058 : before m (9, 15) = true → before m (12, 18) = false → before m (9, 16) = false → before m (11, 16) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c1024 left right h)
  have u2 := forceFalse (fun h => c93 left right h u0 h1)
  have u3 := forceFalse (fun h => c1057 left right h h2 h3)
  have u4 := forceFalse (fun h => c1015 left right u3 h0 h3 h)
  have u5 := forceFalse (fun h => c119 left right h h0 h2)
  have u6 := forceFalse (fun h => c1027 left right h1 h u4)
  have u7 := forceFalse (fun h => c115 left right h u5 u2)
  have u8 := forceFalse (fun h => c738 left right h u1 u6)
  exact c831 left right u8 u3 u7

private theorem c1059 : before m (2, 15) = true → before m (9, 16) = false → before m (11, 16) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  have u2 := forceFalse (fun h => c1024 left right h)
  have u3 := forceFalse (fun h => c1057 left right h h1 h2)
  have u4 := forceFalse (fun h => c167 left right h h0 u0)
  have u5 := forceFalse (fun h => c93 left right h u1 u4)
  have u6 := forceFalse (fun h => c1058 left right h u4 h1 h2)
  have u7 := forceTrue (fun h => c832 left right h u6 u5)
  have u8 := forceFalse (fun h => c348 left right h h0 u6)
  have u9 := forceTrue (fun h => c738 left right u7 u2 h)
  have u10 := forceTrue (fun h => c848 left right u8 h2 h)
  have u11 := forceTrue (fun h => c1027 left right u4 u9 h)
  have u12 := forceTrue (fun h => c696 left right u11 h h2)
  have u13 := forceTrue (fun h => c706 left right u11 h h2)
  have u14 := forceTrue (fun h => c712 left right u11 u3 h)
  have u15 := forceTrue (fun h => c720 left right u13 u12 h)
  exact c61 left right u10 u14 u15

private theorem c1060 : before m (14, 16) = true → before m (2, 15) = false → before m (11, 16) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c1055 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c960 left right h)
  have u3 := forceTrue (fun h => c1008 left right h)
  have u4 := forceFalse (fun h => c1054 left right h)
  have u5 := forceTrue (fun h => c215 left right u3 h1 h)
  have u6 := forceFalse (fun h => c158 left right u5 h u2)
  have u7 := forceTrue (fun h => c834 left right h1 h u1)
  have u8 := forceFalse (fun h => c160 left right u5 h u0)
  have u9 := forceFalse (fun h => c212 left right u3 h h1)
  have u10 := forceFalse (fun h => c611 left right h u9 u8)
  have u11 := forceFalse (fun h => c96 left right u7 h u10)
  have u12 := forceFalse (fun h => c460 left right h u6 u11)
  have u13 := forceFalse (fun h => c168 left right u5 h u2)
  have u14 := forceFalse (fun h => c708 left right h h1 h2)
  have u15 := forceFalse (fun h => c124 left right h0 h u14)
  have u16 := forceTrue (fun h => c125 left right h0 u14 h)
  have u17 := forceFalse (fun h => c116 left right h0 h h2)
  have u18 := forceFalse (fun h => c769 left right h u15 u10)
  have u19 := forceTrue (fun h => c845 left right h u17 u1)
  have u20 := forceTrue (fun h => c113 left right u16 h u17)
  have u21 := forceFalse (fun h => c761 left right h u18 u2)
  have u22 := forceFalse (fun h => c380 left right h u19 u12)
  have u23 := forceFalse (fun h => c402 left right h u20 u13)
  have u24 := forceTrue (fun h => c173 left right u5 u21 h)
  have u25 := forceFalse (fun h => c209 left right u3 h u22)
  have u26 := forceTrue (fun h => c220 left right u24 h u23)
  have u27 := forceTrue (fun h => c472 left right u19 h u25)
  exact c474 left right u27 u26 u4

private theorem c1061 : before m (2, 11) = true → before m (16, 17) = true → before m (2, 15) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c1055 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c960 left right h)
  have u3 := forceTrue (fun h => c1008 left right h)
  have u4 := forceFalse (fun h => c1054 left right h)
  have u5 := forceTrue (fun h => c215 left right u3 h2 h)
  have u6 := forceFalse (fun h => c158 left right u5 h u2)
  have u7 := forceTrue (fun h => c834 left right h2 h u1)
  have u8 := forceFalse (fun h => c160 left right u5 h u0)
  have u9 := forceFalse (fun h => c212 left right u3 h h2)
  have u10 := forceFalse (fun h => c611 left right h u9 u8)
  have u11 := forceFalse (fun h => c96 left right u7 h u10)
  have u12 := forceFalse (fun h => c460 left right h u6 u11)
  have u13 := forceFalse (fun h => c165 left right u5 h u2)
  have u14 := forceTrue (fun h => c733 left right h0 u2 h)
  have u15 := forceFalse (fun h => c370 left right h h0 u13)
  have u16 := forceFalse (fun h => c380 left right h u14 u12)
  have u17 := forceTrue (fun h => c76 left right h1 h u15)
  have u18 := forceFalse (fun h => c209 left right u3 h u16)
  have u19 := forceFalse (fun h => c474 left right h u17 u4)
  exact c472 left right u14 u19 u18

private theorem c1062 : before m (11, 17) = true → before m (2, 7) = true → before m (2, 11) = false → before m (1, 17) = false → before m (2, 15) = false → before m (11, 16) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c1055 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceFalse (fun h => c1054 left right h)
  have u4 := forceFalse (fun h => c801 left right h h3 u3)
  have u5 := forceTrue (fun h => c834 left right h4 h u1)
  have u6 := forceTrue (fun h => c215 left right u2 h4 h)
  have u7 := forceFalse (fun h => c160 left right u6 h u0)
  have u8 := forceFalse (fun h => c212 left right u2 h h4)
  have u9 := forceFalse (fun h => c611 left right h u8 u7)
  have u10 := forceFalse (fun h => c96 left right u5 h u9)
  have u11 := forceFalse (fun h => c207 left right u2 h u10)
  have u12 := forceTrue (fun h => c237 left right h0 u9 h)
  have u13 := forceFalse (fun h => c235 left right h0 h h3)
  have u14 := forceFalse (fun h => c252 left right u12 h u11)
  have u15 := forceTrue (fun h => c824 left right u13 h5 h)
  have u16 := forceTrue (fun h => c827 left right h u3 u14)
  have u17 := forceFalse (fun h => c810 left right h u4 u14)
  have u18 := forceFalse (fun h => c576 left right h u16 h2)
  have u19 := forceFalse (fun h => c597 left right h u18 h5)
  have u20 := forceFalse (fun h => c550 left right h u18 h5)
  have u21 := forceTrue (fun h => c745 left right h1 h u19)
  have u22 := forceTrue (fun h => c52 left right u15 h u20)
  exact c748 left right u21 u22 u17

private theorem c1063 : before m (1, 14) = false → before m (9, 16) = false → before m (11, 16) = false → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c1055 left right h)
  have u2 := forceFalse (fun h => c944 left right h)
  have u3 := forceFalse (fun h => c960 left right h)
  have u4 := forceFalse (fun h => c1059 left right h h1 h2)
  have u5 := forceFalse (fun h => c1060 left right h u4 h2)
  have u6 := forceTrue (fun h => c215 left right u0 u4 h)
  have u7 := forceFalse (fun h => c160 left right u6 h u1)
  have u8 := forceFalse (fun h => c212 left right u0 h u4)
  have u9 := forceFalse (fun h => c611 left right h u8 u7)
  have u10 := forceTrue (fun h => c826 left right h u9 u2)
  have u11 := forceFalse (fun h => c1057 left right h h1 h2)
  have u12 := forceFalse (fun h => c769 left right h h0 u9)
  have u13 := forceTrue (fun h => c825 left right h0 u5 h)
  have u14 := forceFalse (fun h => c1061 left right h u13 u4)
  have u15 := forceFalse (fun h => c431 left right h u14 h2)
  have u16 := forceFalse (fun h => c157 left right u6 h u15)
  have u17 := forceFalse (fun h => c436 left right h u16 u11)
  have u18 := forceTrue (fun h => c752 left right u10 h u17)
  have u19 := forceFalse (fun h => c1062 left right h u18 u14 u12 u4 h2)
  exact c874 left right u18 u14 u3 u6 u19

private theorem c1064 : before m (9, 16) = false → before m (11, 16) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  have u2 := forceFalse (fun h => c1055 left right h)
  have u3 := forceFalse (fun h => c960 left right h)
  have u4 := forceFalse (fun h => c1057 left right h h0 h1)
  have u5 := forceFalse (fun h => c314 left right h u4 u1)
  have u6 := forceFalse (fun h => c1059 left right h h0 h1)
  have u7 := forceTrue (fun h => c215 left right u0 u6 h)
  have u8 := forceFalse (fun h => c212 left right u0 h u6)
  have u9 := forceFalse (fun h => c165 left right u7 h u3)
  have u10 := forceFalse (fun h => c160 left right u7 h u2)
  have u11 := forceTrue (fun h => c174 left right u7 u2 h)
  have u12 := forceFalse (fun h => c611 left right h u8 u10)
  have u13 := forceFalse (fun h => c628 left right h u8 u4)
  have u14 := forceFalse (fun h => c659 left right h u12 u1)
  have u15 := forceTrue (fun h => c826 left right h u12 u1)
  have u16 := forceTrue (fun h => c1063 left right h h0 h1)
  have u17 := forceTrue (fun h => c198 left right u11 u16 h)
  have u18 := forceTrue (fun h => c788 left right u16 h u13)
  have u19 := forceTrue (fun h => c772 left right u17 h u9)
  have u20 := forceTrue (fun h => c780 left right u17 h0 h)
  have u21 := forceTrue (fun h => c172 left right u7 u18 h)
  have u22 := forceFalse (fun h => c1061 left right h u20 u6)
  have u23 := forceFalse (fun h => c38 left right u21 h u19)
  have u24 := forceFalse (fun h => c431 left right h u22 h1)
  have u25 := forceFalse (fun h => c157 left right u7 h u24)
  have u26 := forceFalse (fun h => c436 left right h u25 u4)
  have u27 := forceTrue (fun h => c752 left right u15 h u26)
  have u28 := forceFalse (fun h => c569 left right h u27 u6)
  have u29 := forceTrue (fun h => c746 left right u27 u22 h)
  have u30 := forceFalse (fun h => c553 left right h u28 u23)
  have u31 := forceFalse (fun h => c204 left right h u29 h1)
  have u32 := forceFalse (fun h => c45 left right u21 h u30)
  have u33 := forceTrue (fun h => c177 left right u7 u31 h)
  have u34 := forceFalse (fun h => c655 left right h u14 u32)
  have u35 := forceTrue (fun h => c135 left right u33 h u5)
  have u36 := forceTrue (fun h => c136 left right u33 h u5)
  have u37 := forceFalse (fun h => c477 left right u36 h u34)
  have u38 := forceFalse (fun h => c384 left right h u35 u6)
  exact c216 left right u0 u37 u38

private theorem c1065 : before m (9, 16) = true → before m (11, 16) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c1024 left right h)
  have u1 := forceFalse (fun h => c1054 left right h)
  have u2 := forceTrue (fun h => c1008 left right h)
  have u3 := forceFalse (fun h => c1055 left right h)
  have u4 := forceTrue (fun h => c330 left right h0 h h1)
  have u5 := forceTrue (fun h => c329 left right h0 h h1)
  have u6 := forceFalse (fun h => c345 left right u5 h u0)
  have u7 := forceFalse (fun h => c154 left right h u5 u3)
  have u8 := forceFalse (fun h => c120 left right h u4 u6)
  have u9 := forceFalse (fun h => c1027 left right u7 h u6)
  have u10 := forceFalse (fun h => c93 left right h u2 u7)
  have u11 := forceFalse (fun h => c115 left right h u8 u10)
  have u12 := forceFalse (fun h => c749 left right h u0 u9)
  have u13 := forceFalse (fun h => c239 left right h h1 u11)
  have u14 := forceTrue (fun h => c828 left right u12 u1 h)
  have u15 := forceFalse (fun h => c269 left right h u0 u13)
  have u16 := forceFalse (fun h => c694 left right h u6 u13)
  have u17 := forceFalse (fun h => c278 left right u14 h u16)
  exact c833 left right u17 u15 u7

private theorem c1066 : before m (11, 16) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1064 left right h h0)
  exact c1065 left right u0 h0

private theorem c1067 : before m (12, 18) = false → before m (2, 11) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c1008 left right h)
  have u1 := forceTrue (fun h => c1066 left right h)
  have u2 := forceFalse (fun h => c960 left right h)
  have u3 := forceFalse (fun h => c1024 left right h)
  have u4 := forceTrue (fun h => c215 left right u0 h h0)
  have u5 := forceTrue (fun h => c248 left right u1 h h0)
  have u6 := forceTrue (fun h => c245 left right u1 u4 h)
  have u7 := forceFalse (fun h => c226 left right h u6 u2)
  have u8 := forceFalse (fun h => c540 left right h u6 u2)
  have u9 := forceFalse (fun h => c345 left right h u6 u3)
  have u10 := forceTrue (fun h => c271 left right u5 h u7)
  have u11 := forceTrue (fun h => c272 left right u5 h u7)
  have u12 := forceFalse (fun h => c265 left right u5 h u8)
  exact c999 left right u9 h1 u12 u11 u10

private theorem c1068 : before m (2, 11) = false → before m (9, 16) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c960 left right h)
  have u1 := forceFalse (fun h => c1055 left right h)
  have u2 := forceFalse (fun h => c944 left right h)
  have u3 := forceFalse (fun h => c1054 left right h)
  have u4 := forceTrue (fun h => c1008 left right h)
  have u5 := forceTrue (fun h => c1067 left right h h0)
  have u6 := forceFalse (fun h => c166 left right u5 h u0)
  have u7 := forceFalse (fun h => c167 left right u5 h u0)
  have u8 := forceFalse (fun h => c160 left right u5 h u1)
  have u9 := forceTrue (fun h => c834 left right u7 h u2)
  have u10 := forceFalse (fun h => c212 left right u4 h u7)
  have u11 := forceFalse (fun h => c1056 left right u7 h)
  have u12 := forceFalse (fun h => c66 left right h h1 u8)
  have u13 := forceFalse (fun h => c611 left right h u10 u8)
  have u14 := forceTrue (fun h => c331 left right h1 u11 h)
  have u15 := forceFalse (fun h => c750 left right h u6 u12)
  have u16 := forceFalse (fun h => c96 left right u9 h u13)
  have u17 := forceTrue (fun h => c125 left right u14 u6 h)
  have u18 := forceTrue (fun h => c827 left right u15 u3 h)
  have u19 := forceFalse (fun h => c207 left right u4 h u16)
  have u20 := forceTrue (fun h => c113 left right u17 h0 h)
  have u21 := forceFalse (fun h => c252 left right h u18 u19)
  exact c237 left right u20 u13 u21

private theorem c1069 : before m (9, 16) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1024 left right h)
  have u1 := forceTrue (fun h => c1066 left right h)
  have u2 := forceFalse (fun h => c960 left right h)
  have u3 := forceFalse (fun h => c1055 left right h)
  have u4 := forceFalse (fun h => c944 left right h)
  have u5 := forceTrue (fun h => c1068 left right h h0)
  have u6 := forceFalse (fun h => c631 left right h u5 u0)
  have u7 := forceFalse (fun h => c266 left right h u5 u6)
  have u8 := forceTrue (fun h => c248 left right u1 u7 h)
  have u9 := forceFalse (fun h => c167 left right u8 h u2)
  have u10 := forceFalse (fun h => c165 left right u8 h u2)
  have u11 := forceFalse (fun h => c154 left right u8 h u3)
  have u12 := forceTrue (fun h => c834 left right u9 h u4)
  have u13 := forceFalse (fun h => c278 left right h u5 u10)
  have u14 := forceTrue (fun h => c328 left right h0 u11 h)
  exact c95 left right u12 u14 u13

private theorem c1070 : before m (9, 14) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1069 left right h)
  have u1 := forceTrue (fun h => c1066 left right h)
  exact c241 left right u1 h0 u0

private theorem c1072 : before m (2, 11) = true → before m (3, 12) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c1054 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  have u2 := forceTrue (fun h => c1066 left right h)
  have u3 := forceFalse (fun h => c266 left right h h0 h1)
  have u4 := forceTrue (fun h => c248 left right u2 u3 h)
  have u5 := forceFalse (fun h => c166 left right u4 h u1)
  have u6 := forceFalse (fun h => c167 left right u4 h u1)
  have u7 := forceFalse (fun h => c165 left right u4 h u1)
  have u8 := forceFalse (fun h => c1061 left right h0 h u6)
  have u9 := forceFalse (fun h => c278 left right h h0 u7)
  have u10 := forceFalse (fun h => c750 left right h u5 u8)
  exact c828 left right u10 u0 u9

private theorem c1073 : before m (2, 11) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1024 left right h)
  have u1 := forceFalse (fun h => c631 left right h h0 u0)
  exact c1072 left right h0 u1

private theorem c1074 : before m (12, 18) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c1073 left right h)
  exact c1067 left right h0 u0

private theorem c1076 : before m (2, 16) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1074 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  exact c166 left right u0 h0 u1

private theorem c1077 : before m (2, 15) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1074 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  exact c167 left right u0 h0 u1

private theorem c1078 : before m (2, 17) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1074 left right h)
  have u1 := forceFalse (fun h => c960 left right h)
  exact c165 left right u0 h0 u1

private theorem c1080 : before m (5, 17) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1074 left right h)
  have u1 := forceFalse (fun h => c1055 left right h)
  exact c160 left right u0 h0 u1

private theorem c1081 : before m (12, 17) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1074 left right h)
  have u1 := forceFalse (fun h => c1055 left right h)
  exact c174 left right u0 u1 h0

private theorem c1084 : before m (15, 17) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c1077 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  exact c834 left right u0 h0 u1

private theorem c1085 : before m (3, 12) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1077 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  exact c212 left right u1 h0 u0

private theorem c1087 : before m (3, 17) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1080 left right h)
  have u1 := forceFalse (fun h => c1085 left right h)
  exact c611 left right h0 u1 u0

private theorem c1090 : before m (3, 10) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1087 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  exact c654 left right h0 u0 u1

private theorem c1092 : before m (2, 3) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c1087 left right h)
  have u1 := forceFalse (fun h => c944 left right h)
  exact c826 left right h0 u0 u1

private theorem c1094 : before m (10, 15) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1087 left right h)
  have u1 := forceTrue (fun h => c1084 left right h)
  exact c96 left right u1 h0 u0

private theorem c1096 : before m (10, 14) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1094 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  exact c207 left right u1 h0 u0

private theorem c1098 : before m (15, 18) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c1094 left right h)
  have u1 := forceFalse (fun h => c1090 left right h)
  exact c838 left right u1 u0 h0

private theorem c1100 : before m (15, 16) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1098 left right h)
  have u1 := forceTrue (fun h => c1066 left right h)
  exact c82 left right u0 u1 h0

private theorem c1101 : before m (11, 12) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1100 left right h)
  have u1 := forceTrue (fun h => c1008 left right h)
  exact c100 left right u0 u1 h0

private theorem c1102 : before m (2, 5) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c1054 left right h)
  have u1 := forceFalse (fun h => c1094 left right h)
  have u2 := forceFalse (fun h => c1096 left right h)
  have u3 := forceFalse (fun h => c1073 left right h)
  have u4 := forceFalse (fun h => c1087 left right h)
  have u5 := forceTrue (fun h => c828 left right h0 u0 h)
  have u6 := forceTrue (fun h => c827 left right h0 u0 h)
  have u7 := forceTrue (fun h => c282 left right u5 u1 h)
  have u8 := forceFalse (fun h => c252 left right h u6 u2)
  have u9 := forceTrue (fun h => c113 left right u7 u3 h)
  exact c237 left right u9 u4 u8

private theorem c1103 : before m (13, 16) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1102 left right h)
  have u1 := forceFalse (fun h => c1076 left right h)
  exact c148 left right h0 u0 u1

private theorem c1105 : before m (4, 11) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1102 left right h)
  have u1 := forceFalse (fun h => c1073 left right h)
  exact c576 left right h0 u0 u1

private theorem c1106 : before m (10, 16) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1103 left right h)
  have u1 := forceFalse (fun h => c1094 left right h)
  exact c288 left right h0 u1 u0

private theorem c1107 : before m (11, 15) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c1103 left right h)
  have u1 := forceTrue (fun h => c1066 left right h)
  exact c250 left right u1 h0 u0

private theorem c1108 : before m (4, 7) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1105 left right h)
  have u1 := forceFalse (fun h => c1101 left right h)
  exact c596 left right h0 u0 u1

private theorem c1109 : before m (10, 13) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1106 left right h)
  have u1 := forceTrue (fun h => c1066 left right h)
  exact c240 left right u1 h0 u0

private theorem c1110 : before m (11, 17) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1107 left right h)
  have u1 := forceTrue (fun h => c1084 left right h)
  exact c94 left right u1 u0 h0

private theorem c1111 : before m (5, 6) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1109 left right h)
  have u1 := forceFalse (fun h => c1054 left right h)
  exact c539 left right h0 u1 u0

private theorem c1113 : before m (11, 14) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1110 left right h)
  have u1 := forceFalse (fun h => c1087 left right h)
  exact c237 left right u0 u1 h0

private theorem c1115 : before m (7, 12) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1113 left right h)
  have u1 := forceFalse (fun h => c1101 left right h)
  exact c256 left right u0 h0 u1

private theorem c1117 : before m (7, 14) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1115 left right h)
  have u1 := forceFalse (fun h => c1070 left right h)
  exact c436 left right h0 u0 u1

private theorem c1119 : before m (4, 17) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c1115 left right h)
  have u1 := forceFalse (fun h => c1108 left right h)
  exact c558 left right h0 u1 u0

private theorem c1122 : before m (2, 7) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c1117 left right h)
  have u1 := forceTrue (fun h => c1092 left right h)
  exact c752 left right u1 h0 u0

private theorem c1123 : before m (1, 4) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c1119 left right h)
  have u1 := forceTrue (fun h => c1081 left right h)
  exact c200 left right u1 h0 u0

private theorem c1129 : before m (1, 7) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1122 left right h)
  have u1 := forceTrue (fun h => c1123 left right h)
  exact c744 left right u0 u1 h0

private theorem c1134 : before m (1, 6) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1129 left right h)
  have u1 := forceFalse (fun h => c1108 left right h)
  exact c805 left right u0 h0 u1

private theorem c1135 : before m (1, 17) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1134 left right h)
  have u1 := forceFalse (fun h => c1111 left right h)
  exact c812 left right u0 h0 u1

private theorem c1138 : before m (1, 15) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1135 left right h)
  have u1 := forceFalse (fun h => c1078 left right h)
  exact c772 left right u0 h0 u1

private theorem c1139 : before m (1, 12) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c1135 left right h)
  have u1 := forceFalse (fun h => c1087 left right h)
  exact c768 left right u0 h0 u1

private theorem c1141 : before m (16, 18) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c1138 left right h)
  have u1 := forceTrue (fun h => c1100 left right h)
  exact c38 left right h0 u1 u0

private theorem c1144 : False := by
  have u0 := forceFalse (fun h => c1141 left right h)
  have u1 := forceTrue (fun h => c1139 left right h)
  have u2 := forceTrue (fun h => c1074 left right h)
  exact c172 left right u2 u1 u0

omit left right
theorem excluded : ¬ TwoRound (identityWord 18) target := by
  rintro ⟨middle, first, second⟩
  exact c1144 first second

end LocalFlips.Certificate.Core18
