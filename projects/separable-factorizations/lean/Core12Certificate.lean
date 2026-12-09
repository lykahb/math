module

public import Core12Clauses

@[expose] public section

-- Generated reverse unit propagation from the LRAT trace.
namespace LocalFlips.Certificate.Core12

variable {m : List Nat} (left : OneRound (identityWord 12) m) (right : OneRound m target)
include left right

private theorem c304 : before m (8, 10) = true → before m (5, 9) = true → before m (2, 12) = true → before m (1, 10) = false → before m (4, 10) = false → before m (6, 10) = false → before m (10, 12) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c22 left right h6 h0 h)
  have u1 := forceFalse (fun h => c67 left right h0 h h5)
  have u2 := forceTrue (fun h => c69 left right h0 h1 h)
  have u3 := forceFalse (fun h => c235 left right h u0 u1)
  have u4 := forceFalse (fun h => c148 left right u2 h h4)
  have u5 := forceFalse (fun h => c150 left right u2 h h3)
  have u6 := forceFalse (fun h => c96 left right h h2 u3)
  have u7 := forceTrue (fun h => c287 left right h u4 u1)
  exact c285 left right u7 u5 u6

private theorem c305 : before m (7, 9) = false → before m (5, 11) = true → before m (1, 12) = true → before m (1, 10) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c9 left right h4 h h0)
  have u1 := forceTrue (fun h => c253 left right h2 h h0)
  have u2 := forceFalse (fun h => c270 left right h h3 u0)
  exact c143 left right h1 u1 u2

private theorem c306 : before m (1, 11) = false → before m (2, 11) = true → before m (4, 7) = false → before m (5, 9) = true → before m (9, 11) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c227 left right h1 h h0)
  have u1 := forceFalse (fun h => c47 left right h4 h h0)
  have u2 := forceTrue (fun h => c287 left right u0 h u1)
  have u3 := forceTrue (fun h => c156 left right h3 h u1)
  exact c164 left right u3 u2 h2

private theorem c307 : before m (6, 9) = false → before m (4, 11) = true → before m (3, 7) = false → before m (1, 7) = false → before m (2, 9) = true → before m (4, 7) = false → before m (5, 9) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceTrue (fun h => c156 left right h6 h h0)
  have u1 := forceFalse (fun h => c277 left right h h3 h0)
  have u2 := forceFalse (fun h => c212 left right h h2 h0)
  have u3 := forceFalse (fun h => c164 left right u0 h h5)
  have u4 := forceFalse (fun h => c233 left right h4 h u1)
  have u5 := forceFalse (fun h => c173 left right h1 h u2)
  exact c286 left right u4 u5 u3

private theorem c308 : before m (4, 6) = false → before m (1, 11) = true → before m (2, 6) = true → before m (3, 5) = false → before m (1, 5) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c282 left right h h4 h0)
  have u1 := forceFalse (fun h => c217 left right h h3 h0)
  have u2 := forceFalse (fun h => c240 left right h2 h u0)
  exact c266 left right h1 u2 u1

private theorem c309 : before m (9, 11) = true → before m (9, 12) = true → before m (10, 11) = true → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c4 left right h4 h2 h)
  have u1 := forceFalse (fun h => c3 left right h4 h2 h)
  have u2 := forceFalse (fun h => c2 left right h4 h2 h)
  have u3 := forceFalse (fun h => c1 left right h4 h2 h)
  have u4 := forceTrue (fun h => c6 left right h4 h0 h)
  have u5 := forceTrue (fun h => c257 left right u4 u0 h)
  have u6 := forceTrue (fun h => c258 left right u4 u0 h)
  have u7 := forceTrue (fun h => c259 left right u4 u0 h)
  have u8 := forceTrue (fun h => c31 left right h2 u6 h)
  have u9 := forceFalse (fun h => c129 left right u6 h u0)
  have u10 := forceTrue (fun h => c136 left right u6 h u3)
  have u11 := forceFalse (fun h => c304 left right h u10 u5 u0 u1 u2 h3)
  have u12 := forceFalse (fun h => c55 left right u7 h u11)
  have u13 := forceTrue (fun h => c134 left right u6 h u11)
  have u14 := forceFalse (fun h => c140 left right u8 h u12)
  have u15 := forceTrue (fun h => c305 left right h u8 u4 u0 h4)
  have u16 := forceFalse (fun h => c37 left right h1 u15 h)
  have u17 := forceTrue (fun h => c46 left right h0 u15 h)
  have u18 := forceTrue (fun h => c96 left right u15 u5 h)
  have u19 := forceFalse (fun h => c281 left right h u9 u16)
  have u20 := forceTrue (fun h => c222 left right u5 h u16)
  have u21 := forceFalse (fun h => c213 left right h u14 u16)
  have u22 := forceFalse (fun h => c7 left right h4 u17 h)
  have u23 := forceTrue (fun h => c83 left right u17 u5 h)
  have u24 := forceTrue (fun h => c247 left right u20 h u22)
  have u25 := forceTrue (fun h => c306 left right h u23 u16 u10 h0)
  have u26 := forceTrue (fun h => c269 left right u25 u9 h)
  have u27 := forceTrue (fun h => c307 left right h u26 u21 u19 u18 u16 u10)
  have u28 := forceTrue (fun h => c308 left right h u25 u24 u14 u9)
  have u29 := forceFalse (fun h => c115 left right u27 u28 h)
  have u30 := forceFalse (fun h => c148 left right h u28 u1)
  have u31 := forceTrue (fun h => c159 left right u13 u28 h)
  have u32 := forceFalse (fun h => c245 left right u20 h u29)
  have u33 := forceFalse (fun h => c90 left right h u13 u30)
  have u34 := forceTrue (fun h => c191 left right u31 u16 h)
  have u35 := forceTrue (fun h => c266 left right u25 u32 h)
  have u36 := forceFalse (fun h => c62 left right h u34 u35)
  exact c87 left right u17 u33 u36

private theorem c310 : before m (5, 12) = true → before m (9, 11) = false → before m (9, 12) = true → before m (1, 10) = false → before m (4, 10) = false → before m (6, 10) = false → before m (9, 10) = false → before m (10, 11) = true → before m (10, 12) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceFalse (fun h => c271 left right h h3 h1)
  have u1 := forceFalse (fun h => c179 left right h h4 h1)
  have u2 := forceFalse (fun h => c106 left right h h5 h1)
  have u3 := forceTrue (fun h => c31 left right h7 h0 h)
  have u4 := forceFalse (fun h => c129 left right h0 h h3)
  have u5 := forceTrue (fun h => c136 left right h0 h h6)
  have u6 := forceTrue (fun h => c145 left right u3 h u2)
  have u7 := forceFalse (fun h => c139 left right u3 h u1)
  have u8 := forceFalse (fun h => c138 left right u3 h u1)
  have u9 := forceFalse (fun h => c142 left right u3 h u0)
  have u10 := forceFalse (fun h => c160 left right u6 h u9)
  have u11 := forceTrue (fun h => c42 left right h2 u7 h)
  have u12 := forceFalse (fun h => c211 left right h u10 u8)
  have u13 := forceTrue (fun h => c290 left right u9 h h1)
  have u14 := forceTrue (fun h => c74 left right u13 u12 h)
  have u15 := forceTrue (fun h => c65 left right u14 h h1)
  have u16 := forceFalse (fun h => c61 left right u14 h u2)
  have u17 := forceFalse (fun h => c304 left right u15 u5 h h3 h4 h5 h8)
  have u18 := forceTrue (fun h => c105 left right u11 h u16)
  exact c250 left right u18 u4 u17

private theorem c311 : before m (9, 12) = true → before m (10, 11) = true → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c4 left right h3 h1 h)
  have u1 := forceFalse (fun h => c3 left right h3 h1 h)
  have u2 := forceFalse (fun h => c2 left right h3 h1 h)
  have u3 := forceFalse (fun h => c1 left right h3 h1 h)
  have u4 := forceFalse (fun h => c309 left right h h0 h1 h2 h3)
  have u5 := forceFalse (fun h => c106 left right h u2 u4)
  have u6 := forceFalse (fun h => c179 left right h u1 u4)
  have u7 := forceFalse (fun h => c310 left right h u4 h0 u0 u1 u2 u3 h1 h2)
  have u8 := forceFalse (fun h => c258 left right h u0 u7)
  have u9 := forceFalse (fun h => c26 left right h2 h u7)
  have u10 := forceFalse (fun h => c171 left right h u6 u7)
  have u11 := forceFalse (fun h => c41 left right h0 h u8)
  have u12 := forceFalse (fun h => c40 left right h0 h u8)
  have u13 := forceTrue (fun h => c34 left right h1 h u9)
  have u14 := forceTrue (fun h => c284 left right u13 u11 h)
  have u15 := forceFalse (fun h => c210 left right h u13 u12)
  have u16 := forceFalse (fun h => c218 left right h u15 u4)
  have u17 := forceFalse (fun h => c220 left right h u11 u15)
  have u18 := forceFalse (fun h => c195 left right h u14 u16)
  have u19 := forceTrue (fun h => c42 left right h0 u18 h)
  have u20 := forceTrue (fun h => c287 left right u11 u18 h)
  have u21 := forceFalse (fun h => c100 left right u19 h u10)
  have u22 := forceFalse (fun h => c61 left right h u20 u5)
  exact c294 left right u17 u21 u22

private theorem c312 : before m (4, 7) = false → before m (7, 12) = false → before m (5, 9) = false → before m (9, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c186 left right h h0 h2)
  have u1 := forceTrue (fun h => c298 left right h0 h h3)
  have u2 := forceFalse (fun h => c49 left right h u1 h1)
  have u3 := forceFalse (fun h => c95 left right u1 h u0)
  exact c19 left right h4 u3 u2

private theorem c313 : before m (5, 12) = false → before m (10, 11) = true → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c4 left right h3 h1 h)
  have u1 := forceFalse (fun h => c311 left right h h1 h2 h3)
  have u2 := forceFalse (fun h => c260 left right h u0 u1)
  have u3 := forceFalse (fun h => c26 left right h2 h h0)
  have u4 := forceTrue (fun h => c30 left right h2 h h0)
  have u5 := forceFalse (fun h => c27 left right h2 h h0)
  have u6 := forceTrue (fun h => c34 left right h1 h u3)
  have u7 := forceFalse (fun h => c32 left right h1 h u3)
  have u8 := forceFalse (fun h => c200 left right h u6 u2)
  have u9 := forceFalse (fun h => c221 left right h u6 u2)
  have u10 := forceFalse (fun h => c13 left right h3 h u8)
  have u11 := forceFalse (fun h => c25 left right h2 h u9)
  have u12 := forceFalse (fun h => c214 left right h u10 u5)
  have u13 := forceFalse (fun h => c76 left right h u11 u1)
  have u14 := forceTrue (fun h => c312 left right h u13 u7 u1 h3)
  have u15 := forceFalse (fun h => c192 left right u14 h u12)
  have u16 := forceTrue (fun h => c244 left right u4 h u15)
  have u17 := forceFalse (fun h => c246 left right u16 h u2)
  have u18 := forceTrue (fun h => c248 left right u16 h u1)
  have u19 := forceFalse (fun h => c280 left right h u17 u9)
  have u20 := forceTrue (fun h => c234 left right u18 h u7)
  exact c238 left right u20 u6 u19

private theorem c314 : before m (10, 11) = true → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c1 left right h2 h0 h)
  have u1 := forceFalse (fun h => c2 left right h2 h0 h)
  have u2 := forceFalse (fun h => c3 left right h2 h0 h)
  have u3 := forceFalse (fun h => c4 left right h2 h0 h)
  have u4 := forceFalse (fun h => c311 left right h h0 h1 h2)
  have u5 := forceFalse (fun h => c170 left right h u2 u4)
  have u6 := forceTrue (fun h => c313 left right h h0 h1 h2)
  have u7 := forceTrue (fun h => c136 left right u6 h u0)
  have u8 := forceFalse (fun h => c121 left right u6 h u5)
  have u9 := forceFalse (fun h => c122 left right u6 h u5)
  have u10 := forceTrue (fun h => c19 left right h2 u8 h)
  have u11 := forceTrue (fun h => c298 left right u9 h u4)
  have u12 := forceTrue (fun h => c57 left right u10 h u4)
  have u13 := forceFalse (fun h => c304 left right u12 u7 h u3 u2 u1 h1)
  have u14 := forceTrue (fun h => c66 left right u12 u11 h)
  exact c25 left right h1 u14 u13

private theorem c315 : before m (4, 8) = true → before m (5, 9) = true → before m (9, 12) = false → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c314 left right h h3 h4)
  have u1 := forceFalse (fun h => c29 left right h3 h u0)
  have u2 := forceFalse (fun h => c225 left right h u1 h2)
  have u3 := forceFalse (fun h => c11 left right h4 h h2)
  have u4 := forceFalse (fun h => c172 left right h u3 h2)
  have u5 := forceFalse (fun h => c121 left right h h0 u4)
  have u6 := forceFalse (fun h => c100 left right h h0 u4)
  have u7 := forceTrue (fun h => c30 left right h3 h u5)
  have u8 := forceFalse (fun h => c16 left right h4 h u6)
  have u9 := forceFalse (fun h => c262 left right h u8 u6)
  have u10 := forceFalse (fun h => c198 left right h u7 u2)
  have u11 := forceFalse (fun h => c153 left right h1 h u9)
  have u12 := forceTrue (fun h => c17 left right h4 h u10)
  exact c243 left right u7 u12 u11

private theorem c316 : before m (5, 9) = true → before m (9, 12) = false → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c314 left right h h2 h3)
  have u1 := forceFalse (fun h => c24 left right h2 h u0)
  have u2 := forceFalse (fun h => c77 left right h u1 h1)
  have u3 := forceFalse (fun h => c11 left right h3 h h1)
  have u4 := forceFalse (fun h => c172 left right h u3 h1)
  have u5 := forceFalse (fun h => c315 left right h h0 h1 h2 h3)
  have u6 := forceTrue (fun h => c19 left right h3 u5 h)
  have u7 := forceTrue (fun h => c300 left right u5 h u0)
  have u8 := forceFalse (fun h => c49 left right u6 h u2)
  have u9 := forceTrue (fun h => c298 left right h u8 h1)
  have u10 := forceTrue (fun h => c157 left right h0 h u8)
  have u11 := forceFalse (fun h => c122 left right h u9 u4)
  exact c70 left right u7 u10 u11

private theorem c317 : before m (9, 12) = false → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c314 left right h h1 h2)
  have u1 := forceFalse (fun h => c24 left right h1 h u0)
  have u2 := forceFalse (fun h => c29 left right h1 h u0)
  have u3 := forceFalse (fun h => c11 left right h2 h h0)
  have u4 := forceFalse (fun h => c172 left right h u3 h0)
  have u5 := forceFalse (fun h => c225 left right h u2 h0)
  have u6 := forceFalse (fun h => c77 left right h u1 h0)
  have u7 := forceFalse (fun h => c316 left right h h0 h1 h2)
  have u8 := forceTrue (fun h => c312 left right h u6 u7 h0 h2)
  have u9 := forceFalse (fun h => c122 left right h u8 u4)
  have u10 := forceTrue (fun h => c30 left right h1 h u9)
  have u11 := forceFalse (fun h => c27 left right h1 h u9)
  have u12 := forceFalse (fun h => c198 left right h u10 u5)
  have u13 := forceTrue (fun h => c193 left right u8 h u11)
  have u14 := forceFalse (fun h => c13 left right h2 h u12)
  have u15 := forceTrue (fun h => c17 left right h2 h u12)
  have u16 := forceFalse (fun h => c197 left right u13 h u3)
  have u17 := forceFalse (fun h => c195 left right u13 h u14)
  have u18 := forceTrue (fun h => c243 left right u10 u15 h)
  have u19 := forceFalse (fun h => c261 left right h u16 u5)
  have u20 := forceTrue (fun h => c244 left right u10 h u17)
  have u21 := forceFalse (fun h => c246 left right u20 h u19)
  have u22 := forceTrue (fun h => c248 left right u20 h h0)
  have u23 := forceFalse (fun h => c280 left right h u21 u5)
  have u24 := forceTrue (fun h => c234 left right u22 h u7)
  exact c238 left right u24 u18 u23

private theorem c319 : before m (1, 12) = true → before m (3, 4) = false → before m (4, 12) = false → before m (2, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c261 left right h0 h h3)
  have u1 := forceTrue (fun h => c254 left right h0 h h3)
  have u2 := forceTrue (fun h => c16 left right h4 u0 h)
  have u3 := forceTrue (fun h => c279 left right u1 h1 h)
  exact c100 left right u2 u3 h2

private theorem c320 : before m (5, 12) = false → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c317 left right h h1 h2)
  have u1 := forceFalse (fun h => c314 left right h h1 h2)
  have u2 := forceFalse (fun h => c29 left right h1 h u1)
  have u3 := forceTrue (fun h => c30 left right h1 h h0)
  have u4 := forceFalse (fun h => c224 left right h u2 h0)
  have u5 := forceFalse (fun h => c168 left right h u3 u4)
  have u6 := forceFalse (fun h => c198 left right h u3 u4)
  have u7 := forceFalse (fun h => c25 left right h1 h u4)
  have u8 := forceFalse (fun h => c14 left right h2 h u6)
  have u9 := forceFalse (fun h => c13 left right h2 h u6)
  have u10 := forceTrue (fun h => c17 left right h2 h u6)
  have u11 := forceTrue (fun h => c243 left right u3 u10 h)
  have u12 := forceFalse (fun h => c319 left right h u8 u5 u4 h2)
  have u13 := forceFalse (fun h => c41 left right u0 h u12)
  have u14 := forceTrue (fun h => c284 left right u11 u13 h)
  have u15 := forceFalse (fun h => c195 left right h u14 u9)
  have u16 := forceTrue (fun h => c42 left right u0 u15 h)
  have u17 := forceTrue (fun h => c287 left right u13 u15 h)
  have u18 := forceFalse (fun h => c100 left right u16 h u5)
  have u19 := forceTrue (fun h => c300 left right u18 h u1)
  have u20 := forceFalse (fun h => c119 left right h u8 u18)
  have u21 := forceTrue (fun h => c67 left right u19 u17 h)
  exact c111 left right u21 u20 u7

private theorem c321 : before m (2, 12) = false → before m (5, 9) = false → before m (5, 12) = true → before m (10, 11) = false → before m (10, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c135 left right h2 h1 h)
  have u1 := forceFalse (fun h => c25 left right h4 h h0)
  have u2 := forceTrue (fun h => c130 left right h2 h0 h)
  have u3 := forceFalse (fun h => c151 left right h h1 u1)
  have u4 := forceFalse (fun h => c108 left right h u2 u3)
  have u5 := forceFalse (fun h => c113 left right h u2 h1)
  have u6 := forceFalse (fun h => c48 left right h u4 h3)
  have u7 := forceTrue (fun h => c105 left right u0 h u5)
  have u8 := forceFalse (fun h => c272 left right h u5 u6)
  exact c261 left right u7 u8 h0

private theorem c322 : before m (6, 10) = false → before m (1, 3) = true → before m (7, 10) = false → before m (3, 10) = true → before m (8, 10) = true → before m (10, 11) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceFalse (fun h => c48 left right h h0 h5)
  have u1 := forceFalse (fun h => c67 left right h4 h h0)
  have u2 := forceFalse (fun h => c72 left right h4 h h0)
  have u3 := forceFalse (fun h => c272 left right h u1 u0)
  have u4 := forceFalse (fun h => c185 left right h u2 h2)
  have u5 := forceFalse (fun h => c216 left right h h1 u3)
  exact c205 left right h3 u5 u4

private theorem c323 : before m (7, 10) = false → before m (2, 9) = false → before m (2, 8) = false → before m (8, 10) = true → before m (1, 7) = true → before m (2, 12) = true → before m (5, 9) = false → before m (7, 11) = false → before m (10, 11) = false → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have u0 := forceTrue (fun h => c223 left right h5 h2 h)
  have u1 := forceTrue (fun h => c204 left right u0 h h8)
  have u2 := forceFalse (fun h => c151 left right h h6 h0)
  have u3 := forceTrue (fun h => c206 left right u1 h h0)
  have u4 := forceFalse (fun h => c208 left right u3 h h1)
  have u5 := forceTrue (fun h => c209 left right u3 h4 h)
  have u6 := forceTrue (fun h => c222 left right h5 u4 h)
  have u7 := forceTrue (fun h => c274 left right u5 h h1)
  have u8 := forceTrue (fun h => c322 left right h u7 h0 u1 h3 h8)
  have u9 := forceFalse (fun h => c108 left right u8 h u2)
  have u10 := forceTrue (fun h => c291 left right h u9 h0)
  have u11 := forceTrue (fun h => c193 left right u6 h u9)
  have u12 := forceFalse (fun h => c189 left right h u10 h2)
  have u13 := forceTrue (fun h => c244 left right u10 u4 h)
  have u14 := forceFalse (fun h => c177 left right h u12 h7)
  have u15 := forceTrue (fun h => c195 left right u11 u13 h)
  have u16 := forceFalse (fun h => c197 left right u11 h u14)
  exact c216 left right u15 u7 u16

private theorem c324 : before m (3, 6) = false → before m (3, 7) = true → before m (8, 11) = false → before m (5, 8) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c214 left right h1 h0 h)
  have u1 := forceTrue (fun h => c296 left right h0 h h2)
  exact c118 left right u1 u0 h3

private theorem c325 : before m (1, 12) = true → before m (5, 9) = false → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c314 left right h h2 h3)
  have u1 := forceTrue (fun h => c320 left right h h2 h3)
  have u2 := forceTrue (fun h => c321 left right h h1 u1 u0 h2)
  have u3 := forceFalse (fun h => c93 left right h u1 h1)
  have u4 := forceFalse (fun h => c24 left right h2 h u0)
  have u5 := forceFalse (fun h => c29 left right h2 h u0)
  have u6 := forceTrue (fun h => c252 left right h0 h h1)
  have u7 := forceTrue (fun h => c253 left right h0 h u3)
  have u8 := forceFalse (fun h => c10 left right h3 h u6)
  have u9 := forceTrue (fun h => c137 left right u1 u8 h)
  have u10 := forceTrue (fun h => c58 left right u9 h u0)
  have u11 := forceFalse (fun h => c52 left right u9 h u6)
  have u12 := forceFalse (fun h => c21 left right h2 u10 h)
  have u13 := forceFalse (fun h => c22 left right h2 u10 h)
  have u14 := forceFalse (fun h => c236 left right h u13 u3)
  have u15 := forceTrue (fun h => c323 left right h u14 u13 u10 u7 u2 h1 u4 u0)
  have u16 := forceFalse (fun h => c45 left right h u15 u4)
  have u17 := forceFalse (fun h => c59 left right h u15 u4)
  have u18 := forceTrue (fun h => c297 left right h u12 u17)
  have u19 := forceTrue (fun h => c324 left right h u18 u17 u11)
  have u20 := forceTrue (fun h => c218 left right u19 h u16)
  have u21 := forceFalse (fun h => c208 left right u20 h u14)
  have u22 := forceTrue (fun h => c209 left right u20 u7 h)
  have u23 := forceTrue (fun h => c222 left right u2 u21 h)
  have u24 := forceTrue (fun h => c274 left right u22 h u14)
  have u25 := forceTrue (fun h => c216 left right u19 u24 h)
  have u26 := forceTrue (fun h => c267 left right u25 h u5)
  have u27 := forceTrue (fun h => c272 left right u25 h u16)
  have u28 := forceFalse (fun h => c113 left right u27 h h1)
  have u29 := forceFalse (fun h => c115 left right u27 h u26)
  exact c193 left right u23 u29 u28

private theorem c326 : before m (5, 9) = false → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c320 left right h h1 h2)
  have u1 := forceTrue (fun h => c317 left right h h1 h2)
  have u2 := forceFalse (fun h => c314 left right h h1 h2)
  have u3 := forceTrue (fun h => c135 left right u0 h0 h)
  have u4 := forceFalse (fun h => c93 left right h u0 h0)
  have u5 := forceTrue (fun h => c321 left right h h0 u0 u2 h1)
  have u6 := forceFalse (fun h => c325 left right h h0 h1 h2)
  have u7 := forceFalse (fun h => c41 left right u1 h u6)
  have u8 := forceFalse (fun h => c127 left right u0 h u6)
  have u9 := forceFalse (fun h => c128 left right u0 h u6)
  have u10 := forceTrue (fun h => c105 left right u3 u6 h)
  have u11 := forceTrue (fun h => c18 left right h2 u9 h)
  have u12 := forceTrue (fun h => c117 left right u10 h u4)
  have u13 := forceTrue (fun h => c58 left right u11 h u2)
  have u14 := forceFalse (fun h => c22 left right h1 u13 h)
  have u15 := forceFalse (fun h => c71 left right u13 h u8)
  have u16 := forceFalse (fun h => c236 left right h u14 u4)
  have u17 := forceFalse (fun h => c187 left right h u15 u4)
  have u18 := forceTrue (fun h => c119 left right u12 h u15)
  have u19 := forceFalse (fun h => c114 left right u10 h u17)
  have u20 := forceTrue (fun h => c220 left right u18 u7 h)
  have u21 := forceTrue (fun h => c222 left right u5 h u19)
  exact c208 left right u20 u21 u16

private theorem c327 : before m (1, 12) = false → before m (1, 8) = false → before m (3, 10) = true → before m (7, 9) = false → before m (8, 10) = true → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have u0 := forceFalse (fun h => c22 left right h5 h4 h)
  have u1 := forceTrue (fun h => c326 left right h h5 h6)
  have u2 := forceTrue (fun h => c157 left right u1 h h3)
  have u3 := forceFalse (fun h => c161 left right u2 h u0)
  have u4 := forceTrue (fun h => c320 left right h h5 h6)
  have u5 := forceFalse (fun h => c314 left right h h5 h6)
  have u6 := forceFalse (fun h => c24 left right h5 h u5)
  have u7 := forceFalse (fun h => c6 left right h6 h h0)
  have u8 := forceFalse (fun h => c127 left right u4 h h0)
  have u9 := forceTrue (fun h => c290 left right h1 h u7)
  have u10 := forceFalse (fun h => c71 left right h4 h u8)
  have u11 := forceFalse (fun h => c187 left right h u10 h3)
  have u12 := forceFalse (fun h => c211 left right h u3 u11)
  have u13 := forceTrue (fun h => c206 left right h2 u12 h)
  have u14 := forceTrue (fun h => c74 left right u9 u12 h)
  exact c59 left right u14 u13 u6

private theorem c328 : before m (2, 12) = true → before m (2, 9) = false → before m (8, 12) = true → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c326 left right h h3 h4)
  have u1 := forceFalse (fun h => c314 left right h h3 h4)
  have u2 := forceTrue (fun h => c58 left right h2 h u1)
  have u3 := forceTrue (fun h => c69 left right u2 u0 h)
  have u4 := forceFalse (fun h => c22 left right h3 u2 h)
  have u5 := forceFalse (fun h => c24 left right h3 h u1)
  have u6 := forceFalse (fun h => c96 left right h h0 h1)
  have u7 := forceTrue (fun h => c223 left right h0 u4 h)
  have u8 := forceTrue (fun h => c157 left right u0 h u6)
  have u9 := forceTrue (fun h => c204 left right u7 h u1)
  have u10 := forceFalse (fun h => c52 left right h2 u8 h)
  have u11 := forceFalse (fun h => c278 left right h u10 u4)
  have u12 := forceFalse (fun h => c275 left right h u10 h1)
  have u13 := forceTrue (fun h => c327 left right h u11 u9 u6 u2 h3 h4)
  have u14 := forceTrue (fun h => c253 left right u13 h u6)
  have u15 := forceTrue (fun h => c150 left right u3 u14 h)
  have u16 := forceFalse (fun h => c209 left right h u14 u12)
  have u17 := forceTrue (fun h => c273 left right u15 u11 h)
  have u18 := forceFalse (fun h => c45 left right h u17 u5)
  have u19 := forceFalse (fun h => c59 left right h u17 u5)
  have u20 := forceTrue (fun h => c290 left right u11 h u18)
  exact c74 left right u20 u16 u19

private theorem c329 : before m (2, 12) = false → before m (8, 12) = true → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c314 left right h h2 h3)
  have u1 := forceTrue (fun h => c58 left right h1 h u0)
  have u2 := forceFalse (fun h => c22 left right h2 u1 h)
  have u3 := forceTrue (fun h => c326 left right h h2 h3)
  have u4 := forceTrue (fun h => c320 left right h h2 h3)
  have u5 := forceTrue (fun h => c317 left right h h2 h3)
  have u6 := forceFalse (fun h => c25 left right h2 h h0)
  have u7 := forceFalse (fun h => c66 left right u1 h u6)
  have u8 := forceTrue (fun h => c157 left right u3 h u7)
  have u9 := forceFalse (fun h => c52 left right h1 u8 h)
  have u10 := forceFalse (fun h => c250 left right h u9 h0)
  have u11 := forceFalse (fun h => c278 left right h u9 u2)
  have u12 := forceFalse (fun h => c41 left right u5 h u10)
  have u13 := forceFalse (fun h => c127 left right u4 h u10)
  have u14 := forceFalse (fun h => c327 left right u10 u11 h u7 u1 h2 h3)
  have u15 := forceFalse (fun h => c71 left right u1 h u13)
  have u16 := forceFalse (fun h => c68 left right u1 h u14)
  have u17 := forceFalse (fun h => c159 left right u8 h u15)
  have u18 := forceFalse (fun h => c117 left right h u16 u7)
  exact c287 left right u12 u17 u18

private theorem c330 : before m (8, 12) = true → before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c326 left right h h1 h2)
  have u1 := forceTrue (fun h => c317 left right h h1 h2)
  have u2 := forceFalse (fun h => c314 left right h h1 h2)
  have u3 := forceTrue (fun h => c58 left right h0 h u2)
  have u4 := forceFalse (fun h => c22 left right h1 u3 h)
  have u5 := forceTrue (fun h => c69 left right u3 u0 h)
  have u6 := forceTrue (fun h => c329 left right h h0 h1 h2)
  have u7 := forceTrue (fun h => c328 left right u6 h h0 h1 h2)
  have u8 := forceTrue (fun h => c236 left right u7 u4 h)
  have u9 := forceTrue (fun h => c149 left right u5 u7 h)
  have u10 := forceFalse (fun h => c37 left right u1 u8 h)
  have u11 := forceTrue (fun h => c231 left right u9 u4 h)
  exact c28 left right h1 u11 u10

private theorem c331 : before m (10, 12) = true → before m (11, 12) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c314 left right h h0 h1)
  have u1 := forceFalse (fun h => c29 left right h0 h u0)
  have u2 := forceTrue (fun h => c320 left right h h0 h1)
  have u3 := forceFalse (fun h => c330 left right h h0 h1)
  have u4 := forceTrue (fun h => c18 left right h1 h u3)
  have u5 := forceTrue (fun h => c137 left right u2 h u3)
  have u6 := forceFalse (fun h => c10 left right h1 u5 h)
  have u7 := forceTrue (fun h => c142 left right u5 u4 h)
  exact c268 left right u7 u6 u1

private theorem c332 : before m (5, 12) = true → before m (1, 5) = false → before m (8, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c18 left right h3 h h2)
  have u1 := forceTrue (fun h => c278 left right u0 h1 h)
  have u2 := forceFalse (fun h => c331 left right h h3)
  have u3 := forceFalse (fun h => c126 left right h0 h u2)
  have u4 := forceTrue (fun h => c132 left right h0 h u2)
  have u5 := forceTrue (fun h => c137 left right h0 h h2)
  have u6 := forceTrue (fun h => c128 left right h0 u0 h)
  have u7 := forceTrue (fun h => c142 left right u5 u0 h)
  have u8 := forceTrue (fun h => c141 left right u5 u1 h)
  have u9 := forceTrue (fun h => c250 left right u6 h1 h)
  have u10 := forceTrue (fun h => c269 left right u7 h1 h)
  have u11 := forceTrue (fun h => c15 left right h3 u8 h)
  have u12 := forceTrue (fun h => c226 left right u9 h u2)
  have u13 := forceTrue (fun h => c11 left right h3 u10 h)
  have u14 := forceTrue (fun h => c241 left right u11 u3 h)
  have u15 := forceTrue (fun h => c36 left right u13 u12 h)
  have u16 := forceTrue (fun h => c164 left right u4 u14 h)
  have u17 := forceTrue (fun h => c78 left right u15 h u2)
  exact c8 left right h3 u17 u16

private theorem c333 : before m (1, 11) = true → before m (5, 12) = false → before m (2, 8) = true → before m (1, 5) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c331 left right h h4)
  have u1 := forceTrue (fun h => c269 left right h0 h3 h)
  have u2 := forceTrue (fun h => c16 left right h4 h0 h)
  have u3 := forceTrue (fun h => c11 left right h4 u1 h)
  have u4 := forceFalse (fun h => c98 left right u2 h h1)
  have u5 := forceTrue (fun h => c102 left right u2 h2 h)
  have u6 := forceTrue (fun h => c43 left right u3 h u0)
  have u7 := forceTrue (fun h => c176 left right u1 h u4)
  have u8 := forceTrue (fun h => c226 left right u5 h u0)
  have u9 := forceTrue (fun h => c45 left right u6 u8 h)
  exact c8 left right h4 u9 u7

private theorem c334 : before m (2, 12) = true → before m (1, 5) = false → before m (8, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c18 left right h3 h h2)
  have u1 := forceFalse (fun h => c331 left right h h3)
  have u2 := forceTrue (fun h => c278 left right u0 h1 h)
  have u3 := forceFalse (fun h => c332 left right h h1 h2 h3)
  have u4 := forceFalse (fun h => c333 left right h u3 u2 h1 h3)
  have u5 := forceFalse (fun h => c263 left right h u4 u1)
  have u6 := forceFalse (fun h => c199 left right h u0 u5)
  have u7 := forceTrue (fun h => c17 left right h3 h u6)
  have u8 := forceFalse (fun h => c243 left right h u7 h1)
  have u9 := forceFalse (fun h => c12 left right h3 h u6)
  have u10 := forceFalse (fun h => c13 left right h3 h u6)
  have u11 := forceFalse (fun h => c142 left right h u0 u4)
  have u12 := forceTrue (fun h => c224 left right h0 h u3)
  have u13 := forceTrue (fun h => c226 left right h0 h u1)
  have u14 := forceTrue (fun h => c15 left right h3 u12 h)
  have u15 := forceTrue (fun h => c229 left right u12 h u11)
  have u16 := forceTrue (fun h => c241 left right u14 u8 h)
  have u17 := forceTrue (fun h => c233 left right u15 u7 h)
  have u18 := forceFalse (fun h => c195 left right u16 h u10)
  have u19 := forceTrue (fun h => c276 left right u17 h u9)
  have u20 := forceTrue (fun h => c295 left right u18 h h2)
  have u21 := forceFalse (fun h => c97 left right h u19 u5)
  have u22 := forceFalse (fun h => c70 left right h u20 u3)
  exact c92 left right u13 u21 u22

private theorem c335 : before m (7, 11) = true → before m (4, 11) = false → before m (10, 11) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c80 left right h0 h h1)
  exact c84 left right h0 u0 h2

private theorem c336 : before m (5, 8) = true → before m (5, 9) = false → before m (7, 10) = true → before m (5, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c70 left right h h0 h3)
  have u1 := forceTrue (fun h => c90 left right h2 h0 h)
  exact c152 left right u1 h1 u0

private theorem c337 : before m (5, 8) = false → before m (3, 6) = false → before m (4, 8) = true → before m (8, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c295 left right h h0 h3)
  have u1 := forceTrue (fun h => c190 left right h2 h h0)
  exact c195 left right u1 u0 h1

private theorem c338 : before m (7, 10) = true → before m (6, 8) = true → before m (5, 8) = true → before m (6, 12) = false → before m (5, 12) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c336 left right h2 h h0 h4)
  have u1 := forceTrue (fun h => c89 left right h0 h1 h)
  have u2 := forceTrue (fun h => c155 left right u0 h h3)
  exact c109 left right u1 u2 h4

private theorem c339 : before m (2, 9) = true → before m (2, 12) = false → before m (1, 3) = true → before m (3, 9) = false → before m (1, 12) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c237 left right h0 h1 h)
  have u1 := forceTrue (fun h => c233 left right h0 h2 h)
  have u2 := forceFalse (fun h => c97 left right u0 h h4)
  exact c276 left right u1 u2 h3

private theorem c340 : before m (1, 5) = false → before m (8, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c18 left right h2 h h1)
  have u1 := forceTrue (fun h => c19 left right h2 h h1)
  have u2 := forceFalse (fun h => c331 left right h h2)
  have u3 := forceFalse (fun h => c5 left right h2 h u2)
  have u4 := forceTrue (fun h => c278 left right u0 h0 h)
  have u5 := forceFalse (fun h => c332 left right h h0 h1 h2)
  have u6 := forceFalse (fun h => c333 left right h u5 u4 h0 h2)
  have u7 := forceFalse (fun h => c263 left right h u6 u2)
  have u8 := forceFalse (fun h => c6 left right h2 h u7)
  have u9 := forceFalse (fun h => c199 left right h u0 u7)
  have u10 := forceFalse (fun h => c43 left right h u8 u2)
  have u11 := forceFalse (fun h => c13 left right h2 h u9)
  have u12 := forceFalse (fun h => c12 left right h2 h u9)
  have u13 := forceTrue (fun h => c17 left right h2 h u9)
  have u14 := forceFalse (fun h => c11 left right h2 h u10)
  have u15 := forceFalse (fun h => c171 left right h u14 u5)
  have u16 := forceFalse (fun h => c100 left right h u1 u15)
  have u17 := forceFalse (fun h => c334 left right h h0 h1 h2)
  have u18 := forceFalse (fun h => c335 left right h u14 u3)
  have u19 := forceFalse (fun h => c78 left right h u18 u2)
  have u20 := forceTrue (fun h => c337 left right h u11 u1 h1)
  have u21 := forceFalse (fun h => c70 left right h u20 u5)
  have u22 := forceFalse (fun h => c65 left right h u21 u8)
  have u23 := forceTrue (fun h => c296 left right u11 h u22)
  have u24 := forceFalse (fun h => c338 left right h u23 u20 u16 u5)
  have u25 := forceFalse (fun h => c339 left right h u17 u13 u12 u7)
  have u26 := forceFalse (fun h => c154 left right h u25 u5)
  have u27 := forceFalse (fun h => c232 left right h u25 u24)
  have u28 := forceTrue (fun h => c312 left right h u19 u26 u10 h2)
  have u29 := forceFalse (fun h => c181 left right h u4 u27)
  exact c194 left right u28 u29 u2

private theorem c341 : before m (5, 8) = true → before m (5, 9) = false → before m (5, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c331 left right h h3)
  have u1 := forceFalse (fun h => c5 left right h3 h u0)
  have u2 := forceFalse (fun h => c70 left right h h0 h2)
  have u3 := forceFalse (fun h => c336 left right h0 h1 h h2)
  have u4 := forceFalse (fun h => c94 left right h h0 h1)
  have u5 := forceTrue (fun h => c293 left right h u2 u1)
  have u6 := forceFalse (fun h => c152 left right h h1 u2)
  have u7 := forceFalse (fun h => c226 left right h u3 u0)
  have u8 := forceFalse (fun h => c237 left right h u7 u4)
  have u9 := forceFalse (fun h => c107 left right h h0 u6)
  have u10 := forceFalse (fun h => c232 left right h u8 u3)
  have u11 := forceFalse (fun h => c48 left right h u9 u1)
  have u12 := forceFalse (fun h => c181 left right h u5 u10)
  have u13 := forceFalse (fun h => c43 left right h u11 u0)
  have u14 := forceFalse (fun h => c194 left right h u12 u0)
  exact c298 left right u14 u4 u13

private theorem c342 : before m (5, 8) = false → before m (8, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c340 left right h h1 h2)
  have u1 := forceFalse (fun h => c10 left right h2 h u0)
  have u2 := forceTrue (fun h => c18 left right h2 h h1)
  have u3 := forceTrue (fun h => c19 left right h2 h h1)
  have u4 := forceFalse (fun h => c331 left right h h2)
  have u5 := forceFalse (fun h => c5 left right h2 h u4)
  have u6 := forceTrue (fun h => c190 left right u3 h h0)
  have u7 := forceTrue (fun h => c337 left right h0 h u3 h1)
  have u8 := forceTrue (fun h => c13 left right h2 u7 h)
  have u9 := forceFalse (fun h => c64 left right h u8 h1)
  have u10 := forceTrue (fun h => c199 left right u8 u2 h)
  have u11 := forceTrue (fun h => c263 left right u10 h u4)
  have u12 := forceTrue (fun h => c16 left right h2 u11 h)
  have u13 := forceTrue (fun h => c197 left right u6 u11 h)
  have u14 := forceTrue (fun h => c101 left right u12 u6 h)
  have u15 := forceTrue (fun h => c176 left right u13 h u1)
  have u16 := forceTrue (fun h => c43 left right u14 h u4)
  have u17 := forceFalse (fun h => c8 left right h2 h u15)
  have u18 := forceFalse (fun h => c44 left right u16 h u9)
  have u19 := forceFalse (fun h => c45 left right u16 h u17)
  have u20 := forceTrue (fun h => c293 left right h u18 u5)
  have u21 := forceFalse (fun h => c226 left right h u19 u4)
  exact c102 left right u12 u20 u21

private theorem c343 : before m (8, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c331 left right h h1)
  have u1 := forceFalse (fun h => c5 left right h1 h u0)
  have u2 := forceTrue (fun h => c19 left right h1 h h0)
  have u3 := forceTrue (fun h => c340 left right h h0 h1)
  have u4 := forceFalse (fun h => c10 left right h1 h u3)
  have u5 := forceFalse (fun h => c137 left right h u4 h0)
  have u6 := forceTrue (fun h => c342 left right h h0 h1)
  have u7 := forceFalse (fun h => c70 left right h u6 u5)
  have u8 := forceFalse (fun h => c79 left right h u6 u4)
  have u9 := forceTrue (fun h => c341 left right u6 h u5 h1)
  have u10 := forceTrue (fun h => c293 left right h u7 u1)
  have u11 := forceFalse (fun h => c78 left right h u8 u0)
  have u12 := forceTrue (fun h => c153 left right u9 u3 h)
  have u13 := forceTrue (fun h => c263 left right u12 h u0)
  have u14 := forceTrue (fun h => c16 left right h1 u13 h)
  have u15 := forceTrue (fun h => c100 left right u14 u2 h)
  have u16 := forceTrue (fun h => c102 left right u14 u10 h)
  have u17 := forceTrue (fun h => c171 left right u15 h u5)
  have u18 := forceTrue (fun h => c226 left right u16 h u0)
  have u19 := forceTrue (fun h => c11 left right h1 u17 h)
  exact c36 left right u19 u18 u11

private theorem c344 : before m (5, 9) = true → before m (5, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c331 left right h h2)
  have u1 := forceFalse (fun h => c5 left right h2 h u0)
  have u2 := forceTrue (fun h => c343 left right h h2)
  have u3 := forceTrue (fun h => c58 left right u2 h u1)
  have u4 := forceFalse (fun h => c70 left right u3 h h1)
  have u5 := forceTrue (fun h => c69 left right u3 h0 h)
  have u6 := forceTrue (fun h => c157 left right h0 u4 h)
  have u7 := forceFalse (fun h => c39 left right h u5 h1)
  have u8 := forceTrue (fun h => c49 left right u2 u6 h)
  have u9 := forceFalse (fun h => c11 left right h2 h u7)
  have u10 := forceTrue (fun h => c77 left right u8 h u7)
  exact c335 left right u10 u9 u1

private theorem c345 : before m (9, 12) = false → before m (5, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c344 left right h h1 h2)
  have u1 := forceTrue (fun h => c343 left right h h2)
  have u2 := forceFalse (fun h => c331 left right h h2)
  have u3 := forceFalse (fun h => c5 left right h2 h u2)
  have u4 := forceFalse (fun h => c11 left right h2 h h0)
  have u5 := forceFalse (fun h => c171 left right h u4 h1)
  have u6 := forceFalse (fun h => c335 left right h u4 u3)
  have u7 := forceFalse (fun h => c53 left right u1 h u5)
  have u8 := forceFalse (fun h => c78 left right h u6 u2)
  have u9 := forceFalse (fun h => c194 left right h u7 u2)
  exact c312 left right u9 u8 u0 h0 h2

private theorem c346 : before m (7, 10) = false → before m (5, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c345 left right h h1 h2)
  have u1 := forceFalse (fun h => c39 left right u0 h h1)
  have u2 := forceFalse (fun h => c331 left right h h2)
  have u3 := forceFalse (fun h => c5 left right h2 h u2)
  have u4 := forceTrue (fun h => c43 left right u0 h u2)
  have u5 := forceTrue (fun h => c48 left right u4 h u3)
  have u6 := forceFalse (fun h => c108 left right u5 h u1)
  have u7 := forceTrue (fun h => c343 left right h h2)
  have u8 := forceTrue (fun h => c58 left right u7 h u3)
  have u9 := forceTrue (fun h => c44 left right u4 u8 h)
  have u10 := forceFalse (fun h => c226 left right h h0 u2)
  have u11 := forceTrue (fun h => c111 left right u5 h h0)
  have u12 := forceTrue (fun h => c291 left right h u6 h0)
  have u13 := forceFalse (fun h => c62 left right u9 u11 h)
  have u14 := forceTrue (fun h => c68 left right u8 u11 h)
  have u15 := forceFalse (fun h => c168 left right h u12 u10)
  have u16 := forceTrue (fun h => c205 left right u14 u13 h)
  exact c53 left right u7 u16 u15

private theorem c347 : before m (5, 12) = false → before m (11, 12) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c331 left right h h1)
  have u1 := forceFalse (fun h => c5 left right h1 h u0)
  have u2 := forceTrue (fun h => c343 left right h h1)
  have u3 := forceTrue (fun h => c58 left right u2 h u1)
  have u4 := forceTrue (fun h => c345 left right h h0 h1)
  have u5 := forceTrue (fun h => c43 left right u4 h u0)
  have u6 := forceFalse (fun h => c39 left right u4 h h0)
  have u7 := forceTrue (fun h => c44 left right u5 u3 h)
  have u8 := forceTrue (fun h => c346 left right h h0 h1)
  have u9 := forceTrue (fun h => c59 left right u7 u8 h)
  have u10 := forceFalse (fun h => c8 left right h1 u9 h)
  have u11 := forceTrue (fun h => c84 left right u9 h u1)
  exact c184 left right u11 u10 u6

private theorem c348 : before m (7, 11) = true → before m (11, 12) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c331 left right h h1)
  have u1 := forceTrue (fun h => c347 left right h h1)
  have u2 := forceTrue (fun h => c132 left right u1 h u0)
  have u3 := forceFalse (fun h => c126 left right u1 h u0)
  have u4 := forceFalse (fun h => c5 left right h1 h u0)
  have u5 := forceFalse (fun h => c8 left right h1 h0 h)
  have u6 := forceTrue (fun h => c335 left right h0 h u4)
  have u7 := forceFalse (fun h => c164 left right u2 h u5)
  have u8 := forceTrue (fun h => c11 left right h1 u6 h)
  have u9 := forceTrue (fun h => c176 left right u6 u5 h)
  have u10 := forceFalse (fun h => c241 left right h u3 u7)
  have u11 := forceTrue (fun h => c43 left right u8 h u0)
  have u12 := forceFalse (fun h => c10 left right h1 u9 h)
  have u13 := forceFalse (fun h => c15 left right h1 h u10)
  have u14 := forceTrue (fun h => c6 left right h1 u11 h)
  have u15 := forceFalse (fun h => c268 left right h u12 u13)
  exact c263 left right u14 u15 u0

private theorem c349 : before m (9, 11) = true → before m (11, 12) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c348 left right h h1)
  have u1 := forceFalse (fun h => c331 left right h h1)
  have u2 := forceTrue (fun h => c347 left right h h1)
  have u3 := forceTrue (fun h => c132 left right u2 h u1)
  have u4 := forceTrue (fun h => c343 left right h h1)
  have u5 := forceFalse (fun h => c5 left right h1 h u1)
  have u6 := forceTrue (fun h => c6 left right h1 h0 h)
  have u7 := forceTrue (fun h => c48 left right h0 h u5)
  have u8 := forceFalse (fun h => c45 left right h0 h u0)
  have u9 := forceFalse (fun h => c226 left right h u8 u1)
  have u10 := forceTrue (fun h => c111 left right u7 h u8)
  have u11 := forceTrue (fun h => c250 left right u6 h u9)
  have u12 := forceTrue (fun h => c118 left right u10 u3 h)
  exact c52 left right u4 u12 u11

private theorem c350 : before m (11, 12) = true → False := by
  intro h0
  have u0 := forceFalse (fun h => c331 left right h h0)
  have u1 := forceTrue (fun h => c343 left right h h0)
  have u2 := forceTrue (fun h => c347 left right h h0)
  have u3 := forceFalse (fun h => c348 left right h h0)
  have u4 := forceFalse (fun h => c78 left right h u3 u0)
  have u5 := forceFalse (fun h => c49 left right u1 h u4)
  have u6 := forceFalse (fun h => c349 left right h h0)
  have u7 := forceFalse (fun h => c43 left right h u6 u0)
  have u8 := forceFalse (fun h => c11 left right h0 h u7)
  have u9 := forceTrue (fun h => c298 left right h u5 u7)
  have u10 := forceFalse (fun h => c172 left right h u8 u7)
  exact c122 left right u2 u9 u10

private theorem c351 : before m (5, 7) = true → before m (9, 11) = false → before m (6, 10) = true → before m (7, 11) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceFalse (fun h => c265 left right h h1 u0)
  have u2 := forceTrue (fun h => c289 left right h h3 u0)
  have u3 := forceTrue (fun h => c108 left right h2 h0 h)
  have u4 := forceTrue (fun h => c150 left right u3 u2 h)
  have u5 := forceFalse (fun h => c127 left right h u4 u1)
  have u6 := forceFalse (fun h => c147 left right h u5 h3)
  have u7 := forceFalse (fun h => c158 left right h u6 u0)
  have u8 := forceTrue (fun h => c288 left right h u6 u0)
  have u9 := forceFalse (fun h => c113 left right h h0 u7)
  have u10 := forceTrue (fun h => c151 left right u3 u7 h)
  have u11 := forceFalse (fun h => c272 left right h u9 h1)
  have u12 := forceFalse (fun h => c59 left right h u10 h3)
  have u13 := forceFalse (fun h => c336 left right h u7 u10 u5)
  have u14 := forceFalse (fun h => c91 left right u10 h0 h)
  have u15 := forceFalse (fun h => c118 left right h h0 u13)
  have u16 := forceTrue (fun h => c283 left right u8 h u14)
  have u17 := forceTrue (fun h => c296 left right h u15 u12)
  exact c216 left right u17 u16 u11

private theorem c352 : before m (9, 11) = false → before m (10, 12) = false → before m (7, 11) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c299 left right h h2 u0)
  have u2 := forceTrue (fun h => c194 left right u1 h h1)
  have u3 := forceFalse (fun h => c33 left right h u2 h2)
  have u4 := forceTrue (fun h => c303 left right h u3 u0)
  have u5 := forceTrue (fun h => c302 left right h h2 u0)
  have u6 := forceFalse (fun h => c43 left right h h0 h1)
  have u7 := forceFalse (fun h => c265 left right h h0 u0)
  have u8 := forceFalse (fun h => c351 left right h h0 u4 h2)
  have u9 := forceFalse (fun h => c132 left right h u8 h1)
  have u10 := forceTrue (fun h => c193 left right u1 h u8)
  have u11 := forceFalse (fun h => c147 left right h u9 h2)
  have u12 := forceFalse (fun h => c101 left right h u10 u6)
  have u13 := forceFalse (fun h => c158 left right h u11 u0)
  have u14 := forceTrue (fun h => c288 left right h u11 u0)
  have u15 := forceFalse (fun h => c50 left right h u4 u12)
  have u16 := forceFalse (fun h => c221 left right h u14 u7)
  have u17 := forceFalse (fun h => c230 left right h u16 h2)
  have u18 := forceFalse (fun h => c120 left right u5 h u16)
  have u19 := forceFalse (fun h => c196 left right u10 h u18)
  have u20 := forceTrue (fun h => c291 left right u19 u8 h)
  have u21 := forceTrue (fun h => c283 left right u14 h u19)
  have u22 := forceFalse (fun h => c336 left right h u13 u20 u9)
  have u23 := forceTrue (fun h => c295 left right h u22 u15)
  have u24 := forceTrue (fun h => c195 left right u10 u23 h)
  have u25 := forceTrue (fun h => c216 left right u24 u21 h)
  have u26 := forceTrue (fun h => c272 left right u25 h h0)
  have u27 := forceTrue (fun h => c267 left right u25 h u17)
  exact c115 left right u26 u10 u27

private theorem c353 : before m (10, 12) = false → before m (7, 11) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c299 left right h h1 u0)
  have u2 := forceTrue (fun h => c194 left right u1 h h0)
  have u3 := forceFalse (fun h => c33 left right h u2 h1)
  have u4 := forceTrue (fun h => c303 left right h u3 u0)
  have u5 := forceTrue (fun h => c352 left right h h0 h1)
  have u6 := forceFalse (fun h => c46 left right u5 h h1)
  have u7 := forceFalse (fun h => c45 left right u5 h h1)
  have u8 := forceFalse (fun h => c226 left right h u7 h0)
  have u9 := forceTrue (fun h => c111 left right u4 h u7)
  have u10 := forceTrue (fun h => c185 left right u2 h u7)
  have u11 := forceFalse (fun h => c237 left right h u8 u6)
  have u12 := forceFalse (fun h => c54 left right h u10 u0)
  have u13 := forceFalse (fun h => c232 left right h u11 u7)
  have u14 := forceFalse (fun h => c181 left right u2 h u13)
  have u15 := forceTrue (fun h => c293 left right u14 h u3)
  have u16 := forceFalse (fun h => c189 left right u10 h u14)
  have u17 := forceTrue (fun h => c73 left right u15 h u12)
  have u18 := forceTrue (fun h => c44 left right u5 u15 h)
  have u19 := forceTrue (fun h => c291 left right u16 h u7)
  have u20 := forceFalse (fun h => c64 left right u18 h u12)
  have u21 := forceTrue (fun h => c118 left right u9 u19 h)
  have u22 := forceFalse (fun h => c124 left right h u17 u20)
  exact c70 left right u15 u21 u22

private theorem c354 : before m (5, 10) = true → before m (4, 12) = true → before m (7, 10) = false → before m (7, 11) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c353 left right h h3)
  have u2 := forceTrue (fun h => c289 left right h h3 u0)
  have u3 := forceTrue (fun h => c150 left right h0 u2 h)
  have u4 := forceTrue (fun h => c151 left right h0 h h2)
  have u5 := forceTrue (fun h => c273 left right u3 h h2)
  have u6 := forceTrue (fun h => c158 left right u4 h u0)
  have u7 := forceFalse (fun h => c56 left right h u5 u0)
  have u8 := forceTrue (fun h => c143 left right u6 u2 h)
  have u9 := forceTrue (fun h => c169 left right h1 h u7)
  have u10 := forceFalse (fun h => c33 left right h u9 h3)
  have u11 := forceFalse (fun h => c29 left right u1 h u10)
  have u12 := forceFalse (fun h => c144 left right u6 h u11)
  exact c268 left right u8 u12 u11

private theorem c355 : before m (5, 7) = true → before m (7, 10) = false → before m (7, 11) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c353 left right h h2)
  have u2 := forceTrue (fun h => c299 left right h h2 u0)
  have u3 := forceTrue (fun h => c289 left right h h2 u0)
  have u4 := forceTrue (fun h => c27 left right u1 h0 h)
  have u5 := forceTrue (fun h => c122 left right u4 u2 h)
  have u6 := forceFalse (fun h => c354 left right h u5 h1 h2)
  have u7 := forceFalse (fun h => c108 left right h h0 u6)
  have u8 := forceTrue (fun h => c303 left right u7 h u0)
  have u9 := forceFalse (fun h => c33 left right u8 h h2)
  have u10 := forceTrue (fun h => c31 left right u8 u4 h)
  have u11 := forceTrue (fun h => c169 left right u5 u9 h)
  have u12 := forceTrue (fun h => c143 left right u10 u3 h)
  have u13 := forceFalse (fun h => c56 left right u11 h u0)
  have u14 := forceTrue (fun h => c270 left right u12 h h2)
  exact c273 left right u14 u13 h1

private theorem c356 : before m (5, 12) = true → before m (7, 10) = false → before m (7, 11) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c353 left right h h2)
  have u2 := forceTrue (fun h => c299 left right h h2 u0)
  have u3 := forceFalse (fun h => c355 left right h h1 h2)
  have u4 := forceTrue (fun h => c193 left right u2 h u3)
  have u5 := forceTrue (fun h => c291 left right h u3 h1)
  have u6 := forceTrue (fun h => c196 left right u4 u5 h)
  have u7 := forceTrue (fun h => c242 left right u6 h u0)
  have u8 := forceTrue (fun h => c29 left right u1 u7 h)
  have u9 := forceFalse (fun h => c33 left right u8 h h2)
  have u10 := forceTrue (fun h => c122 left right h0 u2 h)
  have u11 := forceTrue (fun h => c31 left right u8 h0 h)
  have u12 := forceTrue (fun h => c169 left right u10 u9 h)
  have u13 := forceTrue (fun h => c139 left right u11 u4 h)
  have u14 := forceFalse (fun h => c54 left right u12 h u0)
  exact c177 left right u13 u14 h2

private theorem c357 : before m (7, 10) = false → before m (7, 11) = false → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c353 left right h h1)
  have u2 := forceTrue (fun h => c302 left right h h1 u0)
  have u3 := forceTrue (fun h => c299 left right h h1 u0)
  have u4 := forceFalse (fun h => c355 left right h h0 h1)
  have u5 := forceTrue (fun h => c193 left right u3 h u4)
  have u6 := forceTrue (fun h => c291 left right h u4 h0)
  have u7 := forceTrue (fun h => c196 left right u5 u6 h)
  have u8 := forceTrue (fun h => c242 left right u7 h u0)
  have u9 := forceTrue (fun h => c120 left right u2 u7 h)
  have u10 := forceTrue (fun h => c29 left right u1 u8 h)
  have u11 := forceFalse (fun h => c33 left right u10 h h1)
  have u12 := forceFalse (fun h => c356 left right h h0 h1)
  have u13 := forceFalse (fun h => c26 left right u1 h u12)
  have u14 := forceTrue (fun h => c34 left right u10 h u13)
  have u15 := forceFalse (fun h => c178 left right h u11 u13)
  have u16 := forceTrue (fun h => c221 left right u9 u14 h)
  exact c264 left right u16 u15 u0

private theorem c358 : before m (7, 11) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c289 left right h h0 u0)
  have u2 := forceTrue (fun h => c353 left right h h0)
  have u3 := forceTrue (fun h => c357 left right h h0)
  have u4 := forceTrue (fun h => c25 left right u2 u3 h)
  have u5 := forceFalse (fun h => c45 left right h u3 h0)
  have u6 := forceFalse (fun h => c265 left right h u5 u0)
  have u7 := forceFalse (fun h => c221 left right u4 h u6)
  have u8 := forceTrue (fun h => c288 left right u7 h u0)
  have u9 := forceTrue (fun h => c147 left right u8 h h0)
  have u10 := forceTrue (fun h => c143 left right u8 u1 h)
  have u11 := forceFalse (fun h => c127 left right u9 h u6)
  exact c270 left right u10 u11 h0

private theorem c360 : before m (2, 6) = true → before m (6, 8) = false → before m (2, 5) = false → before m (5, 8) = true → before m (5, 7) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceTrue (fun h => c241 left right h0 h2 h)
  have u2 := forceTrue (fun h => c165 left right h4 h0 h)
  have u3 := forceTrue (fun h => c159 left right h3 u1 h)
  have u4 := forceTrue (fun h => c239 left right u2 h2 h)
  have u5 := forceFalse (fun h => c188 left right u3 h h1)
  exact c81 left right u0 u4 u5

private theorem c361 : before m (5, 12) = true → before m (9, 11) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceFalse (fun h => c265 left right h h1 u1)
  have u3 := forceTrue (fun h => c88 left right u0 h h1)
  have u4 := forceFalse (fun h => c127 left right h0 h u2)
  have u5 := forceFalse (fun h => c128 left right h0 h u2)
  have u6 := forceFalse (fun h => c271 left right h u4 h1)
  have u7 := forceFalse (fun h => c104 left right h u6 u1)
  have u8 := forceTrue (fun h => c135 left right h0 h u7)
  have u9 := forceTrue (fun h => c131 left right h0 h u7)
  have u10 := forceTrue (fun h => c133 left right h0 h u7)
  have u11 := forceFalse (fun h => c110 left right h u4 u7)
  have u12 := forceFalse (fun h => c91 left right u3 u9 h)
  have u13 := forceTrue (fun h => c90 left right u3 u10 h)
  have u14 := forceFalse (fun h => c160 left right u10 h u5)
  have u15 := forceFalse (fun h => c89 left right u3 h u11)
  have u16 := forceFalse (fun h => c360 left right h u15 u12 u10 u9)
  have u17 := forceTrue (fun h => c292 left right u16 u11 h)
  have u18 := forceFalse (fun h => c183 left right h u16 u11)
  have u19 := forceTrue (fun h => c25 left right u17 u3 h)
  have u20 := forceFalse (fun h => c148 left right u13 h u18)
  have u21 := forceFalse (fun h => c304 left right h u8 u19 u4 u18 u11 u17)
  have u22 := forceFalse (fun h => c217 left right h u14 u20)
  have u23 := forceFalse (fun h => c65 left right h u21 h1)
  exact c296 left right u22 u15 u23

private theorem c362 : before m (5, 8) = true → before m (4, 6) = false → before m (9, 11) = false → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c361 left right h h2)
  have u2 := forceTrue (fun h => c88 left right u0 h h2)
  have u3 := forceTrue (fun h => c79 left right u0 h0 h)
  have u4 := forceTrue (fun h => c336 left right h0 h u2 u1)
  have u5 := forceFalse (fun h => c98 left right h u3 u1)
  have u6 := forceTrue (fun h => c155 left right u4 h u5)
  have u7 := forceFalse (fun h => c338 left right u2 h h0 u5 u1)
  have u8 := forceTrue (fun h => c167 left right u6 h u1)
  have u9 := forceTrue (fun h => c163 left right h0 h u7)
  have u10 := forceTrue (fun h => c241 left right u8 h h1)
  exact c91 left right u2 u9 u10

private theorem c365 : before m (5, 11) = false → before m (5, 9) = false → before m (1, 7) = false → before m (10, 11) = true → before m (9, 11) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceFalse (fun h => c265 left right h h4 u1)
  have u3 := forceTrue (fun h => c88 left right u0 h h4)
  have u4 := forceTrue (fun h => c34 left right h3 h h0)
  have u5 := forceFalse (fun h => c221 left right h u4 u2)
  have u6 := forceFalse (fun h => c238 left right h u4 h2)
  have u7 := forceFalse (fun h => c25 left right h u3 u5)
  have u8 := forceFalse (fun h => c234 left right h u6 h1)
  have u9 := forceTrue (fun h => c35 left right h3 h u7)
  exact c229 left right u9 u8 h0

private theorem c366 : before m (5, 11) = true → before m (5, 8) = false → before m (5, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c51 left right h h0 h2)
  exact c146 left right h0 h1 u0

private theorem c367 : before m (5, 11) = false → before m (10, 11) = true → before m (9, 11) = false → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceFalse (fun h => c265 left right h h2 u1)
  have u3 := forceTrue (fun h => c88 left right u0 h h2)
  have u4 := forceTrue (fun h => c34 left right h1 h h0)
  have u5 := forceFalse (fun h => c32 left right h1 h h0)
  have u6 := forceTrue (fun h => c365 left right h0 u5 h h1 h2)
  have u7 := forceFalse (fun h => c221 left right h u4 u2)
  have u8 := forceFalse (fun h => c97 left right h u6 u2)
  have u9 := forceFalse (fun h => c25 left right h u3 u7)
  have u10 := forceFalse (fun h => c237 left right h u7 u8)
  have u11 := forceTrue (fun h => c35 left right h1 h u9)
  exact c229 left right u11 u10 h0

private theorem c368 : before m (4, 10) = false → before m (9, 11) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c361 left right h h1)
  have u2 := forceTrue (fun h => c84 left right u0 h0 h)
  have u3 := forceFalse (fun h => c179 left right h h0 h1)
  have u4 := forceTrue (fun h => c367 left right h u2 h1)
  have u5 := forceFalse (fun h => c139 left right u4 h u3)
  have u6 := forceTrue (fun h => c366 left right u4 h u1)
  exact c362 left right u6 u5 h1

private theorem c369 : before m (6, 12) = false → before m (5, 8) = true → before m (7, 10) = true → before m (5, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c338 left right h2 h h1 h0 h3)
  have u1 := forceTrue (fun h => c336 left right h1 h h2 h3)
  have u2 := forceTrue (fun h => c163 left right h1 h u0)
  have u3 := forceTrue (fun h => c155 left right u1 h h0)
  have u4 := forceFalse (fun h => c91 left right h2 u2 h)
  have u5 := forceTrue (fun h => c167 left right u3 h h3)
  exact c360 left right u5 u0 u4 h1 u2

private theorem c370 : before m (5, 11) = true → before m (9, 11) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c361 left right h h1)
  have u2 := forceTrue (fun h => c88 left right u0 h h1)
  have u3 := forceFalse (fun h => c98 left right h h0 u1)
  have u4 := forceTrue (fun h => c366 left right h0 h u1)
  exact c369 left right u3 u4 u2 u1

private theorem c371 : before m (9, 11) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c358 left right h)
  have u2 := forceFalse (fun h => c265 left right h h0 u0)
  have u3 := forceTrue (fun h => c368 left right h h0)
  have u4 := forceTrue (fun h => c80 left right u1 u3 h)
  have u5 := forceFalse (fun h => c174 left right u4 h h0)
  have u6 := forceFalse (fun h => c370 left right h h0)
  have u7 := forceTrue (fun h => c176 left right u4 h u6)
  have u8 := forceTrue (fun h => c288 left right h u6 u0)
  have u9 := forceFalse (fun h => c200 left right h u8 u2)
  have u10 := forceTrue (fun h => c284 left right u8 u5 h)
  have u11 := forceFalse (fun h => c82 left right u1 h u9)
  exact c192 left right u7 u10 u11

private theorem c372 : before m (2, 5) = false → before m (2, 7) = true → before m (1, 5) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c358 left right h)
  have u2 := forceTrue (fun h => c283 left right h2 h h0)
  have u3 := forceTrue (fun h => c239 left right h1 h0 h)
  have u4 := forceFalse (fun h => c201 left right h u2 u0)
  exact c82 left right u1 u3 u4

private theorem c373 : before m (4, 10) = true → before m (3, 7) = false → before m (2, 5) = true → before m (5, 8) = false → before m (5, 12) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceFalse (fun h => c366 left right h h3 h4)
  have u3 := forceTrue (fun h => c288 left right h u2 u1)
  have u4 := forceTrue (fun h => c80 left right u0 h0 h)
  have u5 := forceTrue (fun h => c176 left right u4 h u2)
  have u6 := forceFalse (fun h => c192 left right u5 h h1)
  have u7 := forceTrue (fun h => c295 left right u6 h3 h)
  have u8 := forceFalse (fun h => c56 left right u7 h u1)
  have u9 := forceTrue (fun h => c53 left right u7 h0 h)
  have u10 := forceFalse (fun h => c256 left right h u8 h4)
  have u11 := forceTrue (fun h => c168 left right u9 h2 h)
  exact c221 left right u11 u3 u10

private theorem c374 : before m (1, 12) = false → before m (1, 7) = true → before m (2, 9) = true → before m (1, 5) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c221 left right h h3 h0)
  have u1 := forceFalse (fun h => c97 left right h h1 h0)
  exact c237 left right h2 u0 u1

private theorem c376 : before m (4, 10) = true → before m (2, 5) = true → before m (6, 12) = false → before m (7, 10) = true → before m (5, 8) = false → before m (5, 12) = false → False := by
  intro h0 h1 h2 h3 h4 h5
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceTrue (fun h => c371 left right h)
  have u3 := forceFalse (fun h => c366 left right h h4 h5)
  have u4 := forceTrue (fun h => c288 left right h u3 u1)
  have u5 := forceTrue (fun h => c373 left right h0 h h1 h4 h5)
  have u6 := forceTrue (fun h => c82 left right u0 u5 h)
  have u7 := forceTrue (fun h => c200 left right u6 u4 h)
  have u8 := forceTrue (fun h => c256 left right u7 h h5)
  have u9 := forceFalse (fun h => c116 left right h u7 h2)
  have u10 := forceFalse (fun h => c56 left right h u8 u1)
  have u11 := forceTrue (fun h => c295 left right h h4 u10)
  have u12 := forceFalse (fun h => c64 left right h u6 u10)
  have u13 := forceTrue (fun h => c180 left right h0 u11 h)
  have u14 := forceFalse (fun h => c44 left right u2 h u12)
  have u15 := forceTrue (fun h => c207 left right u13 h u14)
  have u16 := forceFalse (fun h => c112 left right h u9 u14)
  exact c89 left right h3 u15 u16

private theorem c377 : before m (2, 7) = true → before m (6, 12) = false → before m (7, 10) = true → before m (5, 8) = false → before m (5, 12) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceFalse (fun h => c366 left right h h3 h4)
  have u3 := forceTrue (fun h => c288 left right h u2 u1)
  have u4 := forceTrue (fun h => c238 left right h0 u3 h)
  have u5 := forceTrue (fun h => c372 left right h h0 u3)
  have u6 := forceFalse (fun h => c376 left right h u5 h1 h2 h3 h4)
  have u7 := forceTrue (fun h => c84 left right u0 u6 h)
  have u8 := forceFalse (fun h => c178 left right h u6 u2)
  have u9 := forceFalse (fun h => c264 left right h u8 u1)
  have u10 := forceFalse (fun h => c221 left right h u3 u9)
  have u11 := forceFalse (fun h => c374 left right u9 u4 h u3)
  have u12 := forceFalse (fun h => c25 left right h h2 u10)
  have u13 := forceFalse (fun h => c229 left right h u11 u2)
  exact c35 left right u7 u13 u12

private theorem c378 : before m (6, 12) = false → before m (7, 10) = true → before m (5, 8) = false → before m (5, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c358 left right h)
  have u2 := forceFalse (fun h => c366 left right h h2 h3)
  have u3 := forceTrue (fun h => c288 left right h u2 u0)
  have u4 := forceFalse (fun h => c158 left right h u2 u0)
  have u5 := forceFalse (fun h => c377 left right h h0 h1 h2 h3)
  have u6 := forceFalse (fun h => c234 left right h u5 u4)
  have u7 := forceFalse (fun h => c229 left right h u6 u2)
  have u8 := forceFalse (fun h => c83 left right u1 h u7)
  have u9 := forceFalse (fun h => c242 left right h u7 u0)
  have u10 := forceFalse (fun h => c25 left right h h1 u8)
  have u11 := forceTrue (fun h => c292 left right u9 h u10)
  have u12 := forceFalse (fun h => c35 left right h u7 u10)
  have u13 := forceFalse (fun h => c50 left right h u11 h0)
  have u14 := forceTrue (fun h => c301 left right h u12 u0)
  have u15 := forceTrue (fun h => c335 left right u1 h u12)
  have u16 := forceTrue (fun h => c295 left right h h2 u13)
  have u17 := forceFalse (fun h => c376 left right u14 h h0 h1 h2 h3)
  have u18 := forceTrue (fun h => c176 left right u15 h u2)
  have u19 := forceTrue (fun h => c283 left right u3 h u17)
  have u20 := forceTrue (fun h => c192 left right u18 u16 h)
  have u21 := forceFalse (fun h => c201 left right h u19 u0)
  exact c82 left right u1 u20 u21

private theorem c379 : before m (6, 12) = true → before m (5, 8) = false → before m (5, 12) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c358 left right h)
  have u2 := forceFalse (fun h => c366 left right h h1 h2)
  have u3 := forceTrue (fun h => c104 left right h0 h u0)
  have u4 := forceTrue (fun h => c103 left right h0 u3 h)
  have u5 := forceTrue (fun h => c264 left right u4 h u0)
  have u6 := forceTrue (fun h => c256 left right u4 h h2)
  have u7 := forceTrue (fun h => c176 left right u5 h u2)
  have u8 := forceTrue (fun h => c175 left right u5 h u2)
  have u9 := forceFalse (fun h => c56 left right h u6 u0)
  have u10 := forceTrue (fun h => c101 left right h0 u8 h)
  have u11 := forceTrue (fun h => c85 left right u1 h u9)
  have u12 := forceTrue (fun h => c295 left right h h1 u9)
  have u13 := forceFalse (fun h => c37 left right u10 h u7)
  have u14 := forceTrue (fun h => c192 left right u7 u12 h)
  have u15 := forceTrue (fun h => c86 left right u1 u13 h)
  exact c60 left right u15 u11 u14

private theorem c380 : before m (4, 11) = true → before m (7, 10) = false → before m (5, 11) = false → before m (5, 8) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c358 left right h)
  have u2 := forceTrue (fun h => c87 left right u1 h1 h)
  have u3 := forceTrue (fun h => c178 left right h0 h h2)
  have u4 := forceTrue (fun h => c176 left right h0 h h2)
  have u5 := forceTrue (fun h => c185 left right u3 h h1)
  have u6 := forceFalse (fun h => c54 left right h u5 u0)
  have u7 := forceTrue (fun h => c85 left right u1 h u6)
  have u8 := forceTrue (fun h => c295 left right h h3 u6)
  have u9 := forceFalse (fun h => c60 left right u2 u7 h)
  exact c192 left right u4 u8 u9

private theorem c381 : before m (2, 9) = true → before m (1, 12) = false → before m (1, 5) = true → before m (5, 9) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c234 left right h0 h h3)
  have u1 := forceFalse (fun h => c374 left right h1 h h0 h2)
  exact c238 left right u0 h2 u1

private theorem c382 : before m (5, 8) = false → before m (5, 12) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c371 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceTrue (fun h => c358 left right h)
  have u3 := forceFalse (fun h => c366 left right h h0 h1)
  have u4 := forceFalse (fun h => c158 left right h u3 u1)
  have u5 := forceTrue (fun h => c288 left right h u3 u1)
  have u6 := forceFalse (fun h => c379 left right h h0 h1)
  have u7 := forceFalse (fun h => c378 left right u6 h h0 h1)
  have u8 := forceFalse (fun h => c380 left right h u7 u3 h0)
  have u9 := forceTrue (fun h => c335 left right u2 u8 h)
  have u10 := forceFalse (fun h => c264 left right h u8 u1)
  have u11 := forceFalse (fun h => c381 left right h u10 u5 u4)
  have u12 := forceFalse (fun h => c229 left right h u11 u3)
  have u13 := forceFalse (fun h => c242 left right h u12 u1)
  have u14 := forceTrue (fun h => c35 left right u9 u12 h)
  have u15 := forceTrue (fun h => c30 left right u14 h h1)
  have u16 := forceTrue (fun h => c20 left right u14 u0 h)
  have u17 := forceFalse (fun h => c196 left right h u15 u13)
  exact c42 left right u16 u17 u6

private theorem c384 : before m (4, 7) = false → before m (5, 9) = true → before m (2, 11) = true → before m (1, 5) = false → before m (5, 12) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceTrue (fun h => c371 left right h)
  have u2 := forceTrue (fun h => c382 left right h h4)
  have u3 := forceTrue (fun h => c79 left right u0 u2 h)
  have u4 := forceFalse (fun h => c98 left right h u3 h4)
  have u5 := forceTrue (fun h => c155 left right h1 h u4)
  have u6 := forceTrue (fun h => c167 left right u5 h h4)
  have u7 := forceFalse (fun h => c369 left right u4 u2 h h4)
  have u8 := forceTrue (fun h => c87 left right u0 u7 h)
  have u9 := forceFalse (fun h => c63 left right u8 u2 h)
  have u10 := forceTrue (fun h => c306 left right h h2 h0 h1 u1)
  have u11 := forceTrue (fun h => c308 left right h u10 u6 u9 h3)
  have u12 := forceTrue (fun h => c159 left right u2 u11 h)
  have u13 := forceFalse (fun h => c164 left right h u11 h0)
  have u14 := forceTrue (fun h => c191 left right u12 h0 h)
  have u15 := forceTrue (fun h => c291 left right h u13 u7)
  have u16 := forceFalse (fun h => c62 left right u8 u14 h)
  have u17 := forceFalse (fun h => c243 left right u15 h h3)
  exact c266 left right u10 u17 u16

private theorem c385 : before m (5, 9) = true → before m (2, 11) = true → before m (1, 5) = false → before m (5, 12) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceTrue (fun h => c382 left right h h3)
  have u2 := forceTrue (fun h => c79 left right u0 u1 h)
  have u3 := forceFalse (fun h => c51 left right h u2 h3)
  have u4 := forceTrue (fun h => c85 left right u0 h u3)
  have u5 := forceFalse (fun h => c98 left right h u2 h3)
  have u6 := forceFalse (fun h => c369 left right u5 u1 h h3)
  have u7 := forceTrue (fun h => c87 left right u0 u6 h)
  have u8 := forceFalse (fun h => c60 left right u7 u4 h)
  have u9 := forceFalse (fun h => c63 left right u7 u1 h)
  have u10 := forceFalse (fun h => c26 left right h u2 h3)
  have u11 := forceTrue (fun h => c155 left right h0 h u5)
  have u12 := forceTrue (fun h => c167 left right u11 h h3)
  have u13 := forceTrue (fun h => c384 left right h h0 h1 h2 h3)
  have u14 := forceTrue (fun h => c194 left right u13 h u10)
  have u15 := forceFalse (fun h => c182 left right u14 h u6)
  have u16 := forceFalse (fun h => c244 left right h u15 u9)
  have u17 := forceTrue (fun h => c291 left right u16 h u6)
  have u18 := forceFalse (fun h => c239 left right h u16 u8)
  exact c165 left right u17 u12 u18

private theorem c386 : before m (5, 9) = false → before m (5, 12) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceTrue (fun h => c382 left right h h1)
  have u2 := forceTrue (fun h => c79 left right u0 u1 h)
  have u3 := forceFalse (fun h => c51 left right h u2 h1)
  have u4 := forceTrue (fun h => c85 left right u0 h u3)
  have u5 := forceFalse (fun h => c98 left right h u2 h1)
  have u6 := forceFalse (fun h => c369 left right u5 u1 h h1)
  have u7 := forceTrue (fun h => c87 left right u0 u6 h)
  have u8 := forceFalse (fun h => c60 left right u7 u4 h)
  have u9 := forceFalse (fun h => c63 left right u7 u1 h)
  have u10 := forceFalse (fun h => c26 left right h u2 h1)
  have u11 := forceFalse (fun h => c226 left right h u6 u10)
  have u12 := forceFalse (fun h => c38 left right h u2 h1)
  have u13 := forceFalse (fun h => c70 left right h u1 h1)
  have u14 := forceFalse (fun h => c94 left right h u1 h0)
  have u15 := forceFalse (fun h => c152 left right h h0 u13)
  have u16 := forceFalse (fun h => c237 left right h u11 u14)
  have u17 := forceFalse (fun h => c107 left right h u1 u15)
  have u18 := forceFalse (fun h => c248 left right h u16 u12)
  have u19 := forceTrue (fun h => c292 left right h u17 u10)
  have u20 := forceFalse (fun h => c244 left right h u18 u9)
  have u21 := forceTrue (fun h => c291 left right u20 h u6)
  have u22 := forceFalse (fun h => c239 left right h u20 u8)
  exact c165 left right u21 u19 u22

private theorem c387 : before m (5, 12) = false → False := by
  intro h0
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceTrue (fun h => c382 left right h h0)
  have u3 := forceTrue (fun h => c79 left right u0 u2 h)
  have u4 := forceFalse (fun h => c26 left right h u3 h0)
  have u5 := forceFalse (fun h => c98 left right h u3 h0)
  have u6 := forceFalse (fun h => c369 left right u5 u2 h h0)
  have u7 := forceTrue (fun h => c87 left right u0 u6 h)
  have u8 := forceFalse (fun h => c63 left right u7 u2 h)
  have u9 := forceTrue (fun h => c386 left right h h0)
  have u10 := forceTrue (fun h => c155 left right u9 h u5)
  have u11 := forceTrue (fun h => c167 left right u10 h h0)
  have u12 := forceTrue (fun h => c242 left right u11 h u1)
  have u13 := forceTrue (fun h => c385 left right u9 u12 h h0)
  have u14 := forceTrue (fun h => c153 left right u9 u13 h)
  have u15 := forceTrue (fun h => c166 left right u10 u13 h)
  have u16 := forceFalse (fun h => c116 left right h u14 u5)
  have u17 := forceTrue (fun h => c156 left right u9 h u16)
  have u18 := forceTrue (fun h => c164 left right u17 u15 h)
  have u19 := forceTrue (fun h => c165 left right u17 u11 h)
  have u20 := forceTrue (fun h => c194 left right u18 h u4)
  have u21 := forceTrue (fun h => c372 left right h u19 u13)
  have u22 := forceFalse (fun h => c182 left right u20 h u6)
  exact c244 left right u21 u22 u8

private theorem c388 : before m (7, 10) = false → before m (2, 11) = true → before m (1, 10) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c358 left right h)
  have u2 := forceTrue (fun h => c387 left right h)
  have u3 := forceTrue (fun h => c87 left right u1 h0 h)
  have u4 := forceTrue (fun h => c273 left right h2 h h0)
  have u5 := forceFalse (fun h => c56 left right h u4 u0)
  have u6 := forceFalse (fun h => c75 left right h h0 u5)
  have u7 := forceFalse (fun h => c64 left right u3 h u5)
  have u8 := forceFalse (fun h => c23 left right h u1 u6)
  have u9 := forceFalse (fun h => c123 left right u2 h u7)
  have u10 := forceFalse (fun h => c126 left right u2 h u8)
  exact c228 left right h1 u10 u9

private theorem c389 : before m (2, 5) = false → before m (2, 11) = true → before m (1, 5) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c387 left right h)
  have u2 := forceTrue (fun h => c283 left right h2 h h0)
  have u3 := forceTrue (fun h => c228 left right h1 h0 h)
  have u4 := forceFalse (fun h => c201 left right h u2 u0)
  exact c123 left right u1 u3 u4

private theorem c390 : before m (3, 12) = false → before m (4, 12) = true → before m (10, 12) = true → before m (7, 10) = true → before m (1, 12) = true → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceTrue (fun h => c371 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceTrue (fun h => c20 left right h2 u0 h)
  have u3 := forceTrue (fun h => c25 left right h2 h3 h)
  have u4 := forceTrue (fun h => c255 left right h4 h h0)
  have u5 := forceTrue (fun h => c223 left right u3 h h0)
  have u6 := forceFalse (fun h => c56 left right h u4 u1)
  have u7 := forceFalse (fun h => c22 left right h2 h u5)
  have u8 := forceTrue (fun h => c169 left right h1 h u6)
  have u9 := forceTrue (fun h => c92 left right h3 h u7)
  have u10 := forceTrue (fun h => c28 left right h2 u8 h)
  exact c37 left right u2 u9 u10

private theorem c391 : before m (8, 12) = false → before m (3, 12) = true → before m (4, 12) = true → before m (10, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c371 left right h)
  have u1 := forceTrue (fun h => c358 left right h)
  have u2 := forceTrue (fun h => c20 left right h3 u0 h)
  have u3 := forceFalse (fun h => c64 left right h h1 h0)
  have u4 := forceTrue (fun h => c169 left right h2 h h0)
  have u5 := forceTrue (fun h => c86 left right u1 h u3)
  have u6 := forceTrue (fun h => c28 left right h3 u4 h)
  exact c37 left right u2 u5 u6

private theorem c392 : before m (5, 9) = true → before m (5, 8) = false → before m (2, 9) = true → before m (10, 12) = true → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c371 left right h)
  have u1 := forceTrue (fun h => c387 left right h)
  have u2 := forceFalse (fun h => c125 left right u1 h h1)
  have u3 := forceTrue (fun h => c134 left right u1 h1 h)
  have u4 := forceTrue (fun h => c20 left right h3 u0 h)
  have u5 := forceTrue (fun h => c157 left right h0 h1 h)
  have u6 := forceTrue (fun h => c69 left right u3 h0 h)
  have u7 := forceFalse (fun h => c37 left right u4 u5 h)
  have u8 := forceTrue (fun h => c149 left right u6 h2 h)
  have u9 := forceFalse (fun h => c28 left right h3 h u7)
  exact c231 left right u8 u2 u9

private theorem c393 : before m (2, 11) = true → before m (1, 5) = true → False := by
  intro h0 h1
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceTrue (fun h => c387 left right h)
  have u2 := forceTrue (fun h => c129 left right u1 h1 h)
  have u3 := forceTrue (fun h => c127 left right u1 u2 h)
  have u4 := forceTrue (fun h => c264 left right u3 h u0)
  have u5 := forceTrue (fun h => c388 left right h h0 u2)
  have u6 := forceTrue (fun h => c389 left right h h0 h1)
  have u7 := forceTrue (fun h => c126 left right u1 u6 h)
  have u8 := forceFalse (fun h => c91 left right u5 h u6)
  have u9 := forceTrue (fun h => c131 left right u1 u8 h)
  have u10 := forceTrue (fun h => c99 left right u9 u4 h)
  have u11 := forceTrue (fun h => c390 left right h u10 u7 u5 u3)
  have u12 := forceFalse (fun h => c201 left right u11 h u0)
  have u13 := forceTrue (fun h => c203 left right u11 h u0)
  have u14 := forceTrue (fun h => c210 left right u13 h1 h)
  have u15 := forceTrue (fun h => c274 left right u14 u12 h)
  have u16 := forceTrue (fun h => c391 left right h u11 u10 u7)
  have u17 := forceFalse (fun h => c52 left right u16 h h1)
  have u18 := forceFalse (fun h => c125 left right u1 h u17)
  have u19 := forceFalse (fun h => c392 left right h u17 u15 u7)
  have u20 := forceTrue (fun h => c236 left right u15 u18 h)
  exact c93 left right u20 u1 u19

private theorem c394 : before m (1, 5) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceTrue (fun h => c387 left right h)
  have u2 := forceFalse (fun h => c350 left right h)
  have u3 := forceTrue (fun h => c129 left right u1 h0 h)
  have u4 := forceTrue (fun h => c127 left right u1 u3 h)
  have u5 := forceFalse (fun h => c393 left right h h0)
  have u6 := forceFalse (fun h => c83 left right u0 h u5)
  have u7 := forceFalse (fun h => c144 left right h h0 u5)
  have u8 := forceTrue (fun h => c254 left right u4 h u6)
  have u9 := forceTrue (fun h => c137 left right u1 u7 h)
  exact c56 left right u9 u8 u2

private theorem c396 : before m (5, 8) = false → before m (7, 9) = true → before m (10, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c387 left right h)
  have u1 := forceTrue (fun h => c93 left right h1 u0 h)
  have u2 := forceTrue (fun h => c134 left right u0 h0 h)
  have u3 := forceFalse (fun h => c392 left right u1 h0 h h2)
  have u4 := forceTrue (fun h => c66 left right u2 h1 h)
  have u5 := forceFalse (fun h => c96 left right h1 h u3)
  exact c25 left right h2 u4 u5

private theorem c397 : before m (5, 8) = true → before m (8, 12) = true → before m (9, 12) = true → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceFalse (fun h => c56 left right h1 h u0)
  have u2 := forceFalse (fun h => c54 left right h1 h u0)
  have u3 := forceFalse (fun h => c159 left right h0 h u2)
  have u4 := forceFalse (fun h => c162 left right h0 h u2)
  have u5 := forceTrue (fun h => c42 left right h2 u3 h)
  have u6 := forceFalse (fun h => c217 left right h u4 u3)
  have u7 := forceTrue (fun h => c104 left right u5 h u0)
  have u8 := forceFalse (fun h => c202 left right h u6 u0)
  have u9 := forceTrue (fun h => c103 left right u5 u7 h)
  exact c255 left right u9 u1 u8

private theorem c398 : before m (5, 8) = false → before m (10, 12) = true → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c387 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceFalse (fun h => c394 left right h)
  have u3 := forceTrue (fun h => c133 left right u0 h0 h)
  have u4 := forceFalse (fun h => c396 left right h0 h h1)
  have u5 := forceTrue (fun h => c104 left right u3 h u1)
  have u6 := forceFalse (fun h => c157 left right h h0 u4)
  have u7 := forceTrue (fun h => c103 left right u3 u5 h)
  exact c252 left right u7 u2 u6

private theorem c399 : before m (10, 12) = true → False := by
  intro h0
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceTrue (fun h => c371 left right h)
  have u2 := forceFalse (fun h => c394 left right h)
  have u3 := forceTrue (fun h => c23 left right h0 u0 h)
  have u4 := forceTrue (fun h => c20 left right h0 u1 h)
  have u5 := forceTrue (fun h => c398 left right h h0)
  have u6 := forceFalse (fun h => c397 left right u5 h u4)
  have u7 := forceTrue (fun h => c85 left right u0 h u6)
  have u8 := forceTrue (fun h => c75 left right u3 h u6)
  have u9 := forceFalse (fun h => c21 left right h0 h u7)
  have u10 := forceTrue (fun h => c25 left right h0 u8 h)
  have u11 := forceTrue (fun h => c90 left right u8 u5 h)
  have u12 := forceTrue (fun h => c92 left right u8 h u9)
  have u13 := forceTrue (fun h => c83 left right u0 u10 h)
  have u14 := forceTrue (fun h => c152 left right u11 h u9)
  have u15 := forceFalse (fun h => c37 left right u4 u12 h)
  have u16 := forceTrue (fun h => c306 left right h u13 u15 u14 u1)
  have u17 := forceFalse (fun h => c28 left right h0 h u15)
  have u18 := forceTrue (fun h => c269 left right u16 u2 h)
  have u19 := forceFalse (fun h => c169 left right h u17 u6)
  have u20 := forceFalse (fun h => c148 left right u11 h u17)
  have u21 := forceFalse (fun h => c99 left right h u18 u19)
  exact c42 left right u4 u20 u21

private theorem c400 : before m (5, 7) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c399 left right h)
  have u1 := forceTrue (fun h => c387 left right h)
  exact c132 left right u1 h0 u0

private theorem c401 : before m (1, 12) = true → before m (6, 12) = false → before m (8, 12) = false → before m (5, 8) = true → before m (2, 5) = false → False := by
  intro h0 h1 h2 h3 h4
  have u0 := forceFalse (fun h => c394 left right h)
  have u1 := forceTrue (fun h => c371 left right h)
  have u2 := forceFalse (fun h => c399 left right h)
  have u3 := forceTrue (fun h => c400 left right h)
  have u4 := forceTrue (fun h => c250 left right h0 u0 h)
  have u5 := forceTrue (fun h => c251 left right h0 u0 h)
  have u6 := forceFalse (fun h => c116 left right h h0 h1)
  have u7 := forceTrue (fun h => c226 left right u4 h u2)
  have u8 := forceFalse (fun h => c64 left right h u5 h2)
  have u9 := forceFalse (fun h => c44 left right u1 h u8)
  have u10 := forceFalse (fun h => c112 left right h u6 u9)
  have u11 := forceFalse (fun h => c89 left right u7 h u10)
  have u12 := forceTrue (fun h => c292 left right h u10 u2)
  exact c360 left right u12 u11 h4 h3 u3

private theorem c402 : before m (6, 10) = false → before m (7, 8) = true → before m (5, 8) = true → before m (2, 5) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceFalse (fun h => c399 left right h)
  have u1 := forceTrue (fun h => c400 left right h)
  have u2 := forceTrue (fun h => c358 left right h)
  have u3 := forceTrue (fun h => c292 left right h h0 u0)
  have u4 := forceTrue (fun h => c165 left right u1 u3 h)
  have u5 := forceTrue (fun h => c360 left right u3 h h3 h2 u1)
  have u6 := forceTrue (fun h => c239 left right u4 h3 h)
  have u7 := forceFalse (fun h => c89 left right h u5 h0)
  have u8 := forceFalse (fun h => c60 left right h h1 u6)
  exact c87 left right u2 u7 u8

private theorem c403 : before m (6, 12) = false → before m (8, 12) = false → before m (5, 8) = true → before m (2, 5) = false → False := by
  intro h0 h1 h2 h3
  have u0 := forceTrue (fun h => c358 left right h)
  have u1 := forceTrue (fun h => c387 left right h)
  have u2 := forceTrue (fun h => c85 left right u0 h h1)
  have u3 := forceTrue (fun h => c402 left right h u2 h2 h3)
  have u4 := forceFalse (fun h => c401 left right h h0 h1 h2 h3)
  have u5 := forceTrue (fun h => c110 left right u3 h h0)
  exact c127 left right u1 u5 u4

private theorem c404 : before m (4, 6) = true → before m (6, 12) = true → before m (7, 9) = true → False := by
  intro h0 h1 h2
  have u0 := forceTrue (fun h => c400 left right h)
  have u1 := forceTrue (fun h => c101 left right h1 h0 h)
  have u2 := forceTrue (fun h => c164 left right u0 h0 h)
  exact c37 left right u1 h2 u2

private theorem c405 : before m (6, 12) = true → before m (7, 9) = true → before m (2, 5) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c350 left right h)
  have u1 := forceFalse (fun h => c394 left right h)
  have u2 := forceTrue (fun h => c104 left right h0 h u0)
  have u3 := forceTrue (fun h => c103 left right h0 u2 h)
  have u4 := forceTrue (fun h => c250 left right u3 u1 h)
  have u5 := forceTrue (fun h => c251 left right u3 u1 h)
  have u6 := forceTrue (fun h => c202 left right u5 h u0)
  have u7 := forceFalse (fun h => c404 left right h h0 h1)
  have u8 := forceFalse (fun h => c241 left right h h2 u7)
  have u9 := forceTrue (fun h => c217 left right u6 h u7)
  have u10 := forceFalse (fun h => c215 left right u6 h u8)
  have u11 := forceFalse (fun h => c219 left right u9 h u1)
  have u12 := forceTrue (fun h => c222 left right u4 u10 h)
  have u13 := forceTrue (fun h => c249 left right u3 u11 h)
  exact c37 left right u13 h1 u12

private theorem c406 : before m (6, 12) = false → before m (5, 8) = true → before m (2, 5) = false → False := by
  intro h0 h1 h2
  have u0 := forceFalse (fun h => c399 left right h)
  have u1 := forceFalse (fun h => c350 left right h)
  have u2 := forceTrue (fun h => c403 left right h0 h h1 h2)
  have u3 := forceFalse (fun h => c54 left right u2 h u1)
  have u4 := forceFalse (fun h => c50 left right u2 h h0)
  have u5 := forceFalse (fun h => c159 left right h1 h u3)
  have u6 := forceTrue (fun h => c292 left right h u4 u0)
  exact c241 left right u6 h2 u5

private theorem c407 : before m (6, 12) = false → before m (2, 5) = false → False := by
  intro h0 h1
  have u0 := forceTrue (fun h => c387 left right h)
  have u1 := forceFalse (fun h => c406 left right h0 h h1)
  exact c133 left right u0 u1 h0

private theorem c408 : before m (2, 5) = false → False := by
  intro h0
  have u0 := forceFalse (fun h => c394 left right h)
  have u1 := forceTrue (fun h => c358 left right h)
  have u2 := forceFalse (fun h => c350 left right h)
  have u3 := forceTrue (fun h => c407 left right h h0)
  have u4 := forceTrue (fun h => c104 left right u3 h u2)
  have u5 := forceTrue (fun h => c103 left right u3 u4 h)
  have u6 := forceFalse (fun h => c405 left right u3 h h0)
  have u7 := forceTrue (fun h => c251 left right u5 u0 h)
  have u8 := forceTrue (fun h => c252 left right u5 u0 h)
  have u9 := forceTrue (fun h => c86 left right u1 u6 h)
  have u10 := forceTrue (fun h => c202 left right u7 h u2)
  have u11 := forceTrue (fun h => c157 left right u8 h u6)
  have u12 := forceTrue (fun h => c64 left right u9 u7 h)
  have u13 := forceFalse (fun h => c63 left right u9 u11 h)
  have u14 := forceFalse (fun h => c54 left right u12 h u2)
  have u15 := forceTrue (fun h => c217 left right u10 u13 h)
  exact c159 left right u11 u15 u14

private theorem c409 : False := by
  have u0 := forceTrue (fun h => c408 left right h)
  have u1 := forceFalse (fun h => c399 left right h)
  have u2 := forceTrue (fun h => c387 left right h)
  exact c126 left right u2 u0 u1

omit left right
theorem excluded : ¬ TwoRound (identityWord 12) target := by
  rintro ⟨middle, first, second⟩
  exact c409 first second

end LocalFlips.Certificate.Core12
