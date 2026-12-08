import OqpA49.DualCert375Psd

/-!
# OqpA49.DualCert375 — Factored Pure-`ℤ` 375-Variable Dual SDP Certificate Verifier & Soundness

Defines:
- `BlockCert375` and `BoxCert375`: compact pure-`ℤ` dual certificates using 76-bit dyadic dual
  rounding and per-block shifted `L D Lᵀ + R` decompositions (`q ≤ 32`).
- `checkBoxCert375 (bx : Box3200) (cert : BoxCert375) : Bool`: 100% pure `List ℤ` + `VecTree`
  factored 8-group stationarity & PSD verifier (ZERO `ℚ`, ZERO `Array`, ZERO floats).
- `boxCert375_sound`: master unconditional soundness theorem proving
  `checkBoxCert375 bx cert = true → ∀ P, ¬ CodeInBox bx P`.
-/

namespace OqpA49

/-! ### Part 1: Certificate Data Structures & Exact Closed-Form Integer Multipliers -/

structure BlockCert375 where
  fam : ℕ
  akId : ℕ
  sz : ℕ
  q : ℕ
  Z_lt : List ℤ
  L_lt : List ℤ
  D : List ℤ
  deriving Repr

structure BoxCert375 where
  nu0 : ℤ
  nuDir : List SpTerm
  nuEq7 : List SpTerm
  nuTrT1_2 : ℤ
  nuTrT1_3 : ℤ
  nuTrRest_2 : ℤ
  nuTrRest_3 : ℤ
  lam : List SpTerm
  blks : List BlockCert375
  deriving Repr

/-- Exact box integer parameters (`pa = 3200 + a`, `ma = 3200 - a`, `pb = 3200 + b`, `mb = 3200 - b`, `pd = 3200 + d`). -/
def paZ (bx : Box3200) : ℤ := 3200 + (bx.a : ℤ)
def maZ (bx : Box3200) : ℤ := 3200 - (bx.a : ℤ)
def pbZ (bx : Box3200) : ℤ := 3200 + (bx.b : ℤ)
def mbZ (bx : Box3200) : ℤ := 3200 - (bx.b : ℤ)
def pdZ (bx : Box3200) : ℤ := 3200 + (bx.d : ℤ)
def numTrQtZ (bx : Box3200) : ℤ :=
  64 * pbZ bx * maZ bx - 26 * paZ bx * maZ bx - 26 * mbZ bx * pbZ bx

/-- Global constant & box common denominator `S_glob bx` (clears ALL 82 equalities, 39 inequalities, and 298 PSD blocks!). -/
def D_const : ℤ := (2 ^ 28) * (3 ^ 14) * (5 ^ 6) * 7 * (13 ^ 3)
def S_glob (bx : Box3200) : ℤ :=
  D_const * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)

/-- Exact closed-form integer multipliers `M_grp = S_glob bx / D_grp` (ZERO division!). -/
def M_b7 (bx : Box3200) : ℤ := (2 ^ 19) * (5 ^ 6) * (13 ^ 3) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_eq7 (bx : Box3200) : ℤ := (2 ^ 13) * (3 ^ 14) * (5 ^ 6) * (13 ^ 3) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_brest (bx : Box3200) : ℤ := (2 ^ 12) * 3 * 7 * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_trRest (bx : Box3200) : ℤ := (2 ^ 15) * (3 ^ 13) * (5 ^ 6) * 7 * (13 ^ 3) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_base6 (bx : Box3200) : ℤ := (2 ^ 22) * (3 ^ 2) * (5 ^ 6) * 7 * (13 ^ 3) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_trT1 (bx : Box3200) : ℤ := (2 ^ 16) * (3 ^ 14) * (5 ^ 6) * 7 * (13 ^ 3) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_qt (bx : Box3200) : ℤ := (2 ^ 22) * (3 ^ 2) * (5 ^ 6) * 7 * (13 ^ 2) * (pbZ bx ^ 2) * (maZ bx ^ 2)
def M_qt3 (bx : Box3200) : ℤ := (2 ^ 22) * (3 ^ 2) * (5 ^ 6) * 7 * (13 ^ 2) * paZ bx * mbZ bx
def M_xy (bx : Box3200) : ℤ := (2 ^ 28) * (3 ^ 8) * (5 ^ 6) * 7 * (13 ^ 2) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_eqDir (bx : Box3200) : ℤ := (2 ^ 19) * (3 ^ 14) * (5 ^ 6) * 7 * (13 ^ 2) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_208 (bx : Box3200) : ℤ := (2 ^ 24) * (3 ^ 14) * (5 ^ 6) * 7 * (13 ^ 2) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_26624 (bx : Box3200) : ℤ := (2 ^ 17) * (3 ^ 14) * (5 ^ 6) * 7 * (13 ^ 2) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_unit (bx : Box3200) : ℤ := (2 ^ 22) * (3 ^ 14) * (5 ^ 6) * 7 * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_s6qt0 (bx : Box3200) : ℤ := (2 ^ 16) * (3 ^ 14) * (5 ^ 6) * 7 * paZ bx * mbZ bx * pbZ bx * maZ bx
def M_s6qtW (bx : Box3200) : ℤ := (2 ^ 28) * (3 ^ 14) * (5 ^ 6) * 7 * (13 ^ 2) * paZ bx * mbZ bx * pbZ bx * maZ bx
def M_boxA (bx : Box3200) : ℤ := (2 ^ 10) * (3 ^ 14) * (5 ^ 2) * 7 * (13 ^ 2) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_boxTr (bx : Box3200) : ℤ := (2 ^ 4) * (3 ^ 14) * 7 * (13 ^ 3) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_divPb (bx : Box3200) : ℤ := D_const * paZ bx * mbZ bx * (pbZ bx ^ 2) * (maZ bx ^ 3)
def M_divPa (bx : Box3200) : ℤ := D_const * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_divMa (bx : Box3200) : ℤ := D_const * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 2)
def M_divMb (bx : Box3200) : ℤ := D_const * paZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_trRestAI1 (bx : Box3200) : ℤ := (2 ^ 23) * (3 ^ 13) * (5 ^ 6) * 7 * (13 ^ 2) * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_trT1AZ0 (bx : Box3200) : ℤ := (2 ^ 24) * (3 ^ 14) * (5 ^ 6) * 7 * 13 * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)
def M_trRest3AI1 (bx : Box3200) : ℤ := (2 ^ 23) * (3 ^ 14) * (5 ^ 6) * 7 * 13 * paZ bx * mbZ bx * (pbZ bx ^ 3) * (maZ bx ^ 3)

/-! ### Part 2: Pure-`ℤ` Push-Forward Helpers & `checkBoxCert375` -/

/-- Exact `unit_row` numerator (`140608 * unit_row = aiTable[0] = (22, 1), (88, 3), (168, 3), (221, 1)`). -/
def addUnitScaled (scale : ℤ) (t : VecTree) : VecTree :=
  treeAddSparse 9 scale (aiTable.getD 0 []) t

/-- Expected matrix dimension for block `(fam, akId)`. -/
def expectedBlkSz (fam akId : ℕ) : ℕ :=
  if fam < 2 then
    let ak := ak7List.getD akId (0, 0)
    7 + ak.1 - 2 * ak.2 + 1
  else if (fam = 16 ∨ fam = 17) ∧ akId = 0 then 6
  else
    let ak := ak6List.getD akId (0, 0)
    6 + ak.1 - 2 * ak.2 + 1

def checkBlkValid (b : BlockCert375) : Bool :=
  decide (b.fam < 24) &&
  (if b.fam < 2 then decide (b.akId < 20) else decide (b.akId < 16)) &&
  decide (b.sz = expectedBlkSz b.fam b.akId) &&
  checkBlockPsd375 b.sz b.q b.Z_lt b.L_lt b.D

/-- Push a depth-6 `c7` tree (`56` leaves) through `x7MapTable` into depth-9 `VecTree`. -/
def pushX7Tree (u56 : VecTree) : VecTree :=
  treeFold 6 0 1 u56 (treeZero 9) fun c7 v acc =>
    treeAddSparse 9 v (x7MapTable.getD c7 []) acc

/-- Push a depth-6 `s3_6` tree (`39` leaves) through `xT1MapTable` into depth-9 `VecTree`. -/
def pushXT1Tree (u39 : VecTree) (acc0 : VecTree) : VecTree :=
  treeFold 6 0 1 u39 acc0 fun m39 v acc =>
    treeAddSparse 9 v (xT1MapTable.getD m39 []) acc

/-- Push a depth-6 `s3_6` tree (`39` leaves) through `xTrestMapTable` into depth-9 `VecTree`. -/
def pushXTrestTree (u39 : VecTree) : VecTree :=
  treeFold 6 0 1 u39 (treeZero 9) fun m39 v acc =>
    treeAddSparse 9 v (xTrestMapTable.getD m39 []) acc

/-- Exact integer `2600^3 * brestFactor` numerator! -/
def brestFactorNum (pd : ℤ) (isR isSh : Bool) (c0 c1 c2 : ℕ) : ℤ :=
  let fR (c : ℕ) : ℤ := (if c = 0 then pd else 0) - 2600
  let fRt (c : ℕ) : ℤ := (if c = 0 then pd else 0) - 2600 * (if c % 2 = 1 then -1 else 1)
  let fa : ℤ := if isR then fR c0 * fR c1 else 6760000
  let fb : ℤ := if isSh then fRt c2 else fR c2
  fa * fb

/-- Push a depth-8 `all6` `BREST` tree into depth-6 `s3_6` tree (denom `2600^3`). -/
def pushBrestAll6 (pd : ℤ) (isR isSh : Bool) (u130 : VecTree) (acc39 : VecTree) : VecTree :=
  treeFold 8 0 1 u130 acc39 fun a6 v acc =>
    match all6MetaTable[a6]? with
    | none => acc
    | some m => treeAdd 6 acc m.s3Idx (v * brestFactorNum pd isR isSh m.c0 m.c1 m.c2)

/-- Push a depth-8 `all6` `Y` tree (`bA, bB`) directly into depth-9 `VecTree`. -/
def pushYAll6 (bA bB : Bool) (u130 : VecTree) (acc9 : VecTree) : VecTree :=
  treeFold 8 0 1 u130 acc9 fun a6 v acc =>
    match all6MetaTable[a6]? with
    | none => acc
    | some m =>
        let col :=
          match bA, bB with
          | false, false => m.v000
          | false, true => m.v001
          | true, false => m.v110
          | true, true => m.v111
        treeAdd 9 acc col v

/-- Push a depth-8 `all6` `Pp` tree (`isSh`) into depth-6 `s3_6` tree. -/
def pushPpAll6 (isSh : Bool) (u130 : VecTree) (acc39 : VecTree) : VecTree :=
  treeFold 8 0 1 u130 acc39 fun a6 v acc =>
    match all6MetaTable[a6]? with
    | none => acc
    | some m =>
        let sh : ℤ := if isSh then (if m.c2 % 2 = 1 then -1 else 1) else 1
        treeAdd 6 acc m.s3Idx (v * sh)

/-- Push a depth-8 `all6` `TERW_QT` tree (`knd ∈ 0..3`) into depth-9 `VecTree` (denom `13 * pa * mb * pb * ma`). -/
def pushQtAll6 (bx : Box3200) (knd : ℕ) (u130 : VecTree) (acc9 : VecTree) : VecTree :=
  let pa := paZ bx; let ma := maZ bx; let pb := pbZ bx; let mb := mbZ bx
  treeFold 8 0 1 u130 acc9 fun a6 v acc =>
    match all6MetaTable[a6]? with
    | none => acc
    | some m =>
        let wc := m.c2
        if knd = 0 ∨ knd = 1 then
          let sh : ℤ := if knd = 1 then (if wc % 2 = 1 then -1 else 1) else 1
          let fI : ℤ := if wc = 0 then 16 * pa * mb * pb * ma else 0
          let c0n : ℤ := fI - sh * 13 * 3200 * pa * mb * ma
          let c1n : ℤ := fI - sh * 13 * 3200 * pa * mb * pb
          let t1 := treeAdd 9 acc m.v000 (v * c0n)
          let t2 := treeAdd 9 t1 m.v001 (v * c1n)
          let t3 := treeAdd 9 t2 m.v010 (v * c0n)
          let t4 := treeAdd 9 t3 m.v011 (v * c1n)
          let t5 := treeAdd 9 t4 m.v100 (v * c0n)
          let t6 := treeAdd 9 t5 m.v101 (v * c1n)
          let t7 := treeAdd 9 t6 m.v110 (v * c0n)
          treeAdd 9 t7 m.v111 (v * c1n)
        else if knd = 2 then
          let fI : ℤ := if wc = 0 then 32 * 3200 * mb * pb * ma else 0
          let t1 := treeAdd 9 acc m.v000 (v * (fI - 13 * 3200 * pa * mb * ma))
          treeAdd 9 t1 m.v001 (v * (-13 * 3200 * pa * mb * pb))
        else
          let fI : ℤ := if wc = 0 then 32 * 3200 * pa * pb * ma else 0
          let t1 := treeAdd 9 acc m.v110 (v * (-13 * 3200 * pa * mb * ma))
          treeAdd 9 t1 m.v111 (v * (fI - 13 * 3200 * pa * mb * pb))

/-- Push a depth-8 `all6` `TERW_QtQtQt` tree (`isSh`) into depth-9 `VecTree` (denom `13 * pb^3 * ma^3`). -/
def pushQt3All6 (bx : Box3200) (isSh : Bool) (u130 : VecTree) (acc9 : VecTree) : VecTree :=
  let pb := pbZ bx; let ma := maZ bx; let numQ := numTrQtZ bx
  treeFold 8 0 1 u130 acc9 fun a6 v acc =>
    match all6MetaTable[a6]? with
    | none => acc
    | some m =>
        if m.c0 = 0 ∨ m.c1 = 0 then acc
        else if m.c2 = 0 then
          let base := v * numQ * 2560000
          let t1 := treeAdd 9 acc m.v000 (base * ma * ma)
          let t2 := treeAdd 9 t1 m.v001 (base * ma * ma)
          let t3 := treeAdd 9 t2 m.v010 (base * ma * pb)
          let t4 := treeAdd 9 t3 m.v011 (base * ma * pb)
          let t5 := treeAdd 9 t4 m.v100 (base * pb * ma)
          let t6 := treeAdd 9 t5 m.v101 (base * pb * ma)
          let t7 := treeAdd 9 t6 m.v110 (base * pb * pb)
          treeAdd 9 t7 m.v111 (base * pb * pb)
        else
          let sh : ℤ := if isSh then (if m.c2 % 2 = 1 then -1 else 1) else 1
          let base := -v * sh * 13 * (3200 ^ 3)
          let t1 := treeAdd 9 acc m.v000 (base * ma * ma * ma)
          let t2 := treeAdd 9 t1 m.v001 (base * ma * ma * pb)
          let t3 := treeAdd 9 t2 m.v010 (base * ma * pb * ma)
          let t4 := treeAdd 9 t3 m.v011 (base * ma * pb * pb)
          let t5 := treeAdd 9 t4 m.v100 (base * pb * ma * ma)
          let t6 := treeAdd 9 t5 m.v101 (base * pb * ma * pb)
          let t7 := treeAdd 9 t6 m.v110 (base * pb * pb * ma)
          treeAdd 9 t7 m.v111 (base * pb * pb * pb)

/-- One weight step (`w = w0 + 1 ∈ 1..6`) of the `S6Qt_1` inequality. -/
def addS6QtStep (bx : Box3200) (lv : ℤ) (acc : VecTree) (w0 : ℕ) : VecTree :=
  let w := w0 + 1
  match diagTriplesTable[w]? with
  | none => acc
  | some dt =>
      let pb := pbZ bx; let ma := maZ bx
      let sg : ℤ := if w % 2 = 1 then -1 else 1
      let kw : ℤ := krawtchouk 1 w 6
      let cw : ℤ := (Nat.choose 6 w : ℤ)
      let base := lv * sg * kw * cw * 40000 * M_s6qtW bx
      let a1 := treeAdd 9 acc dt.v000 (base * ma * ma)
      let a2 := treeAdd 9 a1 dt.v001 (base * ma * ma)
      let a3 := treeAdd 9 a2 dt.v010 (base * 2 * pb * ma)
      let a4 := treeAdd 9 a3 dt.v011 (base * 2 * pb * ma)
      let a5 := treeAdd 9 a4 dt.v110 (base * pb * pb)
      treeAdd 9 a5 dt.v111 (base * pb * pb)

/-- Add one nonnegative inequality term `(ineqId ∈ 0..53, lv ≥ 0)` scaled to `S_glob bx`! -/
def addIneqTerm (bx : Box3200) (ineqId : ℕ) (lv : ℤ) (t : VecTree) : VecTree :=
  if lv == 0 then t
  else if ineqId < 7 then
    treeAddSparse 9 (lv * M_208 bx) (aiTable.getD ineqId []) t
  else if ineqId < 14 then
    treeAddSparse 9 (lv * M_208 bx) (azTable.getD (ineqId - 7) []) t
  else if ineqId < 21 then
    treeAdd 9 t (238 + (ineqId - 14)) (lv * S_glob bx)
  else if ineqId = 21 then
    treeAddSparse 9 (lv * M_26624 bx) s0_0Table t
  else if ineqId = 22 then
    let numQ := numTrQtZ bx
    let t0 := addUnitScaled (lv * 18 * numQ * numQ * M_s6qt0 bx) t
    (List.range 6).foldl (addS6QtStep bx lv) t0
  else if ineqId = 23 then
    let t1 := treeAddSparse 9 (lv * M_208 bx) (azTable.getD 0 []) t
    addUnitScaled (-lv * (bx.a : ℤ) * (bx.a : ℤ) * M_boxA bx) t1
  else if ineqId = 24 then
    let t1 := treeAddSparse 9 (lv * M_208 bx) (aiTable.getD 1 []) t
    addUnitScaled (-lv * (bx.c : ℤ) * (bx.c : ℤ) * M_boxA bx) t1
  else if ineqId = 25 then
    let t1 := treeAdd 9 t 22 (lv * S_glob bx)
    addUnitScaled (-lv * (paZ bx ^ 3) * M_boxTr bx) t1
  else if ineqId = 26 then
    let t1 := treeAdd 9 t 88 (lv * S_glob bx)
    addUnitScaled (-lv * (paZ bx ^ 2) * maZ bx * M_boxTr bx) t1
  else if ineqId = 27 then
    let t1 := treeAdd 9 t 168 (-lv * S_glob bx)
    addUnitScaled (lv * paZ bx * (maZ bx ^ 2) * M_boxTr bx) t1
  else if ineqId = 28 then
    let t1 := treeAdd 9 t 221 (lv * S_glob bx)
    addUnitScaled (-lv * (mbZ bx ^ 3) * M_boxTr bx) t1
  else if ineqId = 29 then
    let t1 := treeAdd 9 t 221 (-lv * S_glob bx)
    addUnitScaled (lv * (maZ bx ^ 3) * M_boxTr bx) t1
  else if ineqId < 36 then
    let w := ineqId - 29
    match diagTriplesTable[w]? with
    | none => t
    | some dt =>
        let t1 := treeAdd 9 t dt.v001 (lv * S_glob bx)
        treeAdd 9 t1 dt.v000 (-lv * mbZ bx * M_divPb bx)
  else if ineqId < 42 then
    let w := ineqId - 35
    match diagTriplesTable[w]? with
    | none => t
    | some dt =>
        let t1 := treeAdd 9 t dt.v000 (lv * maZ bx * M_divPa bx)
        treeAdd 9 t1 dt.v001 (-lv * S_glob bx)
  else if ineqId < 48 then
    let w := ineqId - 41
    match diagTriplesTable[w]? with
    | none => t
    | some dt =>
        let t1 := treeAdd 9 t dt.v110 (lv * S_glob bx)
        treeAdd 9 t1 dt.v111 (-lv * paZ bx * M_divMa bx)
  else if ineqId < 54 then
    let w := ineqId - 47
    match diagTriplesTable[w]? with
    | none => t
    | some dt =>
        let t1 := treeAdd 9 t dt.v111 (lv * pbZ bx * M_divMb bx)
        treeAdd 9 t1 dt.v110 (-lv * S_glob bx)
  else t

/-- Intermediate block accumulators across all 24 families! -/
structure BlkAcc375 where
  u56 : VecTree      -- fam 0, 1 (depth 6)
  uBrest0 : VecTree  -- fam 2: T_T_R (depth 8)
  uBrest1 : VecTree  -- fam 3: T_T_Rtilde (depth 8)
  uBrest2 : VecTree  -- fam 4: R_R_R (depth 8)
  uBrest3 : VecTree  -- fam 5: R_R_Rtilde (depth 8)
  uY0 : VecTree      -- fam 6: P0_P0_P0 (depth 8)
  uY1 : VecTree      -- fam 7: P0_P0_P1 (depth 8)
  uY2 : VecTree      -- fam 8: P1_P1_P0 (depth 8)
  uY3 : VecTree      -- fam 9: P1_P1_P1 (depth 8)
  uPp0 : VecTree     -- fam 10: Pp_Pp_Pp (depth 8)
  uPp1 : VecTree     -- fam 11: Pp_Pp_Ppt (depth 8)
  uQt0 : VecTree     -- fam 12: T1_T1_Qt (depth 8)
  uQt1 : VecTree     -- fam 13: T1_T1_Qt_shad (depth 8)
  uQt2 : VecTree     -- fam 14: Y0_Y0_Qt (depth 8)
  uQt3 : VecTree     -- fam 15: Y1_Y1_Qt (depth 8)
  uQt3_0 : VecTree   -- fam 16: QtQtQt (depth 8)
  uQt3_1 : VecTree   -- fam 17: QtQtQt_shad (depth 8)
  tXY : VecTree      -- fam 18..23: TERW_XY_* (depth 9)

def emptyBlkAcc : BlkAcc375 :=
  let z8 := treeZero 8
  ⟨treeZero 6, z8, z8, z8, z8, z8, z8, z8, z8, z8, z8, z8, z8, z8, z8, z8, z8, treeZero 9⟩

def stepBlkAcc (a : BlkAcc375) (b : BlockCert375) : BlkAcc375 :=
  match b.fam with
  | 0 => { a with u56 := contractTerw7Blk b.akId false b.Z_lt a.u56 }
  | 1 => { a with u56 := contractTerw7Blk b.akId true b.Z_lt a.u56 }
  | 2 => { a with uBrest0 := contractTerw6Blk b.akId b.Z_lt a.uBrest0 }
  | 3 => { a with uBrest1 := contractTerw6Blk b.akId b.Z_lt a.uBrest1 }
  | 4 => { a with uBrest2 := contractTerw6Blk b.akId b.Z_lt a.uBrest2 }
  | 5 => { a with uBrest3 := contractTerw6Blk b.akId b.Z_lt a.uBrest3 }
  | 6 => { a with uY0 := contractTerw6Blk b.akId b.Z_lt a.uY0 }
  | 7 => { a with uY1 := contractTerw6Blk b.akId b.Z_lt a.uY1 }
  | 8 => { a with uY2 := contractTerw6Blk b.akId b.Z_lt a.uY2 }
  | 9 => { a with uY3 := contractTerw6Blk b.akId b.Z_lt a.uY3 }
  | 10 => { a with uPp0 := contractTerw6Blk b.akId b.Z_lt a.uPp0 }
  | 11 => { a with uPp1 := contractTerw6Blk b.akId b.Z_lt a.uPp1 }
  | 12 => { a with uQt0 := contractTerw6Blk b.akId b.Z_lt a.uQt0 }
  | 13 => { a with uQt1 := contractTerw6Blk b.akId b.Z_lt a.uQt1 }
  | 14 => { a with uQt2 := contractTerw6Blk b.akId b.Z_lt a.uQt2 }
  | 15 => { a with uQt3 := contractTerw6Blk b.akId b.Z_lt a.uQt3 }
  | 16 => { a with uQt3_0 := if b.akId == 0 then contractTerw6Drop0Blk b.akId b.Z_lt a.uQt3_0 else contractTerw6Blk b.akId b.Z_lt a.uQt3_0 }
  | 17 => { a with uQt3_1 := if b.akId == 0 then contractTerw6Drop0Blk b.akId b.Z_lt a.uQt3_1 else contractTerw6Blk b.akId b.Z_lt a.uQt3_1 }
  | 18 => { a with tXY := contractTerw6XYBlk b.akId 0 1 b.Z_lt a.tXY }
  | 19 => { a with tXY := contractTerw6XYBlk b.akId 0 (-1) b.Z_lt a.tXY }
  | 20 => { a with tXY := contractTerw6XYBlk b.akId 1 1 b.Z_lt a.tXY }
  | 21 => { a with tXY := contractTerw6XYBlk b.akId 1 (-1) b.Z_lt a.tXY }
  | 22 => { a with tXY := contractTerw6XYBlk b.akId 2 1 b.Z_lt a.tXY }
  | 23 => { a with tXY := contractTerw6XYBlk b.akId 2 (-1) b.Z_lt a.tXY }
  | _ => a

/-- Full factored 8-group stationarity residual `VecTree` (depth 9, scaled by `S_glob bx`)! -/
def evalCertTree (bx : Box3200) (cert : BoxCert375) : VecTree :=
  let ba := cert.blks.foldl stepBlkAcc emptyBlkAcc
  -- Group 1a: B7_TERW
  let t1a := treeScale (M_b7 bx) (pushX7Tree ba.u56)
  -- Group 1b: eq7 (23 rows)
  let u56_eq := cert.nuEq7.foldl (fun t p => treeAddSparse 6 p.val (eq7Table56.getD p.col []) t) (treeZero 6)
  let t1b := treeScale (M_eq7 bx) (pushX7Tree u56_eq)
  -- Group 2a: BREST_TERW6
  let pd := pdZ bx
  let u39_br := pushBrestAll6 pd true true ba.uBrest3
    (pushBrestAll6 pd true false ba.uBrest2
      (pushBrestAll6 pd false true ba.uBrest1
        (pushBrestAll6 pd false false ba.uBrest0 (treeZero 6))))
  let t2a := treeScale (M_brest bx) (pushXTrestTree u39_br)
  -- Group 2b: exact_TrTrest_{2,3}
  let u39_trR := treeAddSparse 6 cert.nuTrRest_3 (rt6Table39.getD 1 [])
    (treeAddSparse 6 cert.nuTrRest_2 (rt6Table39.getD 0 []) (treeZero 6))
  let t2b := treeScale (M_trRest bx) (pushXTrestTree u39_trR)
  -- Group 3a: TERW_P0/P1/Pp
  let u39_pp := pushPpAll6 true ba.uPp1 (pushPpAll6 false ba.uPp0 (treeZero 6))
  let tBase_raw := pushXT1Tree u39_pp
    (pushYAll6 true true ba.uY3 (pushYAll6 true false ba.uY2
      (pushYAll6 false true ba.uY1 (pushYAll6 false false ba.uY0 (treeZero 9)))))
  let t3a := treeScale (M_base6 bx) tBase_raw
  -- Group 3b: exact_TrT1_{2,3}
  let u39_tr1 := treeAddSparse 6 cert.nuTrT1_3 (rt6Table39.getD 1 [])
    (treeAddSparse 6 cert.nuTrT1_2 (rt6Table39.getD 0 []) (treeZero 6))
  let t3b := treeScale (M_trT1 bx) (pushXT1Tree u39_tr1 (treeZero 9))
  -- Group 4: TERW_QT
  let tQt_raw := pushQtAll6 bx 3 ba.uQt3 (pushQtAll6 bx 2 ba.uQt2
    (pushQtAll6 bx 1 ba.uQt1 (pushQtAll6 bx 0 ba.uQt0 (treeZero 9))))
  let t4 := treeScale (M_qt bx) tQt_raw
  -- Group 5: TERW_QtQtQt
  let tQt3_raw := pushQt3All6 bx true ba.uQt3_1 (pushQt3All6 bx false ba.uQt3_0 (treeZero 9))
  let t5 := treeScale (M_qt3 bx) tQt3_raw
  -- Group 6: TERW_XY
  let t6 := treeScale (M_xy bx) ba.tXY
  -- Group 7: Direct equalities (nu0 on eqDir[0] + nuDir on eqDir[1..54])
  let tDir_raw := cert.nuDir.foldl (fun t p => treeAddSparse 9 p.val (eqDirTable.getD p.col []) t)
    (treeAddSparse 9 cert.nu0 (eqDirTable.getD 0 []) (treeZero 9))
  let t7 := treeScale (M_eqDir bx) tDir_raw
  -- Group 8: Inequalities + Trace-Eq AI/AZ/unit subtractions
  let t8_0 := cert.lam.foldl (fun t p => addIneqTerm bx p.col p.val t) (treeZero 9)
  let t8_1 := treeAddSparse 9 (-4 * cert.nuTrT1_2 * M_208 bx) (azTable.getD 0 []) t8_0
  let t8_2 := addUnitScaled (-4 * 676 * cert.nuTrT1_2 * M_unit bx) t8_1
  let t8_3 := treeAddSparse 9 (-3 * cert.nuTrT1_3 * M_trT1AZ0 bx) (azTable.getD 0 []) t8_2
  let t8_4 := addUnitScaled (-52 * cert.nuTrT1_3 * M_unit bx) t8_3
  let t8_5 := treeAddSparse 9 (-4 * cert.nuTrRest_2 * M_trRestAI1 bx) (aiTable.getD 1 []) t8_4
  let t8_6 := addUnitScaled (-4 * 676 * cert.nuTrRest_2 * M_unit bx) t8_5
  let t8_7 := treeAddSparse 9 (-cert.nuTrRest_3 * M_trRest3AI1 bx) (aiTable.getD 1 []) t8_6
  let t8 := addUnitScaled (-52 * cert.nuTrRest_3 * M_unit bx) t8_7
  -- Sum all 10 depth-9 trees!
  treeZipAdd t1a (treeZipAdd t1b (treeZipAdd t2a (treeZipAdd t2b
    (treeZipAdd t3a (treeZipAdd t3b (treeZipAdd t4 (treeZipAdd t5
      (treeZipAdd t6 (treeZipAdd t7 t8)))))))))

/-- Complete pure-`ℤ` checker for a 375-variable Phase-2 box certificate! -/
def checkBoxCert375 (bx : Box3200) (cert : BoxCert375) : Bool :=
  decide (0 < cert.nu0) &&
  cert.nuDir.all (fun p => decide (0 < p.col ∧ p.col < 55)) &&
  cert.nuEq7.all (fun p => decide (p.col < 23)) &&
  cert.lam.all (fun p => decide (p.col < 54 ∧ 0 ≤ p.val)) &&
  cert.blks.all checkBlkValid &&
  decide (12000000 * treeL1 (evalCertTree bx cert) < 676 * cert.nu0 * S_glob bx)

/-! ### Part 3: Helper Bounds & Push-Forward Soundness Lemmas -/

private lemma x7MapTable_bounds :
    x7MapTable.all (fun r => r.all fun p => decide (p.col < 512)) = true := by decide
private lemma xT1MapTable_bounds :
    xT1MapTable.all (fun r => r.all fun p => decide (p.col < 512)) = true := by decide
private lemma xTrestMapTable_bounds :
    xTrestMapTable.all (fun r => r.all fun p => decide (p.col < 512)) = true := by decide
private lemma eq7Table56_bounds :
    eq7Table56.all (fun r => r.all fun p => decide (p.col < 64)) = true := by decide
private lemma rt6Table39_bounds :
    rt6Table39.all (fun r => r.all fun p => decide (p.col < 64)) = true := by decide
private lemma eqDirTable_bounds :
    eqDirTable.all (fun r => r.all fun p => decide (p.col < 512)) = true := by decide
private lemma aiTable_bounds :
    aiTable.all (fun r => r.all fun p => decide (p.col < 512)) = true := by decide
private lemma azTable_bounds :
    azTable.all (fun r => r.all fun p => decide (p.col < 512)) = true := by decide
private lemma s0_0Table_bounds :
    s0_0Table.all (fun p => decide (p.col < 512)) = true := by decide
private lemma all6MetaTable_bounds :
    all6MetaTable.all (fun m => decide (m.s3Idx < 64 ∧ m.v000 < 512 ∧ m.v001 < 512 ∧
      m.v010 < 512 ∧ m.v100 < 512 ∧ m.v011 < 512 ∧ m.v101 < 512 ∧ m.v110 < 512 ∧ m.v111 < 512)) = true := by decide
private lemma diagTriplesTable_bounds :
    diagTriplesTable.all (fun dt => decide (dt.v000 < 512 ∧ dt.v001 < 512 ∧
      dt.v010 < 512 ∧ dt.v011 < 512 ∧ dt.v110 < 512 ∧ dt.v111 < 512)) = true := by decide

private lemma table_getD_bounds {T : List (List SpTerm)} {B : ℕ}
    (hT : T.all (fun r => r.all fun p => decide (p.col < B)) = true) (i : ℕ) :
    ∀ p ∈ T.getD i [], p.col < B := by
  intro p hp
  by_cases hi : i < T.length
  · rw [List.getD, List.getElem?_eq_getElem hi] at hp
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hT T[i] (List.getElem_mem _)) p hp)
  · rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at hp; cases hp

private lemma x7MapTable_len : x7MapTable.length = 56 := by decide
private lemma xT1MapTable_len : xT1MapTable.length = 39 := by decide
private lemma xTrestMapTable_len : xTrestMapTable.length = 39 := by decide

private lemma pushX7Tree_sound (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) {u56 : VecTree} (hu : u56.IsDepth 6) :
    (pushX7Tree u56).IsDepth 9 ∧
    treeEval 9 (pushX7Tree u56) (xFullNat P) = 56 * treeEval 6 u56 (canonMoment7Nat P) := by
  have h := treeFold_sound hu (treeZero 9) (fun c7 v acc => treeAddSparse 9 v (x7MapTable.getD c7 []) acc)
    (fun t => t.IsDepth 9) (fun t => treeEval 9 t (xFullNat P))
    (fun c7 => 56 * canonMoment7Nat P c7) (treeZero_isDepth 9) (fun k v a ha => by
      refine ⟨treeAddSparse_isDepth v _ ha, ?_⟩
      rw [treeEval_treeAddSparse v _ ha (table_getD_bounds x7MapTable_bounds k)]
      congr 1; congr 1
      by_cases hk : k < 56
      · have h1 := evalSparse_x7MapTable P ⟨k, hk⟩
        simpa [canonMoment7Nat, hk] using h1
      · have hempty : x7MapTable[k]?.getD [] = [] := by
          rw [List.getElem?_eq_none (by rw [x7MapTable_len]; omega)]; rfl
        simp [hempty, evalSparse, canonMoment7Nat, hk, mul_zero])
  unfold pushX7Tree
  refine ⟨h.1, ?_⟩
  rw [h.2, treeEval_treeZero, zero_add]
  have hsc : ∀ {d : ℕ} {t : VecTree} (ht : t.IsDepth d) (c : ℝ) (y : ℕ → ℝ),
      treeEval d t (fun k => c * y k) = c * treeEval d t y := by
    intro d; induction d with
    | zero => intro t ht c y; cases t with | leaf v => simp [treeEval]; ring | node _ _ => exact ht.elim
    | succ d ih => intro t ht c y; cases t with | leaf _ => exact ht.elim | node l r => simp [treeEval, ih ht.1, ih ht.2]; ring
  exact hsc hu 56 _

private lemma treeEval_mul_const {d : ℕ} {t : VecTree} (ht : t.IsDepth d) (c : ℝ) (y : ℕ → ℝ) :
    treeEval d t (fun k => c * y k) = c * treeEval d t y := by
  induction d generalizing t y with
  | zero => cases t with | leaf v => simp [treeEval]; ring | node _ _ => exact ht.elim
  | succ d ih => cases t with | leaf _ => exact ht.elim | node l r => simp [treeEval, ih ht.1, ih ht.2]; ring

private lemma pushXT1Tree_sound (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) {u39 acc0 : VecTree}
    (hu : u39.IsDepth 6) (hacc : acc0.IsDepth 9) :
    (pushXT1Tree u39 acc0).IsDepth 9 ∧
    treeEval 9 (pushXT1Tree u39 acc0) (xFullNat P) =
      treeEval 9 acc0 (xFullNat P) + treeEval 6 u39 (y39Nat (fun m => normMoment (T1 P) (s3Tuple6 m))) := by
  unfold pushXT1Tree
  exact treeFold_sound hu acc0 (fun m39 v acc => treeAddSparse 9 v (xT1MapTable.getD m39 []) acc)
    (fun t => t.IsDepth 9) (fun t => treeEval 9 t (xFullNat P))
    (y39Nat (fun m => normMoment (T1 P) (s3Tuple6 m))) hacc (fun k v a ha => by
      refine ⟨treeAddSparse_isDepth v _ ha, ?_⟩
      rw [treeEval_treeAddSparse v _ ha (table_getD_bounds xT1MapTable_bounds k)]
      congr 1; congr 1
      by_cases hk : k < 39
      · have h1 := evalSparse_xT1MapTable P ⟨k, hk⟩
        simpa [y39Nat, hk] using h1
      · have hempty : xT1MapTable[k]?.getD [] = [] := by
          rw [List.getElem?_eq_none (by rw [xT1MapTable_len]; omega)]; rfl
        simp [hempty, evalSparse, y39Nat, hk, mul_zero])

private lemma pushXTrestTree_sound (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) {u39 : VecTree}
    (hu : u39.IsDepth 6) :
    (pushXTrestTree u39).IsDepth 9 ∧
    treeEval 9 (pushXTrestTree u39) (xFullNat P) =
      6 * treeEval 6 u39 (y39Nat (fun m => (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m))) := by
  have h := treeFold_sound hu (treeZero 9) (fun m39 v acc => treeAddSparse 9 v (xTrestMapTable.getD m39 []) acc)
    (fun t => t.IsDepth 9) (fun t => treeEval 9 t (xFullNat P))
    (fun k => 6 * y39Nat (fun m => (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) k)
    (treeZero_isDepth 9) (fun k v a ha => by
      refine ⟨treeAddSparse_isDepth v _ ha, ?_⟩
      rw [treeEval_treeAddSparse v _ ha (table_getD_bounds xTrestMapTable_bounds k)]
      congr 1; congr 1
      by_cases hk : k < 39
      · have h1 := evalSparse_xTrestMapTable P ⟨k, hk⟩
        simpa [y39Nat, hk] using h1
      · have hempty : xTrestMapTable[k]?.getD [] = [] := by
          rw [List.getElem?_eq_none (by rw [xTrestMapTable_len]; omega)]; rfl
        simp [hempty, evalSparse, y39Nat, hk, mul_zero])
  unfold pushXTrestTree
  refine ⟨h.1, ?_⟩
  rw [h.2, treeEval_treeZero, zero_add, treeEval_mul_const hu]

private lemma all6MetaTable_getElem? (a6 : ℕ) :
    all6MetaTable[a6]? = if h : a6 < 130 then some (computeAll6Meta (allEven6List.getD a6 (0, 0, 0, 0, 0))) else none := by
  rw [all6MetaTable_eq]
  by_cases h : a6 < 130
  · rw [dif_pos h, List.getElem?_map, List.getElem?_eq_getElem (by rw [allEven6List_len]; exact h)]
    simp [List.getD, List.getElem?_eq_getElem (by rw [allEven6List_len]; exact h)]
  · rw [dif_neg h, List.getElem?_map, List.getElem?_eq_none (by rw [allEven6List_len]; omega)]; rfl

private lemma all6_out_of_range {a6 : ℕ} (h : ¬ a6 < 130) :
    allEven6List.getD a6 (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) := by
  rw [List.getD, List.getElem?_eq_none (by rw [allEven6List_len]; omega)]; rfl

private lemma pushBrestAll6_sound (bx : Box3200) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    (isR isSh : Bool) {u130 acc39 : VecTree} (hu : u130.IsDepth 8) (hacc : acc39.IsDepth 6) :
    (pushBrestAll6 (pdZ bx) isR isSh u130 acc39).IsDepth 6 ∧
    treeEval 6 (pushBrestAll6 (pdZ bx) isR isSh u130 acc39)
      (y39Nat (fun m => (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m))) =
    treeEval 6 acc39 (y39Nat (fun m => (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m))) +
      (2600 : ℝ) ^ 3 * treeEval 8 u130 (fun a6 =>
        if a6 < 130 then
          let t := allEven6List.getD a6 (0, 0, 0, 0, 0)
          brestFactor (1 + (bx.d : ℝ) / 3200) isR isSh
            (t.2.1 + t.2.2.1 + t.2.2.2.2) (t.2.1 + t.2.2.2.1 + t.2.2.2.2) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) *
          ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 (toS3Idx6 t)))
        else 0) := by
  let yR := y39Nat (fun m => (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m))
  have h := treeFold_sound hu acc39
    (fun a6 v acc => match all6MetaTable[a6]? with | none => acc | some m => treeAdd 6 acc m.s3Idx (v * brestFactorNum (pdZ bx) isR isSh m.c0 m.c1 m.c2))
    (fun t => t.IsDepth 6) (fun t => treeEval 6 t yR)
    (fun a6 => (2600 : ℝ) ^ 3 * if a6 < 130 then
      let t := allEven6List.getD a6 (0, 0, 0, 0, 0)
      brestFactor (1 + (bx.d : ℝ) / 3200) isR isSh
        (t.2.1 + t.2.2.1 + t.2.2.2.2) (t.2.1 + t.2.2.2.1 + t.2.2.2.2) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) *
      ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 (toS3Idx6 t))) else 0)
    hacc (fun k v a ha => by
      rw [all6MetaTable_getElem?]
      by_cases hk : k < 130
      · rw [dif_pos hk, if_pos hk]
        refine ⟨treeAdd_isDepth ha _ _, ?_⟩
        set t := allEven6List.getD k (0, 0, 0, 0, 0)
        have hs3_lt : (toS3Idx6 t).1 < 64 := Nat.lt_trans (toS3Idx6 t).2 (by decide)
        dsimp only [computeAll6Meta, yR]
        rw [treeEval_treeAdd ha hs3_lt, y39Nat_fin]
        have hbf : (brestFactorNum (pdZ bx) isR isSh (t.2.1 + t.2.2.1 + t.2.2.2.2)
            (t.2.1 + t.2.2.2.1 + t.2.2.2.2) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) : ℝ) =
            (2600 : ℝ) ^ 3 * brestFactor (1 + (bx.d : ℝ) / 3200) isR isSh
              (t.2.1 + t.2.2.1 + t.2.2.2.2) (t.2.1 + t.2.2.2.1 + t.2.2.2.2) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) := by
          have hfR : ∀ c : ℕ, (((if c = 0 then pdZ bx else 0) - 2600 : ℤ) : ℝ) =
              2600 * ((if c = 0 then (1 + (bx.d : ℝ) / 3200) * (64 / 52 : ℝ) else 0) - 1) := fun c => by
            by_cases hc : c = 0
            · rw [if_pos hc, if_pos hc]; unfold pdZ; push_cast; ring
            · rw [if_neg hc, if_neg hc]; push_cast; ring
          have hfRt : ∀ c : ℕ, (((if c = 0 then pdZ bx else 0) - 2600 * (if c % 2 = 1 then -1 else 1) : ℤ) : ℝ) =
              2600 * ((if c = 0 then (1 + (bx.d : ℝ) / 3200) * (64 / 52 : ℝ) else 0) - (-1 : ℝ) ^ c) := fun c => by
            have hsign : ((if c % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) = (-1 : ℝ) ^ c := by
              rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
              · rw [if_neg (by omega), hm, show m + m = 2 * m by omega, pow_mul]; norm_num
              · rw [if_pos (by omega), hm, pow_succ, pow_mul]; norm_num
            by_cases hc : c = 0
            · rw [if_pos hc, if_pos hc]; unfold pdZ; simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hsign]; push_cast; ring
            · rw [if_neg hc, if_neg hc]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, hsign]; ring
          unfold brestFactorNum brestFactor
          cases isR <;> cases isSh <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, hfR, hfRt] <;> ring
        rw [Int.cast_mul, hbf]; ring
      · rw [dif_neg hk, if_neg hk]; exact ⟨ha, by ring⟩)
  unfold pushBrestAll6
  refine ⟨h.1, ?_⟩
  rw [h.2, treeEval_mul_const hu]

/-- Helper: `treeEval 8` of a tree built solely from `contractTerw6Blk` / `contractTerw6Drop0Blk`
agrees when the evaluation function is zeroed outside `< 130`! -/
private def all6Mask (f : ℕ → ℝ) (a6 : ℕ) : ℝ := if a6 < 130 then f a6 else 0

private lemma terw6Table_lt130 :
    terw6Table.all (fun blk => blk.all fun e => decide (e.a6 < 130)) = true := by decide

private lemma treeEval_eq_of_support {d : ℕ} {t : VecTree} (ht : t.IsDepth d)
    (S : ℕ → Prop) (f g : ℕ → ℝ) (hfg : ∀ k, S k → f k = g k) :
    (∀ k < 2 ^ d, ¬ S k → treeEval d t (fun j => if j = k then 1 else 0) = 0) →
    treeEval d t f = treeEval d t g := by
  induction d generalizing t S f g with
  | zero =>
      cases t with
      | leaf v =>
          intro hzero; simp only [treeEval]
          by_cases h0 : S 0
          · rw [hfg 0 h0]
          · have hz := hzero 0 (by norm_num) h0
            simp only [treeEval, ↓reduceIte, mul_one] at hz
            rw [hz, zero_mul, zero_mul]
      | node _ _ => exact ht.elim
  | succ d ih =>
      cases t with
      | leaf _ => exact ht.elim
      | node l r =>
          intro hzero; simp only [treeEval]
          have hL : treeEval d l (fun k => f (2 * k)) = treeEval d l (fun k => g (2 * k)) :=
            ih ht.1 (fun k => S (2 * k)) _ _ (fun k hk => hfg (2 * k) hk) (fun k hk hns => by
              have hz := hzero (2 * k) (by omega) hns
              simp only [treeEval] at hz
              have hr0 : treeEval d r (fun j => if 2 * j + 1 = 2 * k then (1 : ℝ) else 0) = 0 := by
                have heq : (fun j => if 2 * j + 1 = 2 * k then (1 : ℝ) else 0) = fun _ => 0 :=
                  funext fun j => if_neg (by omega)
                rw [heq]; have := treeEval_mul_const ht.2 0 (fun _ => 1); simpa using this
              have hl_eq : (fun j => if 2 * j = 2 * k then (1 : ℝ) else 0) = fun j => if j = k then 1 else 0 :=
                funext fun j => by by_cases h : j = k <;> simp [h]
              rw [hr0, add_zero, hl_eq] at hz; exact hz)
          have hR : treeEval d r (fun k => f (2 * k + 1)) = treeEval d r (fun k => g (2 * k + 1)) :=
            ih ht.2 (fun k => S (2 * k + 1)) _ _ (fun k hk => hfg (2 * k + 1) hk) (fun k hk hns => by
              have hz := hzero (2 * k + 1) (by omega) hns
              simp only [treeEval] at hz
              have hl0 : treeEval d l (fun j => if 2 * j = 2 * k + 1 then (1 : ℝ) else 0) = 0 := by
                have heq : (fun j => if 2 * j = 2 * k + 1 then (1 : ℝ) else 0) = fun _ => 0 :=
                  funext fun j => if_neg (by omega)
                rw [heq]; have := treeEval_mul_const ht.1 0 (fun _ => 1); simpa using this
              have hr_eq : (fun j => if 2 * j + 1 = 2 * k + 1 then (1 : ℝ) else 0) = fun j => if j = k then 1 else 0 :=
                funext fun j => by by_cases h : j = k <;> simp [h]
              rw [hl0, zero_add, hr_eq] at hz; exact hz)
          rw [hL, hR]

/-! ### Part 4: Master Soundness Theorem `boxCert375_sound`! -/

/-- Exact invariant tracked across `cert.blks.foldl stepBlkAcc emptyBlkAcc`:
every intermediate tree has valid depth AND nonnegative evaluation (with masked `< 130` for depth-8 trees)! -/
private def BlkAccValid (bx : Box3200) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (a : BlkAcc375) : Prop :=
  let α2 : ℝ := 1 + (bx.d : ℝ) / 3200
  let evalAll6 := fun (t : VecTree) (f : Tuple5 → ℝ) =>
    treeEval 8 t (fun a6 => if a6 < 130 then f (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0)
  let brestF := fun (isR isSh : Bool) (t : Tuple5) =>
    brestFactor α2 isR isSh (t.2.1 + t.2.2.1 + t.2.2.2.2) (t.2.1 + t.2.2.2.1 + t.2.2.2.2) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) *
      ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 (toS3Idx6 t)))
  a.u56.IsDepth 6 ∧ 0 ≤ treeEval 6 a.u56 (canonMoment7Nat P) ∧
  a.uBrest0.IsDepth 8 ∧ 0 ≤ evalAll6 a.uBrest0 (brestF false false) ∧
  a.uBrest1.IsDepth 8 ∧ 0 ≤ evalAll6 a.uBrest1 (brestF false true) ∧
  a.uBrest2.IsDepth 8 ∧ 0 ≤ evalAll6 a.uBrest2 (brestF true false) ∧
  a.uBrest3.IsDepth 8 ∧ 0 ≤ evalAll6 a.uBrest3 (brestF true true) ∧
  a.uY0.IsDepth 8 ∧ 0 ≤ evalAll6 a.uY0 (fun t => xFull P (vTriple false false false t)) ∧
  a.uY1.IsDepth 8 ∧ 0 ≤ evalAll6 a.uY1 (fun t => xFull P (vTriple false false true t)) ∧
  a.uY2.IsDepth 8 ∧ 0 ≤ evalAll6 a.uY2 (fun t => xFull P (vTriple true true false t)) ∧
  a.uY3.IsDepth 8 ∧ 0 ≤ evalAll6 a.uY3 (fun t => xFull P (vTriple true true true t)) ∧
  a.uPp0.IsDepth 8 ∧ 0 ≤ evalAll6 a.uPp0 (fun t => shadowSign false t * normMoment (T1 P) (s3Tuple6 (toS3Idx6 t))) ∧
  a.uPp1.IsDepth 8 ∧ 0 ≤ evalAll6 a.uPp1 (fun t => shadowSign true t * normMoment (T1 P) (s3Tuple6 (toS3Idx6 t))) ∧
  a.uQt0.IsDepth 8 ∧ 0 ≤ evalAll6 a.uQt0 (qtVal bx P 0) ∧
  a.uQt1.IsDepth 8 ∧ 0 ≤ evalAll6 a.uQt1 (qtVal bx P 1) ∧
  a.uQt2.IsDepth 8 ∧ 0 ≤ evalAll6 a.uQt2 (qtVal bx P 2) ∧
  a.uQt3.IsDepth 8 ∧ 0 ≤ evalAll6 a.uQt3 (qtVal bx P 3) ∧
  a.uQt3_0.IsDepth 8 ∧ 0 ≤ evalAll6 a.uQt3_0 (qt3Val bx P false) ∧
  a.uQt3_1.IsDepth 8 ∧ 0 ≤ evalAll6 a.uQt3_1 (qt3Val bx P true) ∧
  a.tXY.IsDepth 9 ∧ 0 ≤ treeEval 9 a.tXY (xFullNat P)

private lemma foldl_treeAdd_eval' {α : Type*} {d : ℕ} (l : List α)
    (idx : α → ℕ) (val : α → ℤ) {t : VecTree} (ht : t.IsDepth d)
    (hb : ∀ e ∈ l, idx e < 2 ^ d) (x : ℕ → ℝ) :
    treeEval d (l.foldl (fun a e => treeAdd d a (idx e) (val e)) t) x =
      treeEval d t x + (l.map fun e => (val e : ℝ) * x (idx e)).sum := by
  induction l generalizing t with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hhd : idx hd < 2 ^ d := hb hd (List.mem_cons_self ..)
      have htl : ∀ e ∈ tl, idx e < 2 ^ d := fun e he => hb e (List.mem_cons_of_mem _ he)
      rw [ih (treeAdd_isDepth ht _ _) htl, treeEval_treeAdd ht hhd]; ring

private lemma contractTerw6Blk_masked_nonneg {akId q : ℕ} (hak : akId < 16)
    {Z_lt L_lt D : List ℤ} {acc : VecTree} (hacc : acc.IsDepth 8)
    (hpsd : checkBlockPsd375 (6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1) q Z_lt L_lt D = true)
    (fFull : Tuple5 → ℝ) (fVal : Tuple5 → ℝ)
    (hK_psd : ∀ w : PauliStr 6 → ℝ, 0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, w x * fFull (pairTuple x y) * w y)
    (hodd : ∀ t : Tuple5, t.2.2.2.2 % 2 ≠ 0 → fFull t = 0)
    (hmatch : ∀ (ir jr t p : ℕ),
      let a := (ak6List.getD akId (0, 0)).1; let k := (ak6List.getD akId (0, 0)).2
      ir < 6 + a - 2 * k + 1 → jr < 6 + a - 2 * k + 1 →
      a ≤ t → t ≤ k + ir → t ≤ k + jr → (k + ir) + (k + jr) ≤ 6 + t → p ≤ t → (t - p) % 2 = 0 →
      fFull (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) =
        terwScalar (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p) *
        fVal (6 - ((k + ir) + (k + jr) - t), p, k + ir - t, k + jr - t, t - p)) :
    (contractTerw6Blk akId Z_lt acc).IsDepth 8 ∧
    treeEval 8 acc (fun a6 => if a6 < 130 then fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) ≤
      treeEval 8 (contractTerw6Blk akId Z_lt acc) (fun a6 => if a6 < 130 then fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) := by
  have h1 := contractTerw6Blk_nonneg hak hacc hpsd fFull fVal hK_psd hodd hmatch
  refine ⟨h1.1, ?_⟩
  have hlen : terw6Table.length = 16 := by rw [terw6Table_eq]; decide
  have hlt130 : ∀ e ∈ terw6Table.getD akId [], e.a6 < 130 := fun e he => by
    have hm : terw6Table.getD akId [] ∈ terw6Table := by
      rw [List.getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp terw6Table_lt130 _ hm) e he)
  have hlt256 : ∀ e ∈ terw6Table.getD akId [], e.a6 < 256 := fun e he => Nat.lt_trans (hlt130 e he) (by decide)
  have hev_full : treeEval 8 (contractTerw6Blk akId Z_lt acc) (fun a6 => fVal (allEven6List.getD a6 (0, 0, 0, 0, 0))) =
      treeEval 8 acc (fun a6 => fVal (allEven6List.getD a6 (0, 0, 0, 0, 0))) +
      ((terw6Table.getD akId []).map fun e => ((getZ Z_lt e.ir e.jr * e.cf : ℤ) : ℝ) * fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0))).sum := by
    unfold contractTerw6Blk
    exact foldl_treeAdd_eval' (terw6Table.getD akId [])
      (fun e => e.a6) (fun e => getZ Z_lt e.ir e.jr * e.cf) hacc hlt256 (fun a6 => fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)))
  have hev_mask : treeEval 8 (contractTerw6Blk akId Z_lt acc) (fun a6 => if a6 < 130 then fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) =
      treeEval 8 acc (fun a6 => if a6 < 130 then fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) +
      ((terw6Table.getD akId []).map fun e => ((getZ Z_lt e.ir e.jr * e.cf : ℤ) : ℝ) * (if e.a6 < 130 then fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0)) else 0)).sum := by
    unfold contractTerw6Blk
    exact foldl_treeAdd_eval' (terw6Table.getD akId [])
      (fun e => e.a6) (fun e => getZ Z_lt e.ir e.jr * e.cf) hacc hlt256 (fun a6 => if a6 < 130 then fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0)
  have hmap_eq : ((terw6Table.getD akId []).map fun e => ((getZ Z_lt e.ir e.jr * e.cf : ℤ) : ℝ) * (if e.a6 < 130 then fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0)) else 0)).sum =
      ((terw6Table.getD akId []).map fun e => ((getZ Z_lt e.ir e.jr * e.cf : ℤ) : ℝ) * fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0))).sum := by
    congr 1; exact List.map_congr_left fun e he => by rw [if_pos (hlt130 e he)]
  linarith only [h1.2, hev_full, hev_mask, hmap_eq]

private lemma contractTerw6Drop0Blk_masked_nonneg {akId q : ℕ} (hak0 : akId = 0)
    {Z_lt L_lt D : List ℤ} {acc : VecTree} (hacc : acc.IsDepth 8)
    (hpsd : checkBlockPsd375 6 q Z_lt L_lt D = true)
    (fFull : Tuple5 → ℝ) (fVal : Tuple5 → ℝ)
    (hK_psd : ∀ w : PauliStr 6 → ℝ, 0 ≤ ∑ x : PauliStr 6, ∑ y : PauliStr 6, w x * fFull (pairTuple x y) * w y)
    (hodd : ∀ t : Tuple5, t.2.2.2.2 % 2 ≠ 0 → fFull t = 0)
    (hmatch : ∀ (ir jr t p : ℕ),
      ir < 6 → jr < 6 →
      t ≤ ir + 1 → t ≤ jr + 1 → (ir + 1) + (jr + 1) ≤ 6 + t → p ≤ t → (t - p) % 2 = 0 →
      fFull (6 - ((ir + 1) + (jr + 1) - t), p, ir + 1 - t, jr + 1 - t, t - p) =
        terwScalar (6 - ((ir + 1) + (jr + 1) - t), p, ir + 1 - t, jr + 1 - t, t - p) *
        fVal (6 - ((ir + 1) + (jr + 1) - t), p, ir + 1 - t, jr + 1 - t, t - p)) :
    (contractTerw6Drop0Blk akId Z_lt acc).IsDepth 8 ∧
    treeEval 8 acc (fun a6 => if a6 < 130 then fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) ≤
      treeEval 8 (contractTerw6Drop0Blk akId Z_lt acc) (fun a6 => if a6 < 130 then fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) := by
  have h1 := contractTerw6Drop0Blk_nonneg hak0 hacc hpsd fFull fVal hK_psd hodd hmatch
  refine ⟨h1.1, ?_⟩
  have hlen : terw6Table.length = 16 := by rw [terw6Table_eq]; decide
  have hlt130 : ∀ e ∈ terw6Table.getD akId [], e.a6 < 130 := fun e he => by
    have hm : terw6Table.getD akId [] ∈ terw6Table := by
      rw [List.getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp terw6Table_lt130 _ hm) e he)
  have hlt256 : ∀ e ∈ terw6Table.getD akId [], (e.ir == 0 || e.jr == 0) = false → e.a6 < 256 :=
    fun e he _ => Nat.lt_trans (hlt130 e he) (by decide)
  have hev_full := contractTerw6Drop0List_eval (terw6Table.getD akId []) Z_lt hacc hlt256
    (fun a6 => fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)))
  have hev_mask := contractTerw6Drop0List_eval (terw6Table.getD akId []) Z_lt hacc hlt256
    (fun a6 => if a6 < 130 then fVal (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0)
  have hmap_eq : ((terw6Table.getD akId []).map fun e =>
        if (e.ir == 0 || e.jr == 0) then 0
        else ((getZ Z_lt (e.ir - 1) (e.jr - 1) * e.cf : ℤ) : ℝ) * (if e.a6 < 130 then fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0)) else 0)).sum =
      ((terw6Table.getD akId []).map fun e =>
        if (e.ir == 0 || e.jr == 0) then 0
        else ((getZ Z_lt (e.ir - 1) (e.jr - 1) * e.cf : ℤ) : ℝ) * fVal (allEven6List.getD e.a6 (0, 0, 0, 0, 0))).sum := by
    congr 1; exact List.map_congr_left fun e he => by rw [if_pos (hlt130 e he)]
  unfold contractTerw6Drop0Blk at h1 ⊢
  linarith only [h1.2, hev_full, hev_mask, hmap_eq]

private lemma ak6List_ge1_k_pos :
    (List.finRange 16).all (fun i => decide (i.1 = 0 ∨ 1 ≤ (ak6List.getD i.1 (0, 0)).2)) = true := by decide

set_option maxHeartbeats 600000 in
private lemma stepBlkAcc_preserves {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hab : bx.a ≤ bx.b) (hb : 3 * bx.b ≤ 3200)
    {a : BlkAcc375} (ha : BlkAccValid bx P a) {b : BlockCert375} (hb_chk : checkBlkValid b = true) :
    BlkAccValid bx P (stepBlkAcc a b) := by
  unfold checkBlkValid at hb_chk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb_chk
  obtain ⟨⟨⟨hfam, hak_cond⟩, hsz⟩, hpsd⟩ := hb_chk
  rcases ha with ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
    hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
    hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  -- Helper for `BREST` families (fam 2..5)
  have hbrest_step : ∀ (isR isSh : Bool) (u : VecTree), u.IsDepth 8 →
      0 ≤ treeEval 8 u (fun a6 => if a6 < 130 then
        let t := allEven6List.getD a6 (0, 0, 0, 0, 0)
        brestFactor (1 + (bx.d : ℝ) / 3200) isR isSh
          (t.2.1 + t.2.2.1 + t.2.2.2.2) (t.2.1 + t.2.2.2.1 + t.2.2.2.2) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) *
        ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 (toS3Idx6 t))) else 0) →
      ¬ b.fam < 2 → ¬ ((b.fam = 16 ∨ b.fam = 17) ∧ b.akId = 0) →
      (contractTerw6Blk b.akId b.Z_lt u).IsDepth 8 ∧
      0 ≤ treeEval 8 (contractTerw6Blk b.akId b.Z_lt u) (fun a6 => if a6 < 130 then
        let t := allEven6List.getD a6 (0, 0, 0, 0, 0)
        brestFactor (1 + (bx.d : ℝ) / 3200) isR isSh
          (t.2.1 + t.2.2.1 + t.2.2.2.2) (t.2.1 + t.2.2.2.1 + t.2.2.2.2) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) *
        ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 (toS3Idx6 t))) else 0) := by
    intro isR isSh u hud hu0 hnf2 hnd0
    have hak16 : b.akId < 16 := by rw [if_neg hnf2] at hak_cond; exact of_decide_eq_true hak_cond
    have hsz' : b.sz = 6 + (ak6List.getD b.akId (0, 0)).1 - 2 * (ak6List.getD b.akId (0, 0)).2 + 1 := by
      rw [hsz]; unfold expectedBlkSz; rw [if_neg hnf2, if_neg hnd0]
    rw [hsz'] at hpsd
    have hc := contractTerw6Blk_masked_nonneg hak16 hud hpsd
      (fun t => terwScalar t * brestFactor (1 + (bx.d : ℝ) / 3200) isR isSh
        (t.2.1 + t.2.2.1 + t.2.2.2.2) (t.2.1 + t.2.2.2.1 + t.2.2.2.2) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) *
        ∑ col : Fin 375, (xTrestMapCoeff (toS3Idx6 t) col : ℝ) * xFull P col)
      (fun t => brestFactor (1 + (bx.d : ℝ) / 3200) isR isSh
        (t.2.1 + t.2.2.1 + t.2.2.2.2) (t.2.1 + t.2.2.2.1 + t.2.2.2.2) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) *
        ((1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 (toS3Idx6 t))))
      (brestKernel_psd hA isR isSh)
      (fun t hodd => by simp [terwScalar, hodd])
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => by rw [avg_normMoment_Trest_eq_xTrestMap P]; ring)
    exact ⟨hc.1, le_trans hu0 hc.2⟩
  -- Helper for `QtQtQt` families (fam 16, 17)
  have hqt3_step : ∀ (isSh : Bool) (u : VecTree), u.IsDepth 8 →
      0 ≤ treeEval 8 u (fun a6 => if a6 < 130 then qt3Val bx P isSh (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) →
      (b.fam = 16 ∨ b.fam = 17) →
      let u' := if b.akId == 0 then contractTerw6Drop0Blk b.akId b.Z_lt u else contractTerw6Blk b.akId b.Z_lt u
      u'.IsDepth 8 ∧
      0 ≤ treeEval 8 u' (fun a6 => if a6 < 130 then qt3Val bx P isSh (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) := by
    intro isSh u hud hu0 hf16
    have hnf2 : ¬ b.fam < 2 := by omega
    have hak16 : b.akId < 16 := by rw [if_neg hnf2] at hak_cond; exact of_decide_eq_true hak_cond
    obtain ⟨fQ, hQ_psd, hQ_odd, hQ_eq⟩ := terw6Qt3Block_psd hA hb hab isSh
    by_cases hak0 : b.akId = 0
    · have hbeq : (b.akId == 0) = true := beq_iff_eq.mpr hak0
      dsimp only; rw [if_pos hbeq]
      have hsz6 : b.sz = 6 := by rw [hsz]; unfold expectedBlkSz; rw [if_neg hnf2, if_pos ⟨hf16, hak0⟩]
      rw [hsz6] at hpsd
      have hc := contractTerw6Drop0Blk_masked_nonneg hak0 hud hpsd fQ (qt3Val bx P isSh) hQ_psd hQ_odd
        (fun ir jr t p _ _ ht1 ht2 ht3 hp _ => hQ_eq _ (by dsimp only [tuple5Sum]; omega) (by dsimp only; omega) (by dsimp only; omega))
      exact ⟨hc.1, le_trans hu0 hc.2⟩
    · have hbeq : (b.akId == 0) = false := beq_false_of_ne hak0
      dsimp only; rw [if_neg (by simp [hbeq])]
      have hsz' : b.sz = 6 + (ak6List.getD b.akId (0, 0)).1 - 2 * (ak6List.getD b.akId (0, 0)).2 + 1 := by
        rw [hsz]; unfold expectedBlkSz; rw [if_neg hnf2, if_neg (by tauto)]
      rw [hsz'] at hpsd
      have hk_pos : 1 ≤ (ak6List.getD b.akId (0, 0)).2 := by
        have h := of_decide_eq_true (List.all_eq_true.mp ak6List_ge1_k_pos ⟨b.akId, hak16⟩ (List.mem_finRange _))
        exact h.resolve_left hak0
      have hc := contractTerw6Blk_masked_nonneg hak16 hud hpsd fQ (qt3Val bx P isSh) hQ_psd hQ_odd
        (fun ir jr t p _ _ _ ht1 ht2 ht3 hp _ => hQ_eq _ (by dsimp only [tuple5Sum]; omega) (by dsimp only; omega) (by dsimp only; omega))
      exact ⟨hc.1, le_trans hu0 hc.2⟩
  -- Dispatch on `b.fam ∈ 0..23`!
  unfold stepBlkAcc
  rcases b with ⟨fam, akId, sz, q, Z_lt, L_lt, D⟩
  dsimp only at hfam hak_cond hsz hpsd hbrest_step hqt3_step ⊢
  match fam, hfam, hak_cond, hsz, hpsd, hbrest_step, hqt3_step with
  | 0, _, hak_cond, hsz, hpsd, _, _ =>
      have hak20 : akId < 20 := of_decide_eq_true hak_cond
      have hsz' : sz = 7 + (ak7List.getD akId (0, 0)).1 - 2 * (ak7List.getD akId (0, 0)).2 + 1 := by
        rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw7Blk_nonneg hA hak20 false hu56d hpsd
      exact ⟨hc.1, le_trans hu56 hc.2, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 1, _, hak_cond, hsz, hpsd, _, _ =>
      have hak20 : akId < 20 := of_decide_eq_true hak_cond
      have hsz' : sz = 7 + (ak7List.getD akId (0, 0)).1 - 2 * (ak7List.getD akId (0, 0)).2 + 1 := by
        rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw7Blk_nonneg hA hak20 true hu56d hpsd
      exact ⟨hc.1, le_trans hu56 hc.2, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 2, _, _, _, _, hbrest_step, _ =>
      have hc := hbrest_step false false a.uBrest0 hb0d hb0 (by omega) (by omega)
      exact ⟨hu56d, hu56, hc.1, hc.2, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 3, _, _, _, _, hbrest_step, _ =>
      have hc := hbrest_step false true a.uBrest1 hb1d hb1 (by omega) (by omega)
      exact ⟨hu56d, hu56, hb0d, hb0, hc.1, hc.2, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 4, _, _, _, _, hbrest_step, _ =>
      have hc := hbrest_step true false a.uBrest2 hb2d hb2 (by omega) (by omega)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hc.1, hc.2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 5, _, _, _, _, hbrest_step, _ =>
      have hc := hbrest_step true true a.uBrest3 hb3d hb3 (by omega) (by omega)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hc.1, hc.2,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 6, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hy0d hpsd
        (fun t => terwScalar t * xFull P (vTriple false false false t))
        (fun t => xFull P (vTriple false false false t))
        (terw6YKernel_psd hA hb false false)
        (fun t hodd => by simp [terwScalar, hodd]) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hc.1, le_trans hy0 hc.2, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 7, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hy1d hpsd
        (fun t => terwScalar t * xFull P (vTriple false false true t))
        (fun t => xFull P (vTriple false false true t))
        (terw6YKernel_psd hA hb false true)
        (fun t hodd => by simp [terwScalar, hodd]) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hc.1, le_trans hy1 hc.2, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 8, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hy2d hpsd
        (fun t => terwScalar t * xFull P (vTriple true true false t))
        (fun t => xFull P (vTriple true true false t))
        (terw6YKernel_psd hA hb true false)
        (fun t hodd => by simp [terwScalar, hodd]) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hc.1, le_trans hy2 hc.2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 9, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hy3d hpsd
        (fun t => terwScalar t * xFull P (vTriple true true true t))
        (fun t => xFull P (vTriple true true true t))
        (terw6YKernel_psd hA hb true true)
        (fun t hodd => by simp [terwScalar, hodd]) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hc.1, le_trans hy3 hc.2, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 10, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hpp0d hpsd
        (fun t => terwScalar t * shadowSign false t * ∑ col : Fin 375, (xT1MapCoeff (toS3Idx6 t) col : ℝ) * xFull P col)
        (fun t => shadowSign false t * normMoment (T1 P) (s3Tuple6 (toS3Idx6 t)))
        (terw6PpKernel_psd hA hb false)
        (fun t hodd => by simp [terwScalar, hodd])
        (fun _ _ _ _ _ _ _ _ _ _ _ _ => by rw [normMoment_T1_eq_xT1Map P]; ring)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hc.1, le_trans hpp0 hc.2, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 11, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hpp1d hpsd
        (fun t => terwScalar t * shadowSign true t * ∑ col : Fin 375, (xT1MapCoeff (toS3Idx6 t) col : ℝ) * xFull P col)
        (fun t => shadowSign true t * normMoment (T1 P) (s3Tuple6 (toS3Idx6 t)))
        (terw6PpKernel_psd hA hb true)
        (fun t hodd => by simp [terwScalar, hodd])
        (fun _ _ _ _ _ _ _ _ _ _ _ _ => by rw [normMoment_T1_eq_xT1Map P]; ring)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hc.1, le_trans hpp1 hc.2,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 12, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hqt0d hpsd
        (fun t => terwScalar t * qtVal bx P 0 t) (qtVal bx P 0) (terw6QtKernel_psd hA hb 0)
        (fun t hodd => by simp [terwScalar, hodd]) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hc.1, le_trans hqt0 hc.2, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 13, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hqt1d hpsd
        (fun t => terwScalar t * qtVal bx P 1 t) (qtVal bx P 1) (terw6QtKernel_psd hA hb 1)
        (fun t hodd => by simp [terwScalar, hodd]) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hc.1, le_trans hqt1 hc.2, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 14, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hqt2d hpsd
        (fun t => terwScalar t * qtVal bx P 2 t) (qtVal bx P 2) (terw6QtKernel_psd hA hb 2)
        (fun t hodd => by simp [terwScalar, hodd]) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hc.1, le_trans hqt2 hc.2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 15, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6Blk_masked_nonneg hak16 hqt3d hpsd
        (fun t => terwScalar t * qtVal bx P 3 t) (qtVal bx P 3) (terw6QtKernel_psd hA hb 3)
        (fun t hodd => by simp [terwScalar, hodd]) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hc.1, le_trans hqt3 hc.2, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  | 16, _, _, _, _, _, hqt3_step =>
      have hc := hqt3_step false a.uQt3_0 hq30d hq30 (Or.inl rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hc.1, hc.2, hq31d, hq31, hxyd, hxy⟩
  | 17, _, _, _, _, _, hqt3_step =>
      have hc := hqt3_step true a.uQt3_1 hq31d hq31 (Or.inr rfl)
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hc.1, hc.2, hxyd, hxy⟩
  | 18, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6XYBlk_nonneg hA hak16 0 (Or.inl rfl) hxyd hpsd
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hc.1, le_trans hxy hc.2⟩
  | 19, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6XYBlk_nonneg hA hak16 0 (Or.inr rfl) hxyd hpsd
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hc.1, le_trans hxy hc.2⟩
  | 20, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6XYBlk_nonneg hA hak16 1 (Or.inl rfl) hxyd hpsd
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hc.1, le_trans hxy hc.2⟩
  | 21, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6XYBlk_nonneg hA hak16 1 (Or.inr rfl) hxyd hpsd
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hc.1, le_trans hxy hc.2⟩
  | 22, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6XYBlk_nonneg hA hak16 2 (Or.inl rfl) hxyd hpsd
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hc.1, le_trans hxy hc.2⟩
  | 23, _, hak_cond, hsz, hpsd, _, _ =>
      have hak16 : akId < 16 := of_decide_eq_true hak_cond
      have hsz' : sz = 6 + (ak6List.getD akId (0, 0)).1 - 2 * (ak6List.getD akId (0, 0)).2 + 1 := by rw [hsz]; rfl
      rw [hsz'] at hpsd
      have hc := contractTerw6XYBlk_nonneg hA hak16 2 (Or.inr rfl) hxyd hpsd
      exact ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
        hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
        hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hc.1, le_trans hxy hc.2⟩
  | n + 24, hfam, _, _, _, _, _ => exact absurd hfam (by omega)

private lemma pushYAll6_sound (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (bA bB : Bool)
    {u130 acc9 : VecTree} (hu : u130.IsDepth 8) (hacc : acc9.IsDepth 9) :
    (pushYAll6 bA bB u130 acc9).IsDepth 9 ∧
    treeEval 9 (pushYAll6 bA bB u130 acc9) (xFullNat P) =
      treeEval 9 acc9 (xFullNat P) +
      treeEval 8 u130 (fun a6 => if a6 < 130 then xFull P (vTriple bA bA bB (allEven6List.getD a6 (0, 0, 0, 0, 0))) else 0) := by
  unfold pushYAll6
  exact treeFold_sound hu acc9
    (fun a6 v acc =>
      match all6MetaTable[a6]? with
      | none => acc
      | some m =>
          let col :=
            match bA, bB with
            | false, false => m.v000
            | false, true => m.v001
            | true, false => m.v110
            | true, true => m.v111
          treeAdd 9 acc col v)
    (fun t => t.IsDepth 9) (fun t => treeEval 9 t (xFullNat P))
    (fun a6 => if a6 < 130 then xFull P (vTriple bA bA bB (allEven6List.getD a6 (0, 0, 0, 0, 0))) else 0)
    hacc (fun k v a ha => by
      rw [all6MetaTable_getElem?]
      by_cases hk : k < 130
      · rw [dif_pos hk, if_pos hk]
        refine ⟨treeAdd_isDepth ha _ _, ?_⟩
        cases bA <;> cases bB <;> dsimp only [computeAll6Meta] <;>
          rw [treeEval_treeAdd ha (Nat.lt_trans (vTriple _ _ _ _).2 (by decide)), xFullNat_fin]
      · rw [dif_neg hk, if_neg hk]; exact ⟨ha, by ring⟩)

private lemma pushPpAll6_sound (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (isSh : Bool)
    {u130 acc39 : VecTree} (hu : u130.IsDepth 8) (hacc : acc39.IsDepth 6) :
    (pushPpAll6 isSh u130 acc39).IsDepth 6 ∧
    treeEval 6 (pushPpAll6 isSh u130 acc39) (y39Nat (fun m => normMoment (T1 P) (s3Tuple6 m))) =
      treeEval 6 acc39 (y39Nat (fun m => normMoment (T1 P) (s3Tuple6 m))) +
      treeEval 8 u130 (fun a6 => if a6 < 130 then
        let t := allEven6List.getD a6 (0, 0, 0, 0, 0)
        shadowSign isSh t * normMoment (T1 P) (s3Tuple6 (toS3Idx6 t)) else 0) := by
  unfold pushPpAll6
  exact treeFold_sound hu acc39
    (fun a6 v acc =>
      match all6MetaTable[a6]? with
      | none => acc
      | some m =>
          let sh : ℤ := if isSh then (if m.c2 % 2 = 1 then -1 else 1) else 1
          treeAdd 6 acc m.s3Idx (v * sh))
    (fun t => t.IsDepth 6) (fun t => treeEval 6 t (y39Nat (fun m => normMoment (T1 P) (s3Tuple6 m))))
    (fun a6 => if a6 < 130 then
      let t := allEven6List.getD a6 (0, 0, 0, 0, 0)
      shadowSign isSh t * normMoment (T1 P) (s3Tuple6 (toS3Idx6 t)) else 0)
    hacc (fun k v a ha => by
      rw [all6MetaTable_getElem?]
      by_cases hk : k < 130
      · rw [dif_pos hk, if_pos hk]
        refine ⟨treeAdd_isDepth ha _ _, ?_⟩
        set t := allEven6List.getD k (0, 0, 0, 0, 0)
        dsimp only [computeAll6Meta]
        rw [treeEval_treeAdd ha (Nat.lt_trans (toS3Idx6 t).2 (by decide)), y39Nat_fin, Int.cast_mul]
        have hsh : ((if isSh then (if (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) % 2 = 1 then (-1 : ℤ) else 1) else 1 : ℤ) : ℝ) =
            shadowSign isSh t := by
          cases isSh
          · simp [shadowSign]
          · unfold shadowSign; simp only [↓reduceIte]
            rcases Nat.even_or_odd (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) with ⟨m, hm⟩ | ⟨m, hm⟩
            · rw [if_neg (by omega), hm, show m + m = 2 * m by omega, pow_mul]; norm_num
            · rw [if_pos (by omega), hm, pow_succ, pow_mul]; norm_num
        rw [hsh]; ring
      · rw [dif_neg hk, if_neg hk]; exact ⟨ha, by ring⟩)

private lemma treeEval_treeAdd6 {t : VecTree} (ht : t.IsDepth 9)
    {i1 i2 i3 i4 i5 i6 : ℕ} (h1 : i1 < 512) (h2 : i2 < 512) (h3 : i3 < 512)
    (h4 : i4 < 512) (h5 : i5 < 512) (h6 : i6 < 512)
    (v1 v2 v3 v4 v5 v6 : ℤ) (x : ℕ → ℝ) :
    treeEval 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 t i1 v1) i2 v2) i3 v3) i4 v4) i5 v5) i6 v6) x =
      treeEval 9 t x + (v1 : ℝ) * x i1 + (v2 : ℝ) * x i2 + (v3 : ℝ) * x i3 +
        (v4 : ℝ) * x i4 + (v5 : ℝ) * x i5 + (v6 : ℝ) * x i6 := by
  have hd1 := treeAdd_isDepth ht i1 v1
  have hd2 := treeAdd_isDepth hd1 i2 v2
  have hd3 := treeAdd_isDepth hd2 i3 v3
  have hd4 := treeAdd_isDepth hd3 i4 v4
  have hd5 := treeAdd_isDepth hd4 i5 v5
  rw [treeEval_treeAdd hd5 h6, treeEval_treeAdd hd4 h5, treeEval_treeAdd hd3 h4,
    treeEval_treeAdd hd2 h3, treeEval_treeAdd hd1 h2, treeEval_treeAdd ht h1]

private lemma treeEval_treeAdd8 {t : VecTree} (ht : t.IsDepth 9)
    {i1 i2 i3 i4 i5 i6 i7 i8 : ℕ} (h1 : i1 < 512) (h2 : i2 < 512) (h3 : i3 < 512) (h4 : i4 < 512)
    (h5 : i5 < 512) (h6 : i6 < 512) (h7 : i7 < 512) (h8 : i8 < 512)
    (v1 v2 v3 v4 v5 v6 v7 v8 : ℤ) (x : ℕ → ℝ) :
    treeEval 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 t i1 v1) i2 v2) i3 v3) i4 v4) i5 v5) i6 v6) i7 v7) i8 v8) x =
      treeEval 9 t x + (v1 : ℝ) * x i1 + (v2 : ℝ) * x i2 + (v3 : ℝ) * x i3 + (v4 : ℝ) * x i4 +
        (v5 : ℝ) * x i5 + (v6 : ℝ) * x i6 + (v7 : ℝ) * x i7 + (v8 : ℝ) * x i8 := by
  have hd1 := treeAdd_isDepth ht i1 v1
  have hd2 := treeAdd_isDepth hd1 i2 v2
  have hd3 := treeAdd_isDepth hd2 i3 v3
  have hd4 := treeAdd_isDepth hd3 i4 v4
  have hd5 := treeAdd_isDepth hd4 i5 v5
  have hd6 := treeAdd_isDepth hd5 i6 v6
  have hd7 := treeAdd_isDepth hd6 i7 v7
  rw [treeEval_treeAdd hd7 h8, treeEval_treeAdd hd6 h7, treeEval_treeAdd hd5 h6, treeEval_treeAdd hd4 h5,
    treeEval_treeAdd hd3 h4, treeEval_treeAdd hd2 h3, treeEval_treeAdd hd1 h2, treeEval_treeAdd ht h1]

private lemma pushQtAll6_sound {bx : Box3200} (hb : 3 * bx.b ≤ 3200) (hab : bx.a ≤ bx.b)
    (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (knd : Fin 4)
    {u130 acc9 : VecTree} (hu : u130.IsDepth 8) (hacc : acc9.IsDepth 9) :
    (pushQtAll6 bx knd.1 u130 acc9).IsDepth 9 ∧
    treeEval 9 (pushQtAll6 bx knd.1 u130 acc9) (xFullNat P) =
      treeEval 9 acc9 (xFullNat P) +
      (13 * (paZ bx : ℝ) * (mbZ bx : ℝ) * (pbZ bx : ℝ) * (maZ bx : ℝ)) *
        treeEval 8 u130 (fun a6 => if a6 < 130 then qtVal bx P knd (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) := by
  have hpa_ne : (paZ bx : ℝ) ≠ 0 := by unfold paZ; push_cast; positivity
  have hpb_ne : (pbZ bx : ℝ) ≠ 0 := by unfold pbZ; push_cast; positivity
  have hmb_ne : (mbZ bx : ℝ) ≠ 0 := by
    have : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    unfold mbZ; push_cast; linarith only [this]
  have hma_ne : (maZ bx : ℝ) ≠ 0 := by
    have h1 : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    have h2 : (bx.a : ℝ) ≤ (bx.b : ℝ) := by exact_mod_cast hab
    unfold maZ; push_cast; linarith only [h1, h2]
  have h := treeFold_sound hu acc9
    (fun a6 v acc =>
      match all6MetaTable[a6]? with
      | none => acc
      | some m =>
          let pa := paZ bx; let ma := maZ bx; let pb := pbZ bx; let mb := mbZ bx
          let wc := m.c2
          if knd.1 = 0 ∨ knd.1 = 1 then
            let sh : ℤ := if knd.1 = 1 then (if wc % 2 = 1 then -1 else 1) else 1
            let fI : ℤ := if wc = 0 then 16 * pa * mb * pb * ma else 0
            let c0n : ℤ := fI - sh * 13 * 3200 * pa * mb * ma
            let c1n : ℤ := fI - sh * 13 * 3200 * pa * mb * pb
            treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 acc m.v000 (v * c0n)) m.v001 (v * c1n)) m.v010 (v * c0n)) m.v011 (v * c1n)) m.v100 (v * c0n)) m.v101 (v * c1n)) m.v110 (v * c0n)) m.v111 (v * c1n)
          else if knd.1 = 2 then
            let fI : ℤ := if wc = 0 then 32 * 3200 * mb * pb * ma else 0
            treeAdd 9 (treeAdd 9 acc m.v000 (v * (fI - 13 * 3200 * pa * mb * ma))) m.v001 (v * (-13 * 3200 * pa * mb * pb))
          else
            let fI : ℤ := if wc = 0 then 32 * 3200 * pa * pb * ma else 0
            treeAdd 9 (treeAdd 9 acc m.v110 (v * (-13 * 3200 * pa * mb * ma))) m.v111 (v * (fI - 13 * 3200 * pa * mb * pb)))
    (fun t => t.IsDepth 9) (fun t => treeEval 9 t (xFullNat P))
    (fun a6 => (13 * (paZ bx : ℝ) * (mbZ bx : ℝ) * (pbZ bx : ℝ) * (maZ bx : ℝ)) *
      if a6 < 130 then qtVal bx P knd (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0)
    hacc (fun k v a ha => by
      rw [all6MetaTable_getElem?]
      by_cases hk : k < 130
      · rw [dif_pos hk, if_pos hk]
        set t := allEven6List.getD k (0, 0, 0, 0, 0)
        have hlt : ∀ b1 b2 b3, (vTriple b1 b2 b3 t).1 < 512 := fun b1 b2 b3 => Nat.lt_trans (vTriple b1 b2 b3 t).2 (by decide)
        have h1pb : (1 + (bx.b : ℝ) / 3200)⁻¹ = 3200 / (pbZ bx : ℝ) := by
          rw [inv_eq_one_div, div_eq_div_iff (by unfold pbZ at hpb_ne; push_cast at hpb_ne; intro h; apply hpb_ne; linarith) hpb_ne]
          unfold pbZ; push_cast; ring
        have h1ma : (1 - (bx.a : ℝ) / 3200)⁻¹ = 3200 / (maZ bx : ℝ) := by
          rw [inv_eq_one_div, div_eq_div_iff (by unfold maZ at hma_ne; push_cast at hma_ne; intro h; apply hma_ne; linarith) hma_ne]
          unfold maZ; push_cast; ring
        have h1pa : (1 + (bx.a : ℝ) / 3200) = (paZ bx : ℝ) / 3200 := by unfold paZ; push_cast; ring
        have h1mb : (1 - (bx.b : ℝ) / 3200) = (mbZ bx : ℝ) / 3200 := by unfold mbZ; push_cast; ring
        have hsign : ∀ c : ℕ, ((if c % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) = (-1 : ℝ) ^ c := by
          intro c; rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [if_neg (by omega), hm, show m + m = 2 * m by omega, pow_mul]; norm_num
          · rw [if_pos (by omega), hm, pow_succ, pow_mul]; norm_num
        fin_cases knd
        · dsimp only [Fin.zero_eta, Fin.val_zero, computeAll6Meta]
          rw [if_pos (Or.inl rfl)]
          refine ⟨treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth ha _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _, ?_⟩
          rw [treeEval_treeAdd8 ha (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _)]
          simp only [xFullNat_fin, qtVal, Fintype.sum_bool, h1pb, h1ma]
          by_cases hwc : t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0
          · simp only [if_pos hwc]; push_cast; field_simp [hpb_ne, hma_ne]; ring
          · simp only [if_neg hwc]; push_cast; field_simp [hpb_ne, hma_ne]; ring
        · dsimp only [Fin.mk_one, Fin.val_one, computeAll6Meta]
          rw [if_pos (Or.inr rfl)]
          refine ⟨treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth ha _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _, ?_⟩
          rw [treeEval_treeAdd8 ha (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _)]
          simp only [xFullNat_fin, qtVal, Fintype.sum_bool, h1pb, h1ma]
          by_cases hwc : t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0
          · simp only [if_pos hwc, Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_ofNat, hsign, hwc, pow_zero]
            push_cast; field_simp [hpb_ne, hma_ne]; ring
          · simp only [if_neg hwc, ↓reduceIte, Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_ofNat, hsign]
            field_simp [hpb_ne, hma_ne]; ring
        · dsimp only [Fin.reduceFinMk, Fin.val_two, computeAll6Meta]
          rw [if_neg (by omega), if_pos rfl]
          refine ⟨treeAdd_isDepth (treeAdd_isDepth ha _ _) _ _, ?_⟩
          rw [treeEval_treeAdd (treeAdd_isDepth ha _ _) (hlt _ _ _), treeEval_treeAdd ha (hlt _ _ _)]
          simp only [xFullNat_fin, qtVal, h1pb, h1ma, h1pa]
          by_cases hwc : t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0
          · simp only [if_pos hwc]; push_cast; field_simp [hpa_ne, hpb_ne, hma_ne]; ring
          · simp only [if_neg hwc]; push_cast; field_simp [hpa_ne, hpb_ne, hma_ne]; ring
        · dsimp only [Fin.reduceFinMk, show (3 : Fin 4).1 = 3 from rfl, computeAll6Meta]
          rw [if_neg (by omega), if_neg (by omega)]
          refine ⟨treeAdd_isDepth (treeAdd_isDepth ha _ _) _ _, ?_⟩
          rw [treeEval_treeAdd (treeAdd_isDepth ha _ _) (hlt _ _ _), treeEval_treeAdd ha (hlt _ _ _)]
          simp only [xFullNat_fin, qtVal, h1pb, h1ma, h1mb]
          by_cases hwc : t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0
          · simp only [if_pos hwc]; push_cast; field_simp [hmb_ne, hpb_ne, hma_ne]; ring
          · simp only [if_neg hwc]; push_cast; field_simp [hmb_ne, hpb_ne, hma_ne]; ring
      · rw [dif_neg hk, if_neg hk]; exact ⟨ha, by ring⟩)
  unfold pushQtAll6
  refine ⟨h.1, ?_⟩
  rw [h.2, treeEval_mul_const hu]

private lemma pushQt3All6_sound {bx : Box3200} (hb : 3 * bx.b ≤ 3200) (hab : bx.a ≤ bx.b)
    (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (isSh : Bool)
    {u130 acc9 : VecTree} (hu : u130.IsDepth 8) (hacc : acc9.IsDepth 9) :
    (pushQt3All6 bx isSh u130 acc9).IsDepth 9 ∧
    treeEval 9 (pushQt3All6 bx isSh u130 acc9) (xFullNat P) =
      treeEval 9 acc9 (xFullNat P) +
      (13 * (pbZ bx : ℝ) ^ 3 * (maZ bx : ℝ) ^ 3) *
        treeEval 8 u130 (fun a6 => if a6 < 130 then qt3Val bx P isSh (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0) := by
  have hpb_ne : (pbZ bx : ℝ) ≠ 0 := by unfold pbZ; push_cast; positivity
  have hma_ne : (maZ bx : ℝ) ≠ 0 := by
    have h1 : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    have h2 : (bx.a : ℝ) ≤ (bx.b : ℝ) := by exact_mod_cast hab
    unfold maZ; push_cast; linarith only [h1, h2]
  have h1pb : (1 + (bx.b : ℝ) / 3200)⁻¹ = 3200 / (pbZ bx : ℝ) := by
    rw [inv_eq_one_div, div_eq_div_iff (by unfold pbZ at hpb_ne; push_cast at hpb_ne; intro h; apply hpb_ne; linarith) hpb_ne]
    unfold pbZ; push_cast; ring
  have h1ma : (1 - (bx.a : ℝ) / 3200)⁻¹ = 3200 / (maZ bx : ℝ) := by
    rw [inv_eq_one_div, div_eq_div_iff (by unfold maZ at hma_ne; push_cast at hma_ne; intro h; apply hma_ne; linarith) hma_ne]
    unfold maZ; push_cast; ring
  have hTrQt : (64 - 26 * (1 + (bx.a : ℝ) / 3200) * (1 + (bx.b : ℝ) / 3200)⁻¹ -
      26 * (1 - (bx.b : ℝ) / 3200) * (1 - (bx.a : ℝ) / 3200)⁻¹) =
      (numTrQtZ bx : ℝ) / ((pbZ bx : ℝ) * (maZ bx : ℝ)) := by
    rw [h1pb, h1ma]; unfold numTrQtZ paZ maZ pbZ mbZ
    have hpb' : ((3200 : ℝ) + (bx.b : ℝ)) ≠ 0 := by simpa [pbZ] using hpb_ne
    have hma' : ((3200 : ℝ) - (bx.a : ℝ)) ≠ 0 := by simpa [maZ] using hma_ne
    push_cast; field_simp [hpb', hma']
  have h := treeFold_sound hu acc9
    (fun a6 v acc =>
      match all6MetaTable[a6]? with
      | none => acc
      | some m =>
          let pb := pbZ bx; let ma := maZ bx; let numQ := numTrQtZ bx
          if m.c0 = 0 ∨ m.c1 = 0 then acc
          else if m.c2 = 0 then
            let base := v * numQ * 2560000
            treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 acc m.v000 (base * ma * ma)) m.v001 (base * ma * ma)) m.v010 (base * ma * pb)) m.v011 (base * ma * pb)) m.v100 (base * pb * ma)) m.v101 (base * pb * ma)) m.v110 (base * pb * pb)) m.v111 (base * pb * pb)
          else
            let sh : ℤ := if isSh then (if m.c2 % 2 = 1 then -1 else 1) else 1
            let base := -v * sh * 13 * (3200 ^ 3)
            treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 (treeAdd 9 acc m.v000 (base * ma * ma * ma)) m.v001 (base * ma * ma * pb)) m.v010 (base * ma * pb * ma)) m.v011 (base * ma * pb * pb)) m.v100 (base * pb * ma * ma)) m.v101 (base * pb * ma * pb)) m.v110 (base * pb * pb * ma)) m.v111 (base * pb * pb * pb))
    (fun t => t.IsDepth 9) (fun t => treeEval 9 t (xFullNat P))
    (fun a6 => (13 * (pbZ bx : ℝ) ^ 3 * (maZ bx : ℝ) ^ 3) *
      if a6 < 130 then qt3Val bx P isSh (allEven6List.getD a6 (0, 0, 0, 0, 0)) else 0)
    hacc (fun k v a ha => by
      rw [all6MetaTable_getElem?]
      by_cases hk : k < 130
      · rw [dif_pos hk, if_pos hk]
        set t := allEven6List.getD k (0, 0, 0, 0, 0)
        dsimp only [computeAll6Meta]
        have hlt : ∀ b1 b2 b3, (vTriple b1 b2 b3 t).1 < 512 := fun b1 b2 b3 => Nat.lt_trans (vTriple b1 b2 b3 t).2 (by decide)
        by_cases hc01 : t.2.1 + t.2.2.1 + t.2.2.2.2 = 0 ∨ t.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0
        · rw [if_pos hc01]; exact ⟨ha, by simp only [qt3Val, if_pos hc01, mul_zero, add_zero]⟩
        · rw [if_neg hc01]
          by_cases hwc : t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0
          · rw [if_pos hwc]
            refine ⟨treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth ha _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _, ?_⟩
            rw [treeEval_treeAdd8 ha (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _)]
            simp only [xFullNat_fin, qt3Val, if_neg hc01, if_pos hwc, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
            rw [hTrQt, h1pb, h1ma]
            push_cast; field_simp [hpb_ne, hma_ne]; ring
          · rw [if_neg hwc]
            refine ⟨treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth ha _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _, ?_⟩
            rw [treeEval_treeAdd8 ha (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _)]
            simp only [xFullNat_fin, qt3Val, if_neg hc01, if_neg hwc, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, h1pb, h1ma]
            have hsh : ((if isSh then (if (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) % 2 = 1 then (-1 : ℤ) else 1) else 1 : ℤ) : ℝ) =
                shadowSign isSh t := by
              cases isSh
              · simp [shadowSign]
              · unfold shadowSign; simp only [↓reduceIte]
                rcases Nat.even_or_odd (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) with ⟨m, hm⟩ | ⟨m, hm⟩
                · rw [if_neg (by omega), hm, show m + m = 2 * m by omega, pow_mul]; norm_num
                · rw [if_pos (by omega), hm, pow_succ, pow_mul]; norm_num
            simp only [Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, hsh]
            field_simp [hpb_ne, hma_ne]; ring
      · rw [dif_neg hk, if_neg hk]; exact ⟨ha, by ring⟩)
  unfold pushQt3All6
  refine ⟨h.1, ?_⟩
  rw [h.2, treeEval_mul_const hu]

private lemma addUnitScaled_sound {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (scale : ℤ) {t : VecTree} (ht : t.IsDepth 9) :
    (addUnitScaled scale t).IsDepth 9 ∧
    treeEval 9 (addUnitScaled scale t) (xFullNat P) =
      treeEval 9 t (xFullNat P) + (scale : ℝ) * 140608 := by
  refine ⟨treeAddSparse_isDepth scale _ ht, ?_⟩
  unfold addUnitScaled
  rw [treeEval_treeAddSparse scale _ ht (table_getD_bounds aiTable_bounds 0)]
  have hai0 : evalSparse (aiTable.getD 0 []) (xFullNat P) = 208 * weightAI P 0 := evalSparse_aiTable hA 0
  rw [hai0, weightAI_zero hA]; ring

private lemma diagTriplesTable_getElem? (w : ℕ) :
    diagTriplesTable[w]? = if w < 7 then some (computeDiagTriple w) else none := by
  rw [diagTriplesTable_eq]
  by_cases hw : w < 7
  · rw [if_pos hw, List.getElem?_map, List.getElem?_range hw]; rfl
  · rw [if_neg hw, List.getElem?_map, List.getElem?_eq_none (by simp; omega)]; rfl

private lemma addS6Qt_sound {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hab : bx.a ≤ bx.b) (hb : 3 * bx.b ≤ 3200)
    {lv : ℤ} (hlv : 0 ≤ lv) {t : VecTree} (ht : t.IsDepth 9)
    {l : List ℕ} (hl : l = List.range 6) :
    (l.foldl (addS6QtStep bx lv)
      (addUnitScaled (lv * 18 * numTrQtZ bx * numTrQtZ bx * M_s6qt0 bx) t)).IsDepth 9 ∧
    treeEval 9 t (xFullNat P) ≤
      treeEval 9 (l.foldl (addS6QtStep bx lv)
        (addUnitScaled (lv * 18 * numTrQtZ bx * numTrQtZ bx * M_s6qt0 bx) t)) (xFullNat P) := by
  have hpa_pos : (0 : ℝ) < (paZ bx : ℝ) := by unfold paZ; push_cast; positivity
  have hpb_pos : (0 : ℝ) < (pbZ bx : ℝ) := by unfold pbZ; push_cast; positivity
  have hmb_pos : (0 : ℝ) < (mbZ bx : ℝ) := by
    have : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    unfold mbZ; push_cast; linarith only [this]
  have hma_pos : (0 : ℝ) < (maZ bx : ℝ) := by
    have h1 : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    have h2 : (bx.a : ℝ) ≤ (bx.b : ℝ) := by exact_mod_cast hab
    unfold maZ; push_cast; linarith only [h1, h2]
  have hS_pos : (0 : ℝ) < (S_glob bx : ℝ) := by unfold S_glob D_const; push_cast; positivity
  have hlvR : (0 : ℝ) ≤ (lv : ℝ) := by exact_mod_cast hlv
  have h0 := addUnitScaled_sound hA (lv * 18 * numTrQtZ bx * numTrQtZ bx * M_s6qt0 bx) ht
  have h1pb : (1 + (bx.b : ℝ) / 3200)⁻¹ = 3200 / (pbZ bx : ℝ) := by
    rw [inv_eq_one_div, div_eq_div_iff (by unfold pbZ at hpb_pos; push_cast at hpb_pos; linarith) (ne_of_gt hpb_pos)]
    unfold pbZ; push_cast; ring
  have h1ma : (1 - (bx.a : ℝ) / 3200)⁻¹ = 3200 / (maZ bx : ℝ) := by
    rw [inv_eq_one_div, div_eq_div_iff (by unfold maZ at hma_pos; push_cast at hma_pos; linarith) (ne_of_gt hma_pos)]
    unfold maZ; push_cast; ring
  have hpb_ne := ne_of_gt hpb_pos; have hma_ne := ne_of_gt hma_pos
  have hM : (M_s6qtW bx : ℝ) = (S_glob bx : ℝ) * (1 / 64) * (1 / 52) * (3200 ^ 2 / 40000) / ((pbZ bx : ℝ) ^ 2 * (maZ bx : ℝ) ^ 2) := by
    unfold M_s6qtW S_glob D_const; push_cast; field_simp [hpb_ne, hma_ne]; ring
  have hfold : ∀ (ls : List ℕ) (acc : VecTree), acc.IsDepth 9 →
      (ls.foldl (addS6QtStep bx lv) acc).IsDepth 9 ∧
      treeEval 9 (ls.foldl (addS6QtStep bx lv) acc) (xFullNat P) =
      treeEval 9 acc (xFullNat P) + (ls.map fun w0 =>
        let w := w0 + 1
        if w < 7 then
          (lv : ℝ) * (S_glob bx : ℝ) * (1 / 64 : ℝ) * ((-1 : ℝ) ^ w) * (krawtchouk 1 w 6 : ℝ) * ((Nat.choose 6 w : ℝ) / 52) *
            ((1 + (bx.b : ℝ) / 3200)⁻¹ ^ 2 * (xFull P (vTriple false false false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false false true (6 - w, w, 0, 0, 0))) +
             2 * (1 + (bx.b : ℝ) / 3200)⁻¹ * (1 - (bx.a : ℝ) / 3200)⁻¹ * (xFull P (vTriple false true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false true true (6 - w, w, 0, 0, 0))) +
             (1 - (bx.a : ℝ) / 3200)⁻¹ ^ 2 * (xFull P (vTriple true true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple true true true (6 - w, w, 0, 0, 0))))
        else 0).sum := by
    intro ls; induction ls with
    | nil => intro acc ha; exact ⟨ha, by simp⟩
    | cons w0 tl ih =>
        intro acc ha; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hstep : (addS6QtStep bx lv acc w0).IsDepth 9 ∧
            treeEval 9 (addS6QtStep bx lv acc w0) (xFullNat P) = treeEval 9 acc (xFullNat P) +
              (if w0 + 1 < 7 then
                (lv : ℝ) * (S_glob bx : ℝ) * (1 / 64 : ℝ) * ((-1 : ℝ) ^ (w0 + 1)) * (krawtchouk 1 (w0 + 1) 6 : ℝ) * ((Nat.choose 6 (w0 + 1) : ℝ) / 52) *
                  ((1 + (bx.b : ℝ) / 3200)⁻¹ ^ 2 * (xFull P (vTriple false false false (6 - (w0 + 1), w0 + 1, 0, 0, 0)) + xFull P (vTriple false false true (6 - (w0 + 1), w0 + 1, 0, 0, 0))) +
                   2 * (1 + (bx.b : ℝ) / 3200)⁻¹ * (1 - (bx.a : ℝ) / 3200)⁻¹ * (xFull P (vTriple false true false (6 - (w0 + 1), w0 + 1, 0, 0, 0)) + xFull P (vTriple false true true (6 - (w0 + 1), w0 + 1, 0, 0, 0))) +
                   (1 - (bx.a : ℝ) / 3200)⁻¹ ^ 2 * (xFull P (vTriple true true false (6 - (w0 + 1), w0 + 1, 0, 0, 0)) + xFull P (vTriple true true true (6 - (w0 + 1), w0 + 1, 0, 0, 0))))
              else 0) := by
          unfold addS6QtStep; dsimp only; rw [diagTriplesTable_getElem?]
          by_cases hw : w0 + 1 < 7
          · rw [if_pos hw, if_pos hw]
            set w := w0 + 1
            have hlt : ∀ b1 b2 b3, (vTriple b1 b2 b3 (6 - w, w, 0, 0, 0)).1 < 512 :=
              fun b1 b2 b3 => Nat.lt_trans (vTriple b1 b2 b3 _).2 (by decide)
            dsimp only [computeDiagTriple]
            refine ⟨treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth (treeAdd_isDepth ha _ _) _ _) _ _) _ _) _ _) _ _, ?_⟩
            rw [treeEval_treeAdd6 ha (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _) (hlt _ _ _)]
            simp only [xFullNat_fin]
            have hsg : ((if w % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) = (-1 : ℝ) ^ w := by
              rcases Nat.even_or_odd w with ⟨m, hm⟩ | ⟨m, hm⟩
              · rw [if_neg (by omega), hm, show m + m = 2 * m by omega, pow_mul]; norm_num
              · rw [if_pos (by omega), hm, pow_succ, pow_mul]; norm_num
            rw [h1pb, h1ma]; simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hsg]
            rw [hM]; field_simp [hpb_ne, hma_ne]; ring
          · rw [if_neg hw, if_neg hw]; exact ⟨ha, by ring⟩
        obtain ⟨hd, he⟩ := ih _ hstep.1
        exact ⟨hd, by rw [he, hstep.2]; ring⟩
  obtain ⟨hd, he⟩ := hfold l _ h0.1
  refine ⟨hd, ?_⟩
  rw [he, h0.2, hl]
  have hS6 := ineq_S6Qt_1 hA hb hab
  have hTrQt : (64 - 26 * (1 + (bx.a : ℝ) / 3200) * (1 + (bx.b : ℝ) / 3200)⁻¹ -
      26 * (1 - (bx.b : ℝ) / 3200) * (1 - (bx.a : ℝ) / 3200)⁻¹) =
      (numTrQtZ bx : ℝ) / ((pbZ bx : ℝ) * (maZ bx : ℝ)) := by
    rw [h1pb, h1ma]; unfold numTrQtZ paZ maZ pbZ mbZ
    have hpb' : ((3200 : ℝ) + (bx.b : ℝ)) ≠ 0 := by simpa [pbZ] using hpb_ne
    have hma' : ((3200 : ℝ) - (bx.a : ℝ)) ≠ 0 := by simpa [maZ] using hma_ne
    push_cast; field_simp [hpb', hma']
  have hIco : ((List.range 6).map fun w0 =>
      if w0 + 1 < 7 then
        (lv : ℝ) * (S_glob bx : ℝ) * (1 / 64 : ℝ) * ((-1 : ℝ) ^ (w0 + 1)) * (krawtchouk 1 (w0 + 1) 6 : ℝ) * ((Nat.choose 6 (w0 + 1) : ℝ) / 52) *
          ((1 + (bx.b : ℝ) / 3200)⁻¹ ^ 2 * (xFull P (vTriple false false false (6 - (w0 + 1), w0 + 1, 0, 0, 0)) + xFull P (vTriple false false true (6 - (w0 + 1), w0 + 1, 0, 0, 0))) +
           2 * (1 + (bx.b : ℝ) / 3200)⁻¹ * (1 - (bx.a : ℝ) / 3200)⁻¹ * (xFull P (vTriple false true false (6 - (w0 + 1), w0 + 1, 0, 0, 0)) + xFull P (vTriple false true true (6 - (w0 + 1), w0 + 1, 0, 0, 0))) +
           (1 - (bx.a : ℝ) / 3200)⁻¹ ^ 2 * (xFull P (vTriple true true false (6 - (w0 + 1), w0 + 1, 0, 0, 0)) + xFull P (vTriple true true true (6 - (w0 + 1), w0 + 1, 0, 0, 0))))
      else 0).sum =
      (lv : ℝ) * (S_glob bx : ℝ) * (1 / 64 : ℝ) * ∑ w ∈ Finset.Ico 1 7,
        ((-1 : ℝ) ^ w) * (krawtchouk 1 w 6 : ℝ) * ((Nat.choose 6 w : ℝ) / 52) *
          ((1 + (bx.b : ℝ) / 3200)⁻¹ ^ 2 * (xFull P (vTriple false false false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false false true (6 - w, w, 0, 0, 0))) +
           2 * (1 + (bx.b : ℝ) / 3200)⁻¹ * (1 - (bx.a : ℝ) / 3200)⁻¹ * (xFull P (vTriple false true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple false true true (6 - w, w, 0, 0, 0))) +
           (1 - (bx.a : ℝ) / 3200)⁻¹ ^ 2 * (xFull P (vTriple true true false (6 - w, w, 0, 0, 0)) + xFull P (vTriple true true true (6 - w, w, 0, 0, 0)))) := by
    rw [list_sum_map_nodup List.nodup_range]
    have hto : (List.range 6).toFinset = Finset.range 6 := by ext k; simp
    rw [hto, Finset.mul_sum]
    refine Finset.sum_bij (fun w0 _ => w0 + 1) ?_ ?_ ?_ ?_
    · intro w0 hw0; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hw0; omega
    · intro a _ b _ h; omega
    · intro w hw; rw [Finset.mem_Ico] at hw; exact ⟨w - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro w0 hw0; have := Finset.mem_range.mp hw0; rw [if_pos (by omega)]; ring
  have hterm0 : ((lv * 18 * numTrQtZ bx * numTrQtZ bx * M_s6qt0 bx : ℤ) : ℝ) * 140608 =
      (lv : ℝ) * (S_glob bx : ℝ) * (1 / 64 : ℝ) * ((krawtchouk 1 0 6 : ℝ) *
        (64 - 26 * (1 + (bx.a : ℝ) / 3200) * (1 + (bx.b : ℝ) / 3200)⁻¹ -
         26 * (1 - (bx.b : ℝ) / 3200) * (1 - (bx.a : ℝ) / 3200)⁻¹) ^ 2) := by
    have hk10 : krawtchouk 1 0 6 = 18 := by decide
    rw [hTrQt, hk10]; unfold M_s6qt0 S_glob D_const
    push_cast; field_simp [hpb_ne, hma_ne]; ring
  rw [hIco, hterm0]
  have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) hS6
  linarith only [hnn]

set_option maxHeartbeats 400000 in
private lemma addIneqTerm_sound {bx : Box3200} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hA : AlignedCodeInBox bx P) (hab : bx.a ≤ bx.b) (hb : 3 * bx.b ≤ 3200)
    {ineqId : ℕ} (hi : ineqId < 54) {lv : ℤ} (hlv : 0 ≤ lv) {t : VecTree} (ht : t.IsDepth 9) :
    (addIneqTerm bx ineqId lv t).IsDepth 9 ∧
    treeEval 9 t (xFullNat P) ≤ treeEval 9 (addIneqTerm bx ineqId lv t) (xFullNat P) := by
  have hpa_pos : (0 : ℝ) < (paZ bx : ℝ) := by unfold paZ; push_cast; positivity
  have hpb_pos : (0 : ℝ) < (pbZ bx : ℝ) := by unfold pbZ; push_cast; positivity
  have hmb_pos : (0 : ℝ) < (mbZ bx : ℝ) := by
    have : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    unfold mbZ; push_cast; linarith only [this]
  have hma_pos : (0 : ℝ) < (maZ bx : ℝ) := by
    have h1 : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    have h2 : (bx.a : ℝ) ≤ (bx.b : ℝ) := by exact_mod_cast hab
    unfold maZ; push_cast; linarith only [h1, h2]
  have hS_pos : (0 : ℝ) < (S_glob bx : ℝ) := by
    unfold S_glob D_const; push_cast; positivity
  have hlvR : (0 : ℝ) ≤ (lv : ℝ) := by exact_mod_cast hlv
  unfold addIneqTerm
  by_cases hlv0 : lv = 0
  · subst hlv0; simp [ht]
  rw [if_neg (by simp [beq_false_of_ne hlv0])]
  by_cases h7 : ineqId < 7
  · rw [if_pos h7]
    refine ⟨treeAddSparse_isDepth _ _ ht, ?_⟩
    rw [treeEval_treeAddSparse _ _ ht (table_getD_bounds aiTable_bounds ineqId)]
    have hai : evalSparse (aiTable.getD ineqId []) (xFullNat P) = 208 * weightAI P ineqId := evalSparse_aiTable hA ⟨ineqId, h7⟩
    rw [hai]
    have hM_nn : (0 : ℝ) ≤ (M_208 bx : ℝ) := by unfold M_208; push_cast; positivity
    have hnn := mul_nonneg (mul_nonneg hlvR hM_nn) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 208) (weightAI_nonneg P ineqId))
    rw [Int.cast_mul]; linarith only [hnn]
  rw [if_neg h7]
  by_cases h14 : ineqId < 14
  · rw [if_pos h14]
    refine ⟨treeAddSparse_isDepth _ _ ht, ?_⟩
    rw [treeEval_treeAddSparse _ _ ht (table_getD_bounds azTable_bounds (ineqId - 7))]
    have haz : evalSparse (azTable.getD (ineqId - 7) []) (xFullNat P) = 208 * weightAZ P (ineqId - 7) := evalSparse_azTable hA ⟨ineqId - 7, by omega⟩
    rw [haz]
    have hM_nn : (0 : ℝ) ≤ (M_208 bx : ℝ) := by unfold M_208; push_cast; positivity
    have hnn := mul_nonneg (mul_nonneg hlvR hM_nn) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 208) (weightAZ_nonneg P (ineqId - 7)))
    rw [Int.cast_mul]; linarith only [hnn]
  rw [if_neg h14]
  by_cases h21 : ineqId < 21
  · rw [if_pos h21]
    refine ⟨treeAdd_isDepth ht _ _, ?_⟩
    rw [treeEval_treeAdd ht (by omega)]
    have hxy : xFullNat P (238 + (ineqId - 14)) = weightAXY P (ineqId - 14) := by
      have := (xFullNat_fin P (vAXY ⟨ineqId - 14, by omega⟩)).trans (xFull_vAXY P ⟨ineqId - 14, by omega⟩)
      exact this
    rw [hxy]
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (weightAXY_nonneg P (ineqId - 14))
    rw [Int.cast_mul]; linarith only [hnn]
  rw [if_neg h21]
  by_cases h21e : ineqId = 21
  · rw [if_pos h21e]
    refine ⟨treeAddSparse_isDepth _ _ ht, ?_⟩
    rw [treeEval_treeAddSparse _ _ ht (col_lt_of_all s0_0Table_bounds)]
    have hM_nn : (0 : ℝ) ≤ (M_26624 bx : ℝ) := by unfold M_26624; push_cast; positivity
    have hnn := mul_nonneg (mul_nonneg hlvR hM_nn) (evalSparse_s0_0Table_nonneg hA)
    rw [Int.cast_mul]; linarith only [hnn]
  rw [if_neg h21e]
  by_cases h22e : ineqId = 22
  · rw [if_pos h22e]; exact addS6Qt_sound hA hab hb hlv ht rfl
  rw [if_neg h22e]
  by_cases h23e : ineqId = 23
  · rw [if_pos h23e]
    have ht1 : (treeAddSparse 9 (lv * M_208 bx) (azTable.getD 0 []) t).IsDepth 9 := treeAddSparse_isDepth _ _ ht
    have hu := addUnitScaled_sound hA (-lv * (bx.a : ℤ) * (bx.a : ℤ) * M_boxA bx) ht1
    refine ⟨hu.1, ?_⟩
    rw [hu.2, treeEval_treeAddSparse _ _ ht (table_getD_bounds azTable_bounds 0)]
    have haz0 : evalSparse (azTable.getD 0 []) (xFullNat P) = 208 * weightAZ P 0 := evalSparse_azTable hA 0
    rw [haz0]
    have hlo := ineq_box_A0Z_lo hA
    have hrel1 : ((lv * M_208 bx : ℤ) : ℝ) * (208 * weightAZ P 0) = (lv : ℝ) * (S_glob bx : ℝ) * weightAZ P 0 := by
      unfold M_208 S_glob D_const; push_cast; ring
    have hrel2 : ((-lv * (bx.a : ℤ) * (bx.a : ℤ) * M_boxA bx : ℤ) : ℝ) * 140608 =
        -(lv : ℝ) * (S_glob bx : ℝ) * ((26 : ℝ) ^ 2 * ((bx.a : ℝ) / 3200) ^ 2) := by
      unfold M_boxA S_glob D_const; push_cast; ring
    rw [hrel1, hrel2]
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr hlo)
    linarith only [hnn]
  rw [if_neg h23e]
  by_cases h24e : ineqId = 24
  · rw [if_pos h24e]
    have ht1 : (treeAddSparse 9 (lv * M_208 bx) (aiTable.getD 1 []) t).IsDepth 9 := treeAddSparse_isDepth _ _ ht
    have hu := addUnitScaled_sound hA (-lv * (bx.c : ℤ) * (bx.c : ℤ) * M_boxA bx) ht1
    refine ⟨hu.1, ?_⟩
    rw [hu.2, treeEval_treeAddSparse _ _ ht (table_getD_bounds aiTable_bounds 1)]
    have hai1 : evalSparse (aiTable.getD 1 []) (xFullNat P) = 208 * weightAI P 1 := evalSparse_aiTable hA 1
    rw [hai1]
    have hlo := ineq_box_A1I_lo hA
    have hrel1 : ((lv * M_208 bx : ℤ) : ℝ) * (208 * weightAI P 1) = (lv : ℝ) * (S_glob bx : ℝ) * weightAI P 1 := by
      unfold M_208 S_glob D_const; push_cast; ring
    have hrel2 : ((-lv * (bx.c : ℤ) * (bx.c : ℤ) * M_boxA bx : ℤ) : ℝ) * 140608 =
        -(lv : ℝ) * (S_glob bx : ℝ) * ((26 : ℝ) ^ 2 * ((bx.c : ℝ) / 3200) ^ 2) := by
      unfold M_boxA S_glob D_const; push_cast; ring
    rw [hrel1, hrel2]
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr hlo)
    linarith only [hnn]
  rw [if_neg h24e]
  have htr_box := ineq_box_traces hA hb
  have hv22 : xFullNat P 22 = xFull P (vTriple false false false (6, 0, 0, 0, 0)) := by
    have h : (vTriple false false false (6, 0, 0, 0, 0)).1 = 22 := by decide
    rw [← h, xFullNat_fin]
  have hv88 : xFullNat P 88 = xFull P (vTriple false false true (6, 0, 0, 0, 0)) := by
    have h : (vTriple false false true (6, 0, 0, 0, 0)).1 = 88 := by decide
    rw [← h, xFullNat_fin]
  have hv168 : xFullNat P 168 = xFull P (vTriple true true false (6, 0, 0, 0, 0)) := by
    have h : (vTriple true true false (6, 0, 0, 0, 0)).1 = 168 := by decide
    rw [← h, xFullNat_fin]
  have hv221 : xFullNat P 221 = xFull P (vTriple true true true (6, 0, 0, 0, 0)) := by
    have h : (vTriple true true true (6, 0, 0, 0, 0)).1 = 221 := by decide
    rw [← h, xFullNat_fin]
  have hMtr : (M_boxTr bx : ℝ) * 140608 = (S_glob bx : ℝ) * (26 : ℝ) ^ 3 / (3200 : ℝ) ^ 3 := by
    unfold M_boxTr S_glob D_const; push_cast; ring
  by_cases h25e : ineqId = 25
  · rw [if_pos h25e]
    have hu := addUnitScaled_sound hA (-lv * paZ bx ^ 3 * M_boxTr bx) (treeAdd_isDepth ht 22 (lv * S_glob bx))
    refine ⟨hu.1, ?_⟩
    rw [hu.2, treeEval_treeAdd ht (by norm_num), hv22]
    have h1 := htr_box.1
    have hrel : ((-lv * paZ bx ^ 3 * M_boxTr bx : ℤ) : ℝ) * 140608 =
        -(lv : ℝ) * (S_glob bx : ℝ) * ((26 : ℝ) ^ 3 * (1 + (bx.a : ℝ) / 3200) ^ 3) := by
      have hpa : (paZ bx : ℝ) = 3200 * (1 + (bx.a : ℝ) / 3200) := by unfold paZ; push_cast; ring
      push_cast; rw [mul_assoc, hMtr, hpa]; ring
    rw [hrel]; push_cast
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr h1)
    linarith only [hnn]
  rw [if_neg h25e]
  by_cases h26e : ineqId = 26
  · rw [if_pos h26e]
    have hu := addUnitScaled_sound hA (-lv * paZ bx ^ 2 * maZ bx * M_boxTr bx) (treeAdd_isDepth ht 88 (lv * S_glob bx))
    refine ⟨hu.1, ?_⟩
    rw [hu.2, treeEval_treeAdd ht (by norm_num), hv88]
    have h2 := htr_box.2.1
    have hrel : ((-lv * paZ bx ^ 2 * maZ bx * M_boxTr bx : ℤ) : ℝ) * 140608 =
        -(lv : ℝ) * (S_glob bx : ℝ) * ((26 : ℝ) ^ 3 * (1 + (bx.a : ℝ) / 3200) ^ 2 * (1 - (bx.a : ℝ) / 3200)) := by
      have hpa : (paZ bx : ℝ) = 3200 * (1 + (bx.a : ℝ) / 3200) := by unfold paZ; push_cast; ring
      have hma : (maZ bx : ℝ) = 3200 * (1 - (bx.a : ℝ) / 3200) := by unfold maZ; push_cast; ring
      push_cast; rw [mul_assoc, hMtr, hpa, hma]; ring
    rw [hrel]; push_cast
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr h2)
    linarith only [hnn]
  rw [if_neg h26e]
  by_cases h27e : ineqId = 27
  · rw [if_pos h27e]
    have hu := addUnitScaled_sound hA (lv * paZ bx * maZ bx ^ 2 * M_boxTr bx) (treeAdd_isDepth ht 168 (-lv * S_glob bx))
    refine ⟨hu.1, ?_⟩
    rw [hu.2, treeEval_treeAdd ht (by norm_num), hv168]
    have h3 := htr_box.2.2.1
    have hrel : ((lv * paZ bx * maZ bx ^ 2 * M_boxTr bx : ℤ) : ℝ) * 140608 =
        (lv : ℝ) * (S_glob bx : ℝ) * ((26 : ℝ) ^ 3 * (1 + (bx.a : ℝ) / 3200) * (1 - (bx.a : ℝ) / 3200) ^ 2) := by
      have hpa : (paZ bx : ℝ) = 3200 * (1 + (bx.a : ℝ) / 3200) := by unfold paZ; push_cast; ring
      have hma : (maZ bx : ℝ) = 3200 * (1 - (bx.a : ℝ) / 3200) := by unfold maZ; push_cast; ring
      push_cast; rw [mul_assoc, hMtr, hpa, hma]; ring
    rw [hrel]; push_cast
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr h3)
    linarith only [hnn]
  rw [if_neg h27e]
  by_cases h28e : ineqId = 28
  · rw [if_pos h28e]
    have hu := addUnitScaled_sound hA (-lv * mbZ bx ^ 3 * M_boxTr bx) (treeAdd_isDepth ht 221 (lv * S_glob bx))
    refine ⟨hu.1, ?_⟩
    rw [hu.2, treeEval_treeAdd ht (by norm_num), hv221]
    have h4 := htr_box.2.2.2.1
    have hrel : ((-lv * mbZ bx ^ 3 * M_boxTr bx : ℤ) : ℝ) * 140608 =
        -(lv : ℝ) * (S_glob bx : ℝ) * ((26 : ℝ) ^ 3 * (1 - (bx.b : ℝ) / 3200) ^ 3) := by
      have hmb : (mbZ bx : ℝ) = 3200 * (1 - (bx.b : ℝ) / 3200) := by unfold mbZ; push_cast; ring
      push_cast; rw [mul_assoc, hMtr, hmb]; ring
    rw [hrel]; push_cast
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr h4)
    linarith only [hnn]
  rw [if_neg h28e]
  by_cases h29e : ineqId = 29
  · rw [if_pos h29e]
    have hu := addUnitScaled_sound hA (lv * maZ bx ^ 3 * M_boxTr bx) (treeAdd_isDepth ht 221 (-lv * S_glob bx))
    refine ⟨hu.1, ?_⟩
    rw [hu.2, treeEval_treeAdd ht (by norm_num), hv221]
    have h5 := htr_box.2.2.2.2
    have hrel : ((lv * maZ bx ^ 3 * M_boxTr bx : ℤ) : ℝ) * 140608 =
        (lv : ℝ) * (S_glob bx : ℝ) * ((26 : ℝ) ^ 3 * (1 - (bx.a : ℝ) / 3200) ^ 3) := by
      have hma : (maZ bx : ℝ) = 3200 * (1 - (bx.a : ℝ) / 3200) := by unfold maZ; push_cast; ring
      push_cast; rw [mul_assoc, hMtr, hma]; ring
    rw [hrel]; push_cast
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr h5)
    linarith only [hnn]
  rw [if_neg h29e]
  -- `pt_*` ratios (ineqId ∈ 30..53)
  by_cases h36 : ineqId < 36
  · rw [if_pos h36]; dsimp only; rw [diagTriplesTable_getElem?, if_pos (by omega)]
    set w := ineqId - 29
    have hlt0 : (vTriple false false false (6 - w, w, 0, 0, 0)).1 < 512 := Nat.lt_trans (vTriple _ _ _ _).2 (by decide)
    have hlt1 : (vTriple false false true (6 - w, w, 0, 0, 0)).1 < 512 := Nat.lt_trans (vTriple _ _ _ _).2 (by decide)
    dsimp only [computeDiagTriple]
    refine ⟨treeAdd_isDepth (treeAdd_isDepth ht _ _) _ _, ?_⟩
    rw [treeEval_treeAdd (treeAdd_isDepth ht _ _) hlt0, treeEval_treeAdd ht hlt1, xFullNat_fin, xFullNat_fin]
    have hpt := (ineq_pt_ratios hA hb (w := w) (by omega)).1
    have hrat : (1 - (bx.b : ℝ) / 3200) / (1 + (bx.b : ℝ) / 3200) = (mbZ bx : ℝ) / (pbZ bx : ℝ) := by
      unfold mbZ pbZ; push_cast; field_simp [ne_of_gt hpb_pos]
    have hM : ((mbZ bx : ℝ) * (M_divPb bx : ℝ)) = (S_glob bx : ℝ) * ((mbZ bx : ℝ) / (pbZ bx : ℝ)) := by
      unfold M_divPb S_glob; push_cast; field_simp [ne_of_gt hpb_pos]
    rw [hrat] at hpt
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr hpt)
    push_cast; rw [mul_assoc (-(lv : ℝ)) (mbZ bx : ℝ) _, hM]; linarith only [hnn]
  rw [if_neg h36]
  by_cases h42 : ineqId < 42
  · rw [if_pos h42]; dsimp only; rw [diagTriplesTable_getElem?, if_pos (by omega)]
    set w := ineqId - 35
    have hlt0 : (vTriple false false false (6 - w, w, 0, 0, 0)).1 < 512 := Nat.lt_trans (vTriple _ _ _ _).2 (by decide)
    have hlt1 : (vTriple false false true (6 - w, w, 0, 0, 0)).1 < 512 := Nat.lt_trans (vTriple _ _ _ _).2 (by decide)
    dsimp only [computeDiagTriple]
    refine ⟨treeAdd_isDepth (treeAdd_isDepth ht _ _) _ _, ?_⟩
    rw [treeEval_treeAdd (treeAdd_isDepth ht _ _) hlt1, treeEval_treeAdd ht hlt0, xFullNat_fin, xFullNat_fin]
    have hpt := (ineq_pt_ratios hA hb (w := w) (by omega)).2.1
    have hrat : (1 - (bx.a : ℝ) / 3200) / (1 + (bx.a : ℝ) / 3200) = (maZ bx : ℝ) / (paZ bx : ℝ) := by
      unfold maZ paZ; push_cast; field_simp [ne_of_gt hpa_pos]
    have hM : ((maZ bx : ℝ) * (M_divPa bx : ℝ)) = (S_glob bx : ℝ) * ((maZ bx : ℝ) / (paZ bx : ℝ)) := by
      unfold M_divPa S_glob; push_cast; field_simp [ne_of_gt hpa_pos]
    rw [hrat] at hpt
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr hpt)
    push_cast; rw [mul_assoc (lv : ℝ) (maZ bx : ℝ) _, hM]; linarith only [hnn]
  rw [if_neg h42]
  by_cases h48 : ineqId < 48
  · rw [if_pos h48]; dsimp only; rw [diagTriplesTable_getElem?, if_pos (by omega)]
    set w := ineqId - 41
    have hlt0 : (vTriple true true false (6 - w, w, 0, 0, 0)).1 < 512 := Nat.lt_trans (vTriple _ _ _ _).2 (by decide)
    have hlt1 : (vTriple true true true (6 - w, w, 0, 0, 0)).1 < 512 := Nat.lt_trans (vTriple _ _ _ _).2 (by decide)
    dsimp only [computeDiagTriple]
    refine ⟨treeAdd_isDepth (treeAdd_isDepth ht _ _) _ _, ?_⟩
    rw [treeEval_treeAdd (treeAdd_isDepth ht _ _) hlt1, treeEval_treeAdd ht hlt0, xFullNat_fin, xFullNat_fin]
    have hpt := (ineq_pt_ratios hA hb (w := w) (by omega)).2.2.1
    have hrat : (1 + (bx.a : ℝ) / 3200) / (1 - (bx.a : ℝ) / 3200) = (paZ bx : ℝ) / (maZ bx : ℝ) := by
      unfold paZ maZ; push_cast; field_simp [ne_of_gt hma_pos]
    have hM : ((paZ bx : ℝ) * (M_divMa bx : ℝ)) = (S_glob bx : ℝ) * ((paZ bx : ℝ) / (maZ bx : ℝ)) := by
      unfold M_divMa S_glob; push_cast; field_simp [ne_of_gt hma_pos]
    rw [hrat] at hpt
    have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr hpt)
    push_cast; rw [mul_assoc (-(lv : ℝ)) (paZ bx : ℝ) _, hM]; linarith only [hnn]
  rw [if_neg h48, if_pos hi]; dsimp only; rw [diagTriplesTable_getElem?, if_pos (by omega)]
  set w := ineqId - 47
  have hlt0 : (vTriple true true false (6 - w, w, 0, 0, 0)).1 < 512 := Nat.lt_trans (vTriple _ _ _ _).2 (by decide)
  have hlt1 : (vTriple true true true (6 - w, w, 0, 0, 0)).1 < 512 := Nat.lt_trans (vTriple _ _ _ _).2 (by decide)
  dsimp only [computeDiagTriple]
  refine ⟨treeAdd_isDepth (treeAdd_isDepth ht _ _) _ _, ?_⟩
  rw [treeEval_treeAdd (treeAdd_isDepth ht _ _) hlt0, treeEval_treeAdd ht hlt1, xFullNat_fin, xFullNat_fin]
  have hpt := (ineq_pt_ratios hA hb (w := w) (by omega)).2.2.2
  have hrat : (1 + (bx.b : ℝ) / 3200) / (1 - (bx.b : ℝ) / 3200) = (pbZ bx : ℝ) / (mbZ bx : ℝ) := by
    unfold pbZ mbZ; push_cast; field_simp [ne_of_gt hmb_pos]
  have hM : ((pbZ bx : ℝ) * (M_divMb bx : ℝ)) = (S_glob bx : ℝ) * ((pbZ bx : ℝ) / (mbZ bx : ℝ)) := by
    unfold M_divMb S_glob; push_cast; field_simp [ne_of_gt hmb_pos]
  rw [hrat] at hpt
  have hnn := mul_nonneg (mul_nonneg hlvR (le_of_lt hS_pos)) (sub_nonneg.mpr hpt)
  push_cast; rw [mul_assoc (lv : ℝ) (pbZ bx : ℝ) _, hM]; linarith only [hnn]

/-- **MASTER SOUNDNESS THEOREM FOR ALL 38 PHASE-2 BOXES**:
If `checkBoxCert375 bx cert = true` on a box `bx` satisfying `a ≤ b`, `3b ≤ 3200`, `c ≤ d ≤ b`,
then **NO** `((7, 26, 2))_2` quantum code `P` lies in `bx`! -/
theorem boxCert375_sound (bx : Box3200) (cert : BoxCert375)
    (hab : bx.a ≤ bx.b) (hb : 3 * bx.b ≤ 3200) (_hcd : bx.c ≤ bx.d) (_hdb : bx.d ≤ bx.b)
    (hchk : checkBoxCert375 bx cert = true) :
    ∀ P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ, ¬ CodeInBox bx P := by
  intro P0 hCode
  obtain ⟨P, hA⟩ := exists_aligned_code_in_box hCode
  unfold checkBoxCert375 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hnu0_pos, hnuDir_ok⟩, hnuEq7_ok⟩, hlam_ok⟩, hblks_ok⟩, hbound_lt⟩ := hchk
  have hpa_pos : (0 : ℝ) < (paZ bx : ℝ) := by unfold paZ; push_cast; positivity
  have hpb_pos : (0 : ℝ) < (pbZ bx : ℝ) := by unfold pbZ; push_cast; positivity
  have hmb_pos : (0 : ℝ) < (mbZ bx : ℝ) := by
    have : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    unfold mbZ; push_cast; linarith only [this]
  have hma_pos : (0 : ℝ) < (maZ bx : ℝ) := by
    have h1 : (3 * bx.b : ℝ) ≤ 3200 := by exact_mod_cast hb
    have h2 : (bx.a : ℝ) ≤ (bx.b : ℝ) := by exact_mod_cast hab
    unfold maZ; push_cast; linarith only [h1, h2]
  -- 1) Block accumulator invariant across `cert.blks`
  have hba0 : BlkAccValid bx P emptyBlkAcc := by
    unfold BlkAccValid emptyBlkAcc
    refine ⟨treeZero_isDepth 6, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 8, by simp [treeEval_treeZero],
      treeZero_isDepth 9, by simp [treeEval_treeZero]⟩
  have hba : BlkAccValid bx P (cert.blks.foldl stepBlkAcc emptyBlkAcc) := by
    have hfold : ∀ (l : List BlockCert375) (a : BlkAcc375),
        BlkAccValid bx P a → l.all checkBlkValid = true → BlkAccValid bx P (l.foldl stepBlkAcc a) := by
      intro l; induction l with
      | nil => intro a ha _; exact ha
      | cons hd tl ih =>
          intro a ha hall
          simp only [List.all_cons, Bool.and_eq_true] at hall
          exact ih _ (stepBlkAcc_preserves hA hab hb ha hall.1) hall.2
    exact hfold cert.blks emptyBlkAcc hba0 hblks_ok
  set ba := cert.blks.foldl stepBlkAcc emptyBlkAcc
  rcases hba with ⟨hu56d, hu56, hb0d, hb0, hb1d, hb1, hb2d, hb2, hb3d, hb3,
    hy0d, hy0, hy1d, hy1, hy2d, hy2, hy3d, hy3, hpp0d, hpp0, hpp1d, hpp1,
    hqt0d, hqt0, hqt1d, hqt1, hqt2d, hqt2, hqt3d, hqt3, hq30d, hq30, hq31d, hq31, hxyd, hxy⟩
  -- 2) Evaluate each of the 10 trees in `evalCertTree bx cert`!
  -- t1a: B7_TERW (≥ 0)
  have h1a := pushX7Tree_sound P hu56d
  have ht1a_d : (treeScale (M_b7 bx) (pushX7Tree ba.u56)).IsDepth 9 := treeScale_isDepth h1a.1 _
  have ht1a_nn : 0 ≤ treeEval 9 (treeScale (M_b7 bx) (pushX7Tree ba.u56)) (xFullNat P) := by
    rw [treeEval_treeScale h1a.1, h1a.2]
    have hM : (0 : ℝ) ≤ (M_b7 bx : ℝ) := by unfold M_b7; push_cast; positivity
    exact mul_nonneg hM (mul_nonneg (by norm_num) hu56)
  -- t1b: eq7 (= 0)
  have hu56_eq : (cert.nuEq7.foldl (fun t p => treeAddSparse 6 p.val (eq7Table56.getD p.col []) t) (treeZero 6)).IsDepth 6 ∧
      treeEval 6 (cert.nuEq7.foldl (fun t p => treeAddSparse 6 p.val (eq7Table56.getD p.col []) t) (treeZero 6)) (canonMoment7Nat P) = 0 := by
    have hfold : ∀ (l : List SpTerm) (t : VecTree), t.IsDepth 6 → treeEval 6 t (canonMoment7Nat P) = 0 →
        l.all (fun p => decide (p.col < 23)) = true →
        (l.foldl (fun a p => treeAddSparse 6 p.val (eq7Table56.getD p.col []) a) t).IsDepth 6 ∧
        treeEval 6 (l.foldl (fun a p => treeAddSparse 6 p.val (eq7Table56.getD p.col []) a) t) (canonMoment7Nat P) = 0 := by
      intro l; induction l with
      | nil => intro t ht h0 _; exact ⟨ht, h0⟩
      | cons hd tl ih =>
          intro t ht h0 hall; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
          refine ih _ (treeAddSparse_isDepth _ _ ht) ?_ hall.2
          rw [treeEval_treeAddSparse _ _ ht (table_getD_bounds eq7Table56_bounds hd.col), h0]
          have he := evalSparse_eq7Table56 hA ⟨hd.col, hall.1⟩; dsimp only at he; rw [he]; ring
    exact hfold cert.nuEq7 (treeZero 6) (treeZero_isDepth 6) (treeEval_treeZero 6 _) hnuEq7_ok
  have h1b := pushX7Tree_sound P hu56_eq.1
  have ht1b_d : (treeScale (M_eq7 bx) (pushX7Tree _)).IsDepth 9 := treeScale_isDepth h1b.1 _
  have ht1b_z : treeEval 9 (treeScale (M_eq7 bx) (pushX7Tree (cert.nuEq7.foldl (fun t p => treeAddSparse 6 p.val (eq7Table56.getD p.col []) t) (treeZero 6)))) (xFullNat P) = 0 := by
    rw [treeEval_treeScale h1b.1, h1b.2, hu56_eq.2]; ring
  -- t2a: BREST_TERW6 (≥ 0)
  have hbr0 := pushBrestAll6_sound bx P false false hb0d (treeZero_isDepth 6)
  have hbr1 := pushBrestAll6_sound bx P false true hb1d hbr0.1
  have hbr2 := pushBrestAll6_sound bx P true false hb2d hbr1.1
  have hbr3 := pushBrestAll6_sound bx P true true hb3d hbr2.1
  have h2a := pushXTrestTree_sound P hbr3.1
  have ht2a_d : (treeScale (M_brest bx) (pushXTrestTree _)).IsDepth 9 := treeScale_isDepth h2a.1 _
  have ht2a_nn : 0 ≤ treeEval 9 (treeScale (M_brest bx) (pushXTrestTree
      (pushBrestAll6 (pdZ bx) true true ba.uBrest3 (pushBrestAll6 (pdZ bx) true false ba.uBrest2
        (pushBrestAll6 (pdZ bx) false true ba.uBrest1 (pushBrestAll6 (pdZ bx) false false ba.uBrest0 (treeZero 6))))))) (xFullNat P) := by
    rw [treeEval_treeScale h2a.1, h2a.2, hbr3.2, hbr2.2, hbr1.2, hbr0.2, treeEval_treeZero, zero_add]
    have hM : (0 : ℝ) ≤ (M_brest bx : ℝ) := by unfold M_brest; push_cast; positivity
    exact mul_nonneg hM (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by positivity) hb0) (mul_nonneg (by positivity) hb1))
      (mul_nonneg (by positivity) hb2)) (mul_nonneg (by positivity) hb3)))
  -- t2b + t3b: trace equalities!
  have hu39_trR_d : (treeAddSparse 6 cert.nuTrRest_3 (rt6Table39.getD 1 [])
      (treeAddSparse 6 cert.nuTrRest_2 (rt6Table39.getD 0 []) (treeZero 6))).IsDepth 6 :=
    treeAddSparse_isDepth _ _ (treeAddSparse_isDepth _ _ (treeZero_isDepth 6))
  have h2b := pushXTrestTree_sound P hu39_trR_d
  have ht2b_d : (treeScale (M_trRest bx) (pushXTrestTree _)).IsDepth 9 := treeScale_isDepth h2b.1 _
  have hu39_tr1_d : (treeAddSparse 6 cert.nuTrT1_3 (rt6Table39.getD 1 [])
      (treeAddSparse 6 cert.nuTrT1_2 (rt6Table39.getD 0 []) (treeZero 6))).IsDepth 6 :=
    treeAddSparse_isDepth _ _ (treeAddSparse_isDepth _ _ (treeZero_isDepth 6))
  have h3b := pushXT1Tree_sound P hu39_tr1_d (treeZero_isDepth 9)
  have ht3b_d : (treeScale (M_trT1 bx) (pushXT1Tree _ (treeZero 9))).IsDepth 9 := treeScale_isDepth h3b.1 _
  -- t3a: TERW_P0/P1/Pp (≥ 0)
  have hpp0s := pushPpAll6_sound P false hpp0d (treeZero_isDepth 6)
  have hpp1s := pushPpAll6_sound P true hpp1d hpp0s.1
  have hy0s := pushYAll6_sound P false false hy0d (treeZero_isDepth 9)
  have hy1s := pushYAll6_sound P false true hy1d hy0s.1
  have hy2s := pushYAll6_sound P true false hy2d hy1s.1
  have hy3s := pushYAll6_sound P true true hy3d hy2s.1
  have h3a := pushXT1Tree_sound P hpp1s.1 hy3s.1
  have ht3a_d : (treeScale (M_base6 bx) _).IsDepth 9 := treeScale_isDepth h3a.1 _
  have ht3a_nn : 0 ≤ treeEval 9 (treeScale (M_base6 bx) (pushXT1Tree
      (pushPpAll6 true ba.uPp1 (pushPpAll6 false ba.uPp0 (treeZero 6)))
      (pushYAll6 true true ba.uY3 (pushYAll6 true false ba.uY2
        (pushYAll6 false true ba.uY1 (pushYAll6 false false ba.uY0 (treeZero 9))))))) (xFullNat P) := by
    rw [treeEval_treeScale h3a.1, h3a.2, hy3s.2, hy2s.2, hy1s.2, hy0s.2, treeEval_treeZero, zero_add,
      hpp1s.2, hpp0s.2, treeEval_treeZero, zero_add]
    have hM : (0 : ℝ) ≤ (M_base6 bx : ℝ) := by unfold M_base6; push_cast; positivity
    exact mul_nonneg hM (add_nonneg (add_nonneg (add_nonneg (add_nonneg hy0 hy1) hy2) hy3) (add_nonneg hpp0 hpp1))
  -- t4: TERW_QT (≥ 0)
  have hq0s := pushQtAll6_sound hb hab P 0 hqt0d (treeZero_isDepth 9)
  have hq1s := pushQtAll6_sound hb hab P 1 hqt1d hq0s.1
  have hq2s := pushQtAll6_sound hb hab P 2 hqt2d hq1s.1
  have hq3s := pushQtAll6_sound hb hab P 3 hqt3d hq2s.1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl] at hq0s hq1s hq2s hq3s
  have ht4_d : (treeScale (M_qt bx) (pushQtAll6 bx 3 ba.uQt3 (pushQtAll6 bx 2 ba.uQt2
      (pushQtAll6 bx 1 ba.uQt1 (pushQtAll6 bx 0 ba.uQt0 (treeZero 9)))))).IsDepth 9 := treeScale_isDepth hq3s.1 _
  have ht4_nn : 0 ≤ treeEval 9 (treeScale (M_qt bx) (pushQtAll6 bx 3 ba.uQt3 (pushQtAll6 bx 2 ba.uQt2
      (pushQtAll6 bx 1 ba.uQt1 (pushQtAll6 bx 0 ba.uQt0 (treeZero 9)))))) (xFullNat P) := by
    rw [treeEval_treeScale hq3s.1, hq3s.2, hq2s.2, hq1s.2, hq0s.2, treeEval_treeZero, zero_add]
    have hM : (0 : ℝ) ≤ (M_qt bx : ℝ) := by unfold M_qt; push_cast; positivity
    have hfac : (0 : ℝ) ≤ 13 * (paZ bx : ℝ) * (mbZ bx : ℝ) * (pbZ bx : ℝ) * (maZ bx : ℝ) := by positivity
    exact mul_nonneg hM (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hfac hqt0) (mul_nonneg hfac hqt1))
      (mul_nonneg hfac hqt2)) (mul_nonneg hfac hqt3))
  -- t5: TERW_QtQtQt (≥ 0)
  have hq30s := pushQt3All6_sound hb hab P false hq30d (treeZero_isDepth 9)
  have hq31s := pushQt3All6_sound hb hab P true hq31d hq30s.1
  have ht5_d : (treeScale (M_qt3 bx) _).IsDepth 9 := treeScale_isDepth hq31s.1 _
  have ht5_nn : 0 ≤ treeEval 9 (treeScale (M_qt3 bx) (pushQt3All6 bx true ba.uQt3_1
      (pushQt3All6 bx false ba.uQt3_0 (treeZero 9)))) (xFullNat P) := by
    rw [treeEval_treeScale hq31s.1, hq31s.2, hq30s.2, treeEval_treeZero, zero_add]
    have hM : (0 : ℝ) ≤ (M_qt3 bx : ℝ) := by unfold M_qt3; push_cast; positivity
    have hfac : (0 : ℝ) ≤ 13 * (pbZ bx : ℝ) ^ 3 * (maZ bx : ℝ) ^ 3 := by positivity
    exact mul_nonneg hM (add_nonneg (mul_nonneg hfac hq30) (mul_nonneg hfac hq31))
  -- t6: TERW_XY (≥ 0)
  have ht6_d : (treeScale (M_xy bx) ba.tXY).IsDepth 9 := treeScale_isDepth hxyd _
  have ht6_nn : 0 ≤ treeEval 9 (treeScale (M_xy bx) ba.tXY) (xFullNat P) := by
    rw [treeEval_treeScale hxyd]
    have hM : (0 : ℝ) ≤ (M_xy bx : ℝ) := by unfold M_xy; push_cast; positivity
    exact mul_nonneg hM hxy
  -- t7: Direct equalities (= 676 * nu0 * S_glob bx)
  have ht7_raw : (cert.nuDir.foldl (fun t p => treeAddSparse 9 p.val (eqDirTable.getD p.col []) t)
      (treeAddSparse 9 cert.nu0 (eqDirTable.getD 0 []) (treeZero 9))).IsDepth 9 ∧
      treeEval 9 (cert.nuDir.foldl (fun t p => treeAddSparse 9 p.val (eqDirTable.getD p.col []) t)
        (treeAddSparse 9 cert.nu0 (eqDirTable.getD 0 []) (treeZero 9))) (xFullNat P) =
      (cert.nu0 : ℝ) * (676 * 6656) := by
    have h0_d : (treeAddSparse 9 cert.nu0 (eqDirTable.getD 0 []) (treeZero 9)).IsDepth 9 :=
      treeAddSparse_isDepth _ _ (treeZero_isDepth 9)
    have h0_ev : treeEval 9 (treeAddSparse 9 cert.nu0 (eqDirTable.getD 0 []) (treeZero 9)) (xFullNat P) =
        (cert.nu0 : ℝ) * (676 * 6656) := by
      rw [treeEval_treeAddSparse _ _ (treeZero_isDepth 9) (table_getD_bounds eqDirTable_bounds 0),
        treeEval_treeZero, zero_add]
      have he0 : evalSparse (eqDirTable.getD 0 []) (xFullNat P) = 676 * 6656 := by
        simpa using evalSparse_eqDirTable hA 0
      rw [he0]
    have hfold : ∀ (l : List SpTerm) (t : VecTree), t.IsDepth 9 →
        l.all (fun p => decide (0 < p.col ∧ p.col < 55)) = true →
        (l.foldl (fun a p => treeAddSparse 9 p.val (eqDirTable.getD p.col []) a) t).IsDepth 9 ∧
        treeEval 9 (l.foldl (fun a p => treeAddSparse 9 p.val (eqDirTable.getD p.col []) a) t) (xFullNat P) =
          treeEval 9 t (xFullNat P) := by
      intro l; induction l with
      | nil => intro t ht _; exact ⟨ht, rfl⟩
      | cons hd tl ih =>
          intro t ht hall; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
          obtain ⟨hd', he'⟩ := ih _ (treeAddSparse_isDepth _ _ ht) hall.2
          refine ⟨hd', ?_⟩
          simp only [List.foldl_cons]
          rw [he', treeEval_treeAddSparse _ _ ht (table_getD_bounds eqDirTable_bounds hd.col)]
          have he := evalSparse_eqDirTable hA ⟨hd.col, hall.1.2⟩
          dsimp only at he; rw [he, if_neg (by omega)]; ring
    obtain ⟨hd, he⟩ := hfold cert.nuDir _ h0_d hnuDir_ok
    exact ⟨hd, he.trans h0_ev⟩
  have ht7_d : (treeScale (M_eqDir bx) _).IsDepth 9 := treeScale_isDepth ht7_raw.1 _
  have ht7_ev : treeEval 9 (treeScale (M_eqDir bx) (cert.nuDir.foldl (fun t p => treeAddSparse 9 p.val (eqDirTable.getD p.col []) t)
      (treeAddSparse 9 cert.nu0 (eqDirTable.getD 0 []) (treeZero 9)))) (xFullNat P) =
      676 * (cert.nu0 : ℝ) * (S_glob bx : ℝ) := by
    rw [treeEval_treeScale ht7_raw.1, ht7_raw.2]
    unfold M_eqDir S_glob D_const; push_cast; ring
  -- t8: Inequalities (≥ 0) + trace-eq AI/AZ/unit subtractions (cancels t2b + t3b to 0!)
  have ht8_0 : (cert.lam.foldl (fun t p => addIneqTerm bx p.col p.val t) (treeZero 9)).IsDepth 9 ∧
      0 ≤ treeEval 9 (cert.lam.foldl (fun t p => addIneqTerm bx p.col p.val t) (treeZero 9)) (xFullNat P) := by
    have hfold : ∀ (l : List SpTerm) (t : VecTree), t.IsDepth 9 → 0 ≤ treeEval 9 t (xFullNat P) →
        l.all (fun p => decide (p.col < 54 ∧ 0 ≤ p.val)) = true →
        (l.foldl (fun a p => addIneqTerm bx p.col p.val a) t).IsDepth 9 ∧
        0 ≤ treeEval 9 (l.foldl (fun a p => addIneqTerm bx p.col p.val a) t) (xFullNat P) := by
      intro l; induction l with
      | nil => intro t ht hnn _; exact ⟨ht, hnn⟩
      | cons hd tl ih =>
          intro t ht hnn hall; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
          have hstep := addIneqTerm_sound hA hab hb hall.1.1 hall.1.2 ht
          exact ih _ hstep.1 (le_trans hnn hstep.2) hall.2
    exact hfold cert.lam (treeZero 9) (treeZero_isDepth 9) (by simp [treeEval_treeZero]) hlam_ok
  set t8_0 := cert.lam.foldl (fun t p => addIneqTerm bx p.col p.val t) (treeZero 9)
  have ht8_1d : (treeAddSparse 9 (-4 * cert.nuTrT1_2 * M_208 bx) (azTable.getD 0 []) t8_0).IsDepth 9 := treeAddSparse_isDepth _ _ ht8_0.1
  have ht8_2s := addUnitScaled_sound hA (-4 * 676 * cert.nuTrT1_2 * M_unit bx) ht8_1d
  have ht8_3d : (treeAddSparse 9 (-3 * cert.nuTrT1_3 * M_trT1AZ0 bx) (azTable.getD 0 []) _).IsDepth 9 := treeAddSparse_isDepth _ _ ht8_2s.1
  have ht8_4s := addUnitScaled_sound hA (-52 * cert.nuTrT1_3 * M_unit bx) ht8_3d
  have ht8_5d : (treeAddSparse 9 (-4 * cert.nuTrRest_2 * M_trRestAI1 bx) (aiTable.getD 1 []) _).IsDepth 9 := treeAddSparse_isDepth _ _ ht8_4s.1
  have ht8_6s := addUnitScaled_sound hA (-4 * 676 * cert.nuTrRest_2 * M_unit bx) ht8_5d
  have ht8_7d : (treeAddSparse 9 (-cert.nuTrRest_3 * M_trRest3AI1 bx) (aiTable.getD 1 []) _).IsDepth 9 := treeAddSparse_isDepth _ _ ht8_6s.1
  have ht8_8s := addUnitScaled_sound hA (-52 * cert.nuTrRest_3 * M_unit bx) ht8_7d
  -- Show `(t2b + t3b) + (t8 - t8_0) = 0` from `eq_exact_TrT1` & `eq_exact_TrTrest`!
  have htr_cancel :
      treeEval 9 (treeScale (M_trRest bx) (pushXTrestTree (treeAddSparse 6 cert.nuTrRest_3 (rt6Table39.getD 1 [])
        (treeAddSparse 6 cert.nuTrRest_2 (rt6Table39.getD 0 []) (treeZero 6))))) (xFullNat P) +
      treeEval 9 (treeScale (M_trT1 bx) (pushXT1Tree (treeAddSparse 6 cert.nuTrT1_3 (rt6Table39.getD 1 [])
        (treeAddSparse 6 cert.nuTrT1_2 (rt6Table39.getD 0 []) (treeZero 6))) (treeZero 9))) (xFullNat P) +
      treeEval 9 (addUnitScaled (-52 * cert.nuTrRest_3 * M_unit bx)
        (treeAddSparse 9 (-cert.nuTrRest_3 * M_trRest3AI1 bx) (aiTable.getD 1 [])
          (addUnitScaled (-4 * 676 * cert.nuTrRest_2 * M_unit bx)
            (treeAddSparse 9 (-4 * cert.nuTrRest_2 * M_trRestAI1 bx) (aiTable.getD 1 [])
              (addUnitScaled (-52 * cert.nuTrT1_3 * M_unit bx)
                (treeAddSparse 9 (-3 * cert.nuTrT1_3 * M_trT1AZ0 bx) (azTable.getD 0 [])
                  (addUnitScaled (-4 * 676 * cert.nuTrT1_2 * M_unit bx)
                    (treeAddSparse 9 (-4 * cert.nuTrT1_2 * M_208 bx) (azTable.getD 0 []) t8_0)))))))) (xFullNat P) =
      treeEval 9 t8_0 (xFullNat P) := by
    rw [treeEval_treeScale h2b.1, h2b.2,
      treeEval_treeAddSparse _ _ (treeAddSparse_isDepth _ _ (treeZero_isDepth 6)) (table_getD_bounds rt6Table39_bounds 1),
      treeEval_treeAddSparse _ _ (treeZero_isDepth 6) (table_getD_bounds rt6Table39_bounds 0),
      treeEval_treeZero, zero_add,
      treeEval_treeScale h3b.1, h3b.2, treeEval_treeZero, zero_add,
      treeEval_treeAddSparse _ _ (treeAddSparse_isDepth _ _ (treeZero_isDepth 6)) (table_getD_bounds rt6Table39_bounds 1),
      treeEval_treeAddSparse _ _ (treeZero_isDepth 6) (table_getD_bounds rt6Table39_bounds 0),
      treeEval_treeZero, zero_add,
      ht8_8s.2, treeEval_treeAddSparse _ _ ht8_6s.1 (table_getD_bounds aiTable_bounds 1),
      ht8_6s.2, treeEval_treeAddSparse _ _ ht8_4s.1 (table_getD_bounds aiTable_bounds 1),
      ht8_4s.2, treeEval_treeAddSparse _ _ ht8_2s.1 (table_getD_bounds azTable_bounds 0),
      ht8_2s.2, treeEval_treeAddSparse _ _ ht8_0.1 (table_getD_bounds azTable_bounds 0)]
    have hrtR0 : evalSparse (rt6Table39.getD 0 []) (y39Nat fun m => (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) = _ :=
      evalSparse_rt6Table39 0 (fun m => (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m))
    have hrtR1 : evalSparse (rt6Table39.getD 1 []) (y39Nat fun m => (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m)) = _ :=
      evalSparse_rt6Table39 1 (fun m => (1 / 6 : ℝ) * ∑ j : Fin 6, normMoment (scaledPartialTrace j.succ P) (s3Tuple6 m))
    have hrt10 : evalSparse (rt6Table39.getD 0 []) (y39Nat fun m => normMoment (T1 P) (s3Tuple6 m)) = _ :=
      evalSparse_rt6Table39 0 (fun m => normMoment (T1 P) (s3Tuple6 m))
    have hrt11 : evalSparse (rt6Table39.getD 1 []) (y39Nat fun m => normMoment (T1 P) (s3Tuple6 m)) = _ :=
      evalSparse_rt6Table39 1 (fun m => normMoment (T1 P) (s3Tuple6 m))
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at hrtR0 hrtR1 hrt10 hrt11
    rw [hrtR0, hrtR1, hrt10, hrt11]
    have haz0 : evalSparse (azTable.getD 0 []) (xFullNat P) = 208 * weightAZ P 0 := evalSparse_azTable hA 0
    have hai1 : evalSparse (aiTable.getD 1 []) (xFullNat P) = 208 * weightAI P 1 := evalSparse_aiTable hA 1
    rw [haz0, hai1]
    have heqT1 := eq_exact_TrT1 hA
    have heqTr := eq_exact_TrTrest hA
    have hAI0 : weightAI P 0 / 676 = 1 := by rw [weightAI_zero hA]; norm_num
    simp_rw [normMoment_T1_eq_xT1Map P, avg_normMoment_Trest_eq_xTrestMap P]
    rw [hAI0] at heqT1 heqTr
    have hS1 : (M_trT1 bx : ℝ) * 4096 = (S_glob bx : ℝ) := by unfold M_trT1 S_glob D_const; push_cast; ring
    have hSR : (M_trRest bx : ℝ) * 6 * 4096 = (S_glob bx : ℝ) := by unfold M_trRest S_glob D_const; push_cast; ring
    have hSu : (M_unit bx : ℝ) * 140608 = (S_glob bx : ℝ) := by unfold M_unit S_glob D_const; push_cast; ring
    have hS208 : (M_208 bx : ℝ) * 208 = (S_glob bx : ℝ) := by unfold M_208 S_glob D_const; push_cast; ring
    have hSaz3 : (M_trT1AZ0 bx : ℝ) * 208 * 3 = (S_glob bx : ℝ) * (6 / 26) := by unfold M_trT1AZ0 S_glob D_const; push_cast; ring
    have hSai2 : (M_trRestAI1 bx : ℝ) * 208 * 4 = (S_glob bx : ℝ) * (4 / 6) := by unfold M_trRestAI1 S_glob D_const; push_cast; ring
    have hSai3 : (M_trRest3AI1 bx : ℝ) * 208 = (S_glob bx : ℝ) * (6 / (6 * 26)) := by unfold M_trRest3AI1 S_glob D_const; push_cast; ring
    -- Generalize the 4 sums and let `linear_combination` close!
    generalize (∑ m : Fin 39, (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m), (polyCoeffRe rSWQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) * ∑ col : Fin 375, (xT1MapCoeff m col : ℝ) * xFull P col) = S12 at heqT1 ⊢
    generalize (∑ m : Fin 39, (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m), (polyCoeffRe rCYQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) * ∑ col : Fin 375, (xT1MapCoeff m col : ℝ) * xFull P col) = S13 at heqT1 ⊢
    generalize (∑ m : Fin 39, (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m), (polyCoeffRe rSWQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) * ∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col) = SR2 at heqTr ⊢
    generalize (∑ m : Fin 39, (∑ t ∈ allEven6.filter (fun t => canonize5 t = s3Tuple6 m), (polyCoeffRe rCYQ (fun _ : Fin 6 => (0 : Fin 5)) t : ℝ)) * ∑ col : Fin 375, (xTrestMapCoeff m col : ℝ) * xFull P col) = SR3 at heqTr ⊢
    push_cast
    linear_combination
      (cert.nuTrT1_2 : ℝ) * (S_glob bx : ℝ) * heqT1.1 +
      (cert.nuTrT1_3 : ℝ) * (S_glob bx : ℝ) * heqT1.2 +
      (cert.nuTrRest_2 : ℝ) * (S_glob bx : ℝ) * heqTr.1 +
      (cert.nuTrRest_3 : ℝ) * (S_glob bx : ℝ) * heqTr.2 +
      (cert.nuTrT1_2 : ℝ) * S12 * hS1 + (cert.nuTrT1_3 : ℝ) * S13 * hS1 +
      (cert.nuTrRest_2 : ℝ) * SR2 * hSR + (cert.nuTrRest_3 : ℝ) * SR3 * hSR -
      (4 * 676 * (cert.nuTrT1_2 : ℝ) + 52 * (cert.nuTrT1_3 : ℝ) +
       4 * 676 * (cert.nuTrRest_2 : ℝ) + 52 * (cert.nuTrRest_3 : ℝ)) * hSu -
      4 * (cert.nuTrT1_2 : ℝ) * weightAZ P 0 * hS208 -
      (cert.nuTrT1_3 : ℝ) * weightAZ P 0 * hSaz3 -
      (cert.nuTrRest_2 : ℝ) * weightAI P 1 * hSai2 -
      (cert.nuTrRest_3 : ℝ) * weightAI P 1 * hSai3
  -- 3) Combine all 10 depth-9 trees and derive contradiction!
  have hfinal_d : (evalCertTree bx cert).IsDepth 9 :=
    treeZipAdd_isDepth ht1a_d (treeZipAdd_isDepth ht1b_d (treeZipAdd_isDepth ht2a_d
      (treeZipAdd_isDepth ht2b_d (treeZipAdd_isDepth ht3a_d (treeZipAdd_isDepth ht3b_d
        (treeZipAdd_isDepth ht4_d (treeZipAdd_isDepth ht5_d (treeZipAdd_isDepth ht6_d
          (treeZipAdd_isDepth ht7_d ht8_8s.1)))))))))
  have hfinal_ge : 676 * (cert.nu0 : ℝ) * (S_glob bx : ℝ) ≤ treeEval 9 (evalCertTree bx cert) (xFullNat P) := by
    unfold evalCertTree
    rw [treeEval_treeZipAdd ht1a_d, treeEval_treeZipAdd ht1b_d, treeEval_treeZipAdd ht2a_d,
      treeEval_treeZipAdd ht2b_d, treeEval_treeZipAdd ht3a_d, treeEval_treeZipAdd ht3b_d,
      treeEval_treeZipAdd ht4_d, treeEval_treeZipAdd ht5_d, treeEval_treeZipAdd ht6_d,
      treeEval_treeZipAdd ht7_d ht8_8s.1]
    · linarith only [ht1a_nn, ht1b_z, ht2a_nn, ht3a_nn, ht4_nn, ht5_nn, ht6_nn, ht7_ev, ht8_0.2, htr_cancel]
    · exact treeZipAdd_isDepth ht7_d ht8_8s.1
    · exact treeZipAdd_isDepth ht6_d (treeZipAdd_isDepth ht7_d ht8_8s.1)
    · exact treeZipAdd_isDepth ht5_d (treeZipAdd_isDepth ht6_d (treeZipAdd_isDepth ht7_d ht8_8s.1))
    · exact treeZipAdd_isDepth ht4_d (treeZipAdd_isDepth ht5_d (treeZipAdd_isDepth ht6_d (treeZipAdd_isDepth ht7_d ht8_8s.1)))
    · exact treeZipAdd_isDepth ht3b_d (treeZipAdd_isDepth ht4_d (treeZipAdd_isDepth ht5_d (treeZipAdd_isDepth ht6_d (treeZipAdd_isDepth ht7_d ht8_8s.1))))
    · exact treeZipAdd_isDepth ht3a_d (treeZipAdd_isDepth ht3b_d (treeZipAdd_isDepth ht4_d (treeZipAdd_isDepth ht5_d (treeZipAdd_isDepth ht6_d (treeZipAdd_isDepth ht7_d ht8_8s.1)))))
    · exact treeZipAdd_isDepth ht2b_d (treeZipAdd_isDepth ht3a_d (treeZipAdd_isDepth ht3b_d (treeZipAdd_isDepth ht4_d (treeZipAdd_isDepth ht5_d (treeZipAdd_isDepth ht6_d (treeZipAdd_isDepth ht7_d ht8_8s.1))))))
    · exact treeZipAdd_isDepth ht2a_d (treeZipAdd_isDepth ht2b_d (treeZipAdd_isDepth ht3a_d (treeZipAdd_isDepth ht3b_d (treeZipAdd_isDepth ht4_d (treeZipAdd_isDepth ht5_d (treeZipAdd_isDepth ht6_d (treeZipAdd_isDepth ht7_d ht8_8s.1)))))))
    · exact treeZipAdd_isDepth ht1b_d (treeZipAdd_isDepth ht2a_d (treeZipAdd_isDepth ht2b_d (treeZipAdd_isDepth ht3a_d (treeZipAdd_isDepth ht3b_d (treeZipAdd_isDepth ht4_d (treeZipAdd_isDepth ht5_d (treeZipAdd_isDepth ht6_d (treeZipAdd_isDepth ht7_d ht8_8s.1))))))))
  have hx_bound : ∀ k < 2 ^ 9, |xFullNat P k| ≤ (12000000 : ℝ) := fun k _ => by
    unfold xFullNat
    split_ifs with hk
    · exact abs_xFull_le hA hb ⟨k, hk⟩
    · norm_num
  have hfinal_le : treeEval 9 (evalCertTree bx cert) (xFullNat P) ≤
      (12000000 : ℝ) * (treeL1 (evalCertTree bx cert) : ℝ) :=
    le_trans (le_abs_self _) (abs_treeEval_le hfinal_d (by norm_num) hx_bound)
  have hlt_real : (12000000 : ℝ) * (treeL1 (evalCertTree bx cert) : ℝ) < 676 * (cert.nu0 : ℝ) * (S_glob bx : ℝ) := by
    exact_mod_cast hbound_lt
  linarith only [hfinal_ge, hfinal_le, hlt_real]

end OqpA49
