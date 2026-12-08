import OqpA49.WeightEnumerators

/-!
# 56 Canonical 3-Copy Moments and Exact Lifted Knill–Laflamme Equalities

Establishes from first principles for any `IsQuantumCode 7 K P` (`K > 0`):
* The 56 canonical 7-qubit 3-copy moments `canonMoment7 P : Fin 56 → ℝ` indexed in the exact order
  of `verify_k26_certs_independent.py`;
* Exact `S_3`-invariance of `normMoment P (n0, n1, n2, n3, n4)` in `(n1, n2, n3)` for even `n4`;
* Exact `S_n` orbit-averaging formula `card {f : Fin n → Fin 5 | funCounts f = t} = multinom5 t`;
* Exact links:
  - `canonMoment7 P (toC7 (7,0,0,0,0)) = K^3` (`trace_K3`),
  - `weightA P w = (C(7, w) / K) * canonMoment7 P (toC7 (7 - w, 0, 0, w, 0))`,
  - all 5 pure zero-moment equalities for `IsPureQuantumCode 7 K P`,
  - all 20 lifted idempotency & weight-1 Knill–Laflamme equalities
    (`idem_w0..7`, `kl1_E1_w0..6_re`, `kl1_E2_w1..5_re`) directly from `P² = P` and `K(P E P) = c_E P`
    via exact site-factored Pauli expansion (`rSWQ`).
-/

namespace OqpA49

open scoped Matrix BigOperators

/-! ### 5-tuples, multinomials, and the 56 canonical 7-qubit indices -/

/-- 5-tuple of site counts `(n0, n1, n2, n3, n4)`. -/
abbrev Tuple5 := ℕ × ℕ × ℕ × ℕ × ℕ

def tuple5Sum (t : Tuple5) : ℕ :=
  t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2

def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  if a ≤ b then
    if b ≤ c then (a, b, c) else if a ≤ c then (a, c, b) else (c, a, b)
  else
    if a ≤ c then (b, a, c) else if b ≤ c then (b, c, a) else (c, b, a)

def canonize5 (t : Tuple5) : Tuple5 :=
  let s := sort3 t.2.1 t.2.2.1 t.2.2.2.1
  (t.1, s.1, s.2.1, s.2.2, t.2.2.2.2)

def multinom5 (t : Tuple5) : ℕ :=
  (tuple5Sum t).factorial /
    (t.1.factorial * t.2.1.factorial * t.2.2.1.factorial * t.2.2.2.1.factorial * t.2.2.2.2.factorial)

/-- Exact list of all 56 canonical 7-qubit tuples `(n0, n1, n2, n3, n4)` (`n4` even, `n1 ≤ n2 ≤ n3`)
in the exact order used by `verify_k26_certs_independent.py` and the JSON dual certificates. -/
def canonList7 : List Tuple5 :=
  [ (0,0,0,7,0), (0,0,1,6,0), (0,0,2,5,0), (0,0,3,4,0), (0,1,1,5,0), (0,1,2,4,0), (0,1,3,3,0), (0,2,2,3,0),
    (1,0,0,6,0), (1,0,1,5,0), (1,0,2,4,0), (1,0,3,3,0), (1,1,1,4,0), (1,1,2,3,0), (1,2,2,2,0),
    (2,0,0,5,0), (2,0,1,4,0), (2,0,2,3,0), (2,1,1,3,0), (2,1,2,2,0),
    (3,0,0,4,0), (3,0,1,3,0), (3,0,2,2,0), (3,1,1,2,0),
    (4,0,0,3,0), (4,0,1,2,0), (4,1,1,1,0),
    (5,0,0,2,0), (5,0,1,1,0),
    (6,0,0,1,0),
    (7,0,0,0,0),
    (0,0,0,5,2), (0,0,1,4,2), (0,0,2,3,2), (0,1,1,3,2), (0,1,2,2,2),
    (1,0,0,4,2), (1,0,1,3,2), (1,0,2,2,2), (1,1,1,2,2),
    (2,0,0,3,2), (2,0,1,2,2), (2,1,1,1,2),
    (3,0,0,2,2), (3,0,1,1,2),
    (4,0,0,1,2),
    (5,0,0,0,2),
    (0,0,0,3,4), (0,0,1,2,4), (0,1,1,1,4),
    (1,0,0,2,4), (1,0,1,1,4),
    (2,0,0,1,4),
    (3,0,0,0,4),
    (0,0,0,1,6),
    (1,0,0,0,6) ]

lemma canonList7_length : canonList7.length = 56 := by decide

/-- Canonical 7-qubit tuple for index `c : Fin 56`. -/
def canonTuple7 (c : Fin 56) : Tuple5 :=
  canonList7[c.1]'(by rw [canonList7_length]; exact c.2)

/-- Map any 7-qubit tuple (with even `n4`) to its canonical index in `Fin 56`. -/
def toC7 (t : Tuple5) : Fin 56 :=
  let ct := canonize5 t
  match canonList7.idxOf? ct with
  | some i => if h : i < 56 then ⟨i, h⟩ else 0
  | none => 0

lemma canonTuple7_toC7 {t : Tuple5} (hsum : tuple5Sum t = 7) (heven : t.2.2.2.2 % 2 = 0) :
    canonTuple7 (toC7 t) = canonize5 t := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [tuple5Sum] at hsum
  simp only [] at heven
  have hfin : ∀ (a0 a1 a2 a3 a4 : Fin 8),
      a0.1 + a1.1 + a2.1 + a3.1 + a4.1 = 7 → a4.1 % 2 = 0 →
      canonTuple7 (toC7 (a0.1, a1.1, a2.1, a3.1, a4.1)) =
        canonize5 (a0.1, a1.1, a2.1, a3.1, a4.1) := by decide
  exact hfin ⟨n0, by omega⟩ ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩ hsum heven

lemma toC7_canonTuple7 (c : Fin 56) : toC7 (canonTuple7 c) = c := by
  fin_cases c <;> decide

/-! ### `S_n` counting & orbit-averaging for `Fin n → Fin 5` -/

/-- Count how many sites `q : Fin n` take each value `0, 1, 2, 3, 4`. -/
def funCounts {n : ℕ} (f : Fin n → Fin 5) : Tuple5 :=
  ((Finset.univ.filter fun q => f q = 0).card,
   (Finset.univ.filter fun q => f q = 1).card,
   (Finset.univ.filter fun q => f q = 2).card,
   (Finset.univ.filter fun q => f q = 3).card,
   (Finset.univ.filter fun q => f q = 4).card)

lemma funCounts_comp_perm {n : ℕ} (f : Fin n → Fin 5) (π : Equiv.Perm (Fin n)) :
    funCounts (f ∘ π) = funCounts f := by
  have hcard : ∀ a : Fin 5,
      (Finset.univ.filter fun q : Fin n => f (π q) = a).card =
        (Finset.univ.filter fun q : Fin n => f q = a).card := fun a =>
    Finset.card_bij (fun q _ => π q)
      (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ _ _ h => π.injective h)
      (fun q hq => ⟨π.symm q, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hq).2⟩, π.apply_symm_apply q⟩)
  simp only [funCounts, Function.comp_apply, hcard]

lemma tuple5Sum_funCounts {n : ℕ} (f : Fin n → Fin 5) : tuple5Sum (funCounts f) = n := by
  have hpart : (∑ a : Fin 5, (Finset.univ.filter fun q : Fin n => f q = a).card) = n := by
    rw [← Finset.card_biUnion]
    · have hu : (Finset.univ.biUnion fun a : Fin 5 => Finset.univ.filter fun q : Fin n => f q = a) =
          Finset.univ := by ext q; simp
      rw [hu, Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      simp only [Function.onFun, Finset.disjoint_left]
      intro q hqa hqb
      exact hab ((Finset.mem_filter.mp hqa).2.symm.trans (Finset.mem_filter.mp hqb).2)
  simpa [tuple5Sum, funCounts, Fin.sum_univ_five] using hpart

/-- Two functions `f, g : Fin n → Fin 5` with equal `funCounts` differ by a permutation `π ∈ S_n`. -/
lemma exists_perm_of_funCounts_eq {n : ℕ} {f g : Fin n → Fin 5} (h : funCounts f = funCounts g) :
    ∃ π : Equiv.Perm (Fin n), f ∘ π = g := by
  have hfiber : ∀ a : Fin 5,
      Fintype.card {q : Fin n // g q = a} = Fintype.card {q : Fin n // f q = a} := by
    intro a
    simp only [Fintype.card_subtype]
    fin_cases a
    · exact congr_arg (fun t : Tuple5 => t.1) h.symm
    · exact congr_arg (fun t : Tuple5 => t.2.1) h.symm
    · exact congr_arg (fun t : Tuple5 => t.2.2.1) h.symm
    · exact congr_arg (fun t : Tuple5 => t.2.2.2.1) h.symm
    · exact congr_arg (fun t : Tuple5 => t.2.2.2.2) h.symm
  let eFiber : ∀ a : Fin 5, {q : Fin n // g q = a} ≃ {q : Fin n // f q = a} :=
    fun a => Fintype.equivOfCardEq (hfiber a)
  let eSum : (Σ a : Fin 5, {q : Fin n // g q = a}) ≃ (Σ a : Fin 5, {q : Fin n // f q = a}) :=
    Equiv.sigmaCongrRight eFiber
  let eg : Fin n ≃ Σ a : Fin 5, {q : Fin n // g q = a} :=
    (Equiv.sigmaFiberEquiv g).symm
  let ef : (Σ a : Fin 5, {q : Fin n // f q = a}) ≃ Fin n :=
    Equiv.sigmaFiberEquiv f
  refine ⟨(eg.trans eSum).trans ef, ?_⟩
  funext q
  simp only [Function.comp_apply, Equiv.trans_apply, eg, ef, eSum, Equiv.sigmaFiberEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.sigmaCongrRight_apply]
  exact (eFiber (g q) ⟨q, rfl⟩).2

/-- Stabilizer cardinality of `f : Fin n → Fin 5` under `S_n` is `n0! n1! n2! n3! n4!`. -/
lemma card_perm_stabilizer {n : ℕ} (f : Fin n → Fin 5) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => f ∘ π = f).card =
      let t := funCounts f
      t.1.factorial * t.2.1.factorial * t.2.2.1.factorial * t.2.2.2.1.factorial * t.2.2.2.2.factorial := by
  have heq : Fintype.card {π : Equiv.Perm (Fin n) // f ∘ π = f} =
      Fintype.card (∀ a : Fin 5, Equiv.Perm {q : Fin n // f q = a}) := by
    refine Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ a =>
          { toFun := fun ⟨q, hq⟩ => ⟨π q, by simpa [Function.comp_apply] using (congr_fun hπ q).trans hq⟩
            invFun := fun ⟨q, hq⟩ => ⟨π.symm q, by
              have h1 := congr_fun hπ (π.symm q)
              simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
              exact h1.symm.trans hq⟩
            left_inv := fun ⟨q, _⟩ => Subtype.ext (π.symm_apply_apply q)
            right_inv := fun ⟨q, _⟩ => Subtype.ext (π.apply_symm_apply q) }
        invFun := fun σ =>
          ⟨((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight σ)).trans
              (Equiv.sigmaFiberEquiv f), by
            funext q
            simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaFiberEquiv,
              Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.sigmaCongrRight_apply]
            exact (σ (f q) ⟨q, rfl⟩).2⟩
        left_inv := fun ⟨π, hπ⟩ => by
          ext q
          simp [Equiv.sigmaFiberEquiv]
        right_inv := fun σ => by
          funext a
          ext ⟨q, hq⟩
          subst hq
          simp [Equiv.sigmaFiberEquiv] }
  rw [← Fintype.card_subtype, heq, Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_subtype, Fin.prod_univ_five, funCounts]

/-- Exact multinomial fiber cardinality:
`card {f : Fin n → Fin 5 | funCounts f = t} = multinom5 t`. -/
lemma card_funCounts_eq_multinom5 {n : ℕ} (f₀ : Fin n → Fin 5) :
    (Finset.univ.filter fun f : Fin n → Fin 5 => funCounts f = funCounts f₀).card =
      multinom5 (funCounts f₀) := by
  let fiber := Finset.univ.filter fun f : Fin n → Fin 5 => funCounts f = funCounts f₀
  let stab := (Finset.univ.filter fun π : Equiv.Perm (Fin n) => f₀ ∘ π = f₀).card
  have hfiber_card : ∀ g ∈ fiber,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => f₀ ∘ π = g).card = stab := by
    intro g hg
    obtain ⟨π₀, hπ₀⟩ := exists_perm_of_funCounts_eq (Finset.mem_filter.mp hg).2.symm
    refine Finset.card_bij (fun π _ => π * π₀⁻¹) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      funext q
      have h1 := congr_fun hπ (π₀.symm q)
      have h2 := congr_fun hπ₀ (π₀.symm q)
      simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply] at h1 h2 ⊢
      rw [h1, ← h2]
    · intro π1 _ π2 _ h; exact mul_right_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨σ * π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      funext q
      have h1 := congr_fun hσ (π₀ q)
      have h2 := congr_fun hπ₀ q
      simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
      rw [h1, h2]
  have htot : Fintype.card (Equiv.Perm (Fin n)) = fiber.card * stab := by
    have hsum : (∑ g ∈ fiber, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => f₀ ∘ π = g).card) =
        Fintype.card (Equiv.Perm (Fin n)) := by
      rw [← Finset.card_biUnion]
      · have hu : (fiber.biUnion fun g => Finset.univ.filter fun π : Equiv.Perm (Fin n) => f₀ ∘ π = g) =
            Finset.univ := by
          ext π
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, fiber]
          exact ⟨fun _ => trivial, fun _ => ⟨f₀ ∘ π, funCounts_comp_perm f₀ π, rfl⟩⟩
        rw [hu, Finset.card_univ]
      · intro g1 _ g2 _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hsum, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
  rw [Fintype.card_perm, Fintype.card_fin] at htot
  have hstab_pos : 0 < stab := by
    change 0 < (Finset.univ.filter fun π : Equiv.Perm (Fin n) => f₀ ∘ π = f₀).card
    rw [card_perm_stabilizer]
    positivity
  unfold multinom5
  rw [tuple5Sum_funCounts, ← card_perm_stabilizer f₀]
  exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hstab_pos) htot.symm

lemma multinom5_funCounts_pos {n : ℕ} (f : Fin n → Fin 5) : 0 < multinom5 (funCounts f) := by
  rw [← card_funCounts_eq_multinom5 f]
  exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, rfl⟩⟩

/-- Key `S_n` averaging lemma: for any `f₀ : Fin n → Fin 5` and any `F : (Fin n → Fin 5) → ℝ`,
`multinom5 (funCounts f₀) * ∑_{π ∈ S_n} F (f₀ ∘ π) = n! * ∑_{g : funCounts g = funCounts f₀} F g`. -/
lemma sum_perm_eq_sum_funCounts {n : ℕ} (f₀ : Fin n → Fin 5) (F : (Fin n → Fin 5) → ℝ) :
    (multinom5 (funCounts f₀) : ℝ) * ∑ π : Equiv.Perm (Fin n), F (f₀ ∘ π) =
      (n.factorial : ℝ) *
        ∑ g ∈ (Finset.univ.filter fun g : Fin n → Fin 5 => funCounts g = funCounts f₀), F g := by
  let fiber := Finset.univ.filter fun g : Fin n → Fin 5 => funCounts g = funCounts f₀
  have hconst : ∀ g ∈ fiber,
      (∑ π : Equiv.Perm (Fin n), F (g ∘ π)) = ∑ π : Equiv.Perm (Fin n), F (f₀ ∘ π) := by
    intro g hg
    obtain ⟨π₀, hπ₀⟩ := exists_perm_of_funCounts_eq (Finset.mem_filter.mp hg).2.symm
    rw [← hπ₀]
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft π₀
    exact Equiv.sum_comp e (fun π => F (f₀ ∘ π))
  have hdouble : (fiber.card : ℝ) * ∑ π : Equiv.Perm (Fin n), F (f₀ ∘ π) =
      ∑ g ∈ fiber, ∑ π : Equiv.Perm (Fin n), F (g ∘ π) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [← card_funCounts_eq_multinom5 f₀, hdouble, Finset.sum_comm]
  have hinner : ∀ π : Equiv.Perm (Fin n),
      (∑ g ∈ fiber, F (g ∘ π)) = ∑ g ∈ fiber, F g := by
    intro π
    refine Finset.sum_bij (fun g _ => g ∘ π) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [funCounts_comp_perm, hg]
    · intro g1 _ g2 _ h
      funext q
      have := congr_fun h (π.symm q)
      simpa using this
    · intro g hg
      refine ⟨g ∘ π.symm, ?_, by funext q; simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [funCounts_comp_perm, hg]
    · intro _ _; rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rfl

/-! ### Raw and canonical 3-copy moments -/

/-- Site-by-site type profile of a pair `(p, q)` of `n`-qubit Pauli strings. -/
def pairProfile {n : ℕ} (p q : PauliStr n) : Fin n → Fin 5 :=
  fun s => pairType1 (p s) (q s)

/-- 5-tuple of pair-type counts `(n0, n1, n2, n3, n4)` of `(p, q)`. -/
def pairTuple {n : ℕ} (p q : PauliStr n) : Tuple5 :=
  funCounts (pairProfile p q)

/-- Raw 3-copy Pauli moment `W_M(t) = ∑_{pairTuple p q = t} ε(p, q) c_p c_q c_{p⊕q}`. -/
noncomputable def rawMoment {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (t : Tuple5) : ℝ :=
  ∑ pq ∈ (Finset.univ.filter fun pq : PauliStr n × PauliStr n => pairTuple pq.1 pq.2 = t),
    (pairEps pq.1 pq.2 : ℝ) * pauliCoeff M pq.1 * pauliCoeff M pq.2 *
      pauliCoeff M (pauliXor pq.1 pq.2)

/-- Normalized 3-copy moment `x_M(t) = W_M(t) / multinom5(t)`. -/
noncomputable def normMoment {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (t : Tuple5) : ℝ :=
  rawMoment M t / (multinom5 t : ℝ)

/-- Canonical 56-variable moment vector `x_P : Fin 56 → ℝ` of a 7-qubit projector `P`. -/
noncomputable def canonMoment7 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) (c : Fin 56) : ℝ :=
  normMoment P (canonTuple7 c)

/-! ### `S_3`-invariance of `rawMoment` and `normMoment` for even `n4` -/

lemma pairEps1_swap (a b : Fin 4) :
    pairEps1 b a = (if pairType1 a b = 4 then -1 else 1) * pairEps1 a b := by
  fin_cases a <;> fin_cases b <;> decide

lemma pairEps1_xor (a b : Fin 4) :
    pairEps1 a (pauli1Xor a b) = (if pairType1 a b = 4 then -1 else 1) * pairEps1 a b := by
  fin_cases a <;> fin_cases b <;> decide

lemma pairEps_swap {n : ℕ} (p q : PauliStr n) :
    pairEps q p = (-1 : ℤ) ^ (pairTuple p q).2.2.2.2 * pairEps p q := by
  simp only [pairEps, pairTuple, funCounts, pairProfile]
  trans (∏ s : Fin n, if pairType1 (p s) (q s) = 4 then (-1 : ℤ) else 1) *
      ∏ s : Fin n, pairEps1 (p s) (q s)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => pairEps1_swap (p s) (q s)
  · congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2

lemma pairEps_xor {n : ℕ} (p q : PauliStr n) :
    pairEps p (pauliXor p q) = (-1 : ℤ) ^ (pairTuple p q).2.2.2.2 * pairEps p q := by
  simp only [pairEps, pairTuple, funCounts, pairProfile, pauliXor]
  trans (∏ s : Fin n, if pairType1 (p s) (q s) = 4 then (-1 : ℤ) else 1) *
      ∏ s : Fin n, pairEps1 (p s) (q s)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => pairEps1_xor (p s) (q s)
  · congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2

lemma pairType1_swap_eq (a b : Fin 4) (k l : Fin 5)
    (h : (k = 0 ∧ l = 0) ∨ (k = 1 ∧ l = 1) ∨ (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) ∨ (k = 4 ∧ l = 4)) :
    pairType1 b a = k ↔ pairType1 a b = l := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases a <;> fin_cases b <;> decide

lemma pairType1_xor_eq (a b : Fin 4) (k l : Fin 5)
    (h : (k = 0 ∧ l = 0) ∨ (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) ∨ (k = 3 ∧ l = 3) ∨ (k = 4 ∧ l = 4)) :
    pairType1 a (pauli1Xor a b) = k ↔ pairType1 a b = l := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases a <;> fin_cases b <;> decide

lemma pairTuple_swap {n : ℕ} (p q : PauliStr n) :
    let t := pairTuple p q
    pairTuple q p = (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2) := by
  have hc : ∀ k l : Fin 5,
      ((k = 0 ∧ l = 0) ∨ (k = 1 ∧ l = 1) ∨ (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) ∨ (k = 4 ∧ l = 4)) →
      (Finset.univ.filter fun s : Fin n => pairProfile q p s = k).card =
        (Finset.univ.filter fun s : Fin n => pairProfile p q s = l).card := fun k l h =>
    congr_arg Finset.card (Finset.filter_congr fun s _ => pairType1_swap_eq (p s) (q s) k l h)
  exact Prod.ext (hc 0 0 (by simp))
    (Prod.ext (hc 1 1 (by simp))
      (Prod.ext (hc 2 3 (by simp))
        (Prod.ext (hc 3 2 (by simp)) (hc 4 4 (by simp)))))

lemma pairTuple_xor {n : ℕ} (p q : PauliStr n) :
    let t := pairTuple p q
    pairTuple p (pauliXor p q) = (t.1, t.2.2.1, t.2.1, t.2.2.2.1, t.2.2.2.2) := by
  have hc : ∀ k l : Fin 5,
      ((k = 0 ∧ l = 0) ∨ (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) ∨ (k = 3 ∧ l = 3) ∨ (k = 4 ∧ l = 4)) →
      (Finset.univ.filter fun s : Fin n => pairProfile p (pauliXor p q) s = k).card =
        (Finset.univ.filter fun s : Fin n => pairProfile p q s = l).card := fun k l h =>
    congr_arg Finset.card (Finset.filter_congr fun s _ => pairType1_xor_eq (p s) (q s) k l h)
  exact Prod.ext (hc 0 0 (by simp))
    (Prod.ext (hc 1 2 (by simp))
      (Prod.ext (hc 2 1 (by simp))
        (Prod.ext (hc 3 3 (by simp)) (hc 4 4 (by simp)))))

lemma rawMoment_swap23 {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (n0 n1 n2 n3 n4 : ℕ) (heven : n4 % 2 = 0) :
    rawMoment M (n0, n1, n3, n2, n4) = rawMoment M (n0, n1, n2, n3, n4) := by
  unfold rawMoment
  refine Finset.sum_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_ ?_
  · intro ⟨p, q⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [pairTuple_swap, h]
  · intro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · intro ⟨p, q⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(q, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [pairTuple_swap, h]
  · intro ⟨p, q⟩ h
    have ht : pairTuple p q = (n0, n1, n3, n2, n4) := (Finset.mem_filter.mp h).2
    simp only
    rw [pairEps_swap p q, ht]
    have hpow : (-1 : ℤ) ^ n4 = 1 := by
      rcases Nat.even_iff.mpr heven with ⟨k, rfl⟩
      rw [← two_mul, pow_mul]; norm_num
    rw [hpow, one_mul, pauliXor_comm]
    ring

lemma rawMoment_swap12 {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (n0 n1 n2 n3 n4 : ℕ) (heven : n4 % 2 = 0) :
    rawMoment M (n0, n2, n1, n3, n4) = rawMoment M (n0, n1, n2, n3, n4) := by
  unfold rawMoment
  refine Finset.sum_bij (fun pq _ => (pq.1, pauliXor pq.1 pq.2)) ?_ ?_ ?_ ?_
  · intro ⟨p, q⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [pairTuple_xor, h]
  · intro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, hq⟩
    have := congr_arg (pauliXor p1) hq
    simp only [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left] at this
    exact Prod.ext rfl this
  · intro ⟨p, q⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(p, pauliXor p q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [pairTuple_xor, h]
    · simp [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
  · intro ⟨p, q⟩ h
    have ht : pairTuple p q = (n0, n2, n1, n3, n4) := (Finset.mem_filter.mp h).2
    simp only
    rw [pairEps_xor p q, ht]
    have hpow : (-1 : ℤ) ^ n4 = 1 := by
      rcases Nat.even_iff.mpr heven with ⟨k, rfl⟩
      rw [← two_mul, pow_mul]; norm_num
    rw [hpow, one_mul, ← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
    ring

lemma rawMoment_canonize5 {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (t : Tuple5) (heven : t.2.2.2.2 % 2 = 0) :
    rawMoment M (canonize5 t) = rawMoment M t := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [canonize5, sort3]
  split_ifs
  · rfl
  · exact rawMoment_swap23 M n0 n1 n2 n3 n4 heven
  · rw [rawMoment_swap12 M n0 n1 n3 n2 n4 heven, rawMoment_swap23 M n0 n1 n2 n3 n4 heven]
  · exact rawMoment_swap12 M n0 n1 n2 n3 n4 heven
  · rw [rawMoment_swap23 M n0 n2 n1 n3 n4 heven, rawMoment_swap12 M n0 n1 n2 n3 n4 heven]
  · rw [rawMoment_swap12 M n0 n2 n3 n1 n4 heven, rawMoment_swap23 M n0 n2 n1 n3 n4 heven,
      rawMoment_swap12 M n0 n1 n2 n3 n4 heven]

lemma multinom5_canonize5 (t : Tuple5) : multinom5 (canonize5 t) = multinom5 t := by
  rcases t with ⟨n0, n1, n2, n3, n4⟩
  simp only [canonize5, sort3, multinom5, tuple5Sum]
  split_ifs
  · rfl
  · congr 1; · congr 1; ring
    ring
  · congr 1; · congr 1; ring
    ring
  · congr 1; · congr 1; ring
    ring
  · congr 1; · congr 1; ring
    ring
  · congr 1; · congr 1; ring
    ring

lemma normMoment_canonize5 {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (t : Tuple5) (heven : t.2.2.2.2 % 2 = 0) :
    normMoment M (canonize5 t) = normMoment M t := by
  simp only [normMoment, rawMoment_canonize5 M t heven, multinom5_canonize5]

lemma normMoment_eq_canonMoment7 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    {t : Tuple5} (hsum : tuple5Sum t = 7) (heven : t.2.2.2.2 % 2 = 0) :
    normMoment P t = canonMoment7 P (toC7 t) := by
  rw [canonMoment7, canonTuple7_toC7 hsum heven, normMoment_canonize5 P t heven]

/-! ### Link to `trace_K3`, `weightA`, and pure zero-moments -/

lemma pairType1_eq_zero_iff (a b : Fin 4) : pairType1 a b = 0 ↔ a = 0 ∧ b = 0 := by
  fin_cases a <;> fin_cases b <;> decide

lemma pairType1_ne_124_imp_fst_zero (a b : Fin 4) :
    pairType1 a b ≠ 1 → pairType1 a b ≠ 2 → pairType1 a b ≠ 4 → a = 0 := by
  fin_cases a <;> fin_cases b <;> decide

lemma canonMoment7_trace_K3 {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) :
    canonMoment7 P (toC7 (7, 0, 0, 0, 0)) = (K : ℝ) ^ 3 := by
  rw [← normMoment_eq_canonMoment7 P (by decide) (by decide)]
  unfold normMoment rawMoment
  have hm : multinom5 (7, 0, 0, 0, 0) = 1 := by decide
  have hfilt : (Finset.univ.filter fun pq : PauliStr 7 × PauliStr 7 =>
      pairTuple pq.1 pq.2 = (7, 0, 0, 0, 0)) = {(0, 0)} := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have h0 : (Finset.univ.filter fun s : Fin 7 => pairType1 (p s) (q s) = 0).card = 7 :=
        congr_arg (fun t : Tuple5 => t.1) h
      have hfull : (Finset.univ.filter fun s : Fin 7 => pairType1 (p s) (q s) = 0) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using h0)
      have hall : ∀ s : Fin 7, p s = 0 ∧ q s = 0 := fun s => by
        have hm' : s ∈ Finset.univ.filter (fun s : Fin 7 => pairType1 (p s) (q s) = 0) := by
          rw [hfull]; exact Finset.mem_univ s
        exact (pairType1_eq_zero_iff (p s) (q s)).mp (Finset.mem_filter.mp hm').2
      exact ⟨funext fun s => (hall s).1, funext fun s => (hall s).2⟩
    · rintro ⟨rfl, rfl⟩
      simp [pairTuple, funCounts, pairProfile, pairType1]
  rw [hm, hfilt, Finset.sum_singleton]
  have heps : pairEps (0 : PauliStr 7) 0 = 1 := Finset.prod_eq_one fun _ _ => rfl
  rw [heps, pauliXor_self, hP.pauliCoeff_zero]
  norm_num; ring

lemma pairType1_zero_eq_zero (b : Fin 4) : pairType1 0 b = 0 ↔ b = 0 := by
  fin_cases b <;> decide

lemma pairType1_zero_eq_three (b : Fin 4) : pairType1 0 b = 3 ↔ b ≠ 0 := by
  fin_cases b <;> decide

lemma pairType1_zero_ne_1 (b : Fin 4) : pairType1 0 b ≠ 1 := by
  fin_cases b <;> decide

lemma pairType1_zero_ne_2 (b : Fin 4) : pairType1 0 b ≠ 2 := by
  fin_cases b <;> decide

lemma pairType1_zero_ne_4 (b : Fin 4) : pairType1 0 b ≠ 4 := by
  fin_cases b <;> decide

lemma pairEps1_zero_left (b : Fin 4) : pairEps1 0 b = 1 := by
  fin_cases b <;> decide

/-- General-`n` version of `weightA` ↔ `rawMoment` (avoids enumerating `PauliStr 7` in `Finset.univ`). -/
lemma rawMoment_weightA_gen {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsQuantumCode n K P) {w : ℕ} (hw : w ≤ n) :
    rawMoment P (n - w, 0, 0, w, 0) = (K : ℝ) * weightA P w := by
  have hfst0 : ∀ (p q : PauliStr n), pairTuple p q = (n - w, 0, 0, w, 0) → p = 0 := by
    intro p q h
    have hc1 : (Finset.univ.filter fun s : Fin n => pairProfile p q s = 1).card = 0 :=
      congr_arg (fun t : Tuple5 => t.2.1) h
    have hc2 : (Finset.univ.filter fun s : Fin n => pairProfile p q s = 2).card = 0 :=
      congr_arg (fun t : Tuple5 => t.2.2.1) h
    have hc4 : (Finset.univ.filter fun s : Fin n => pairProfile p q s = 4).card = 0 :=
      congr_arg (fun t : Tuple5 => t.2.2.2.2) h
    funext s
    refine pairType1_ne_124_imp_fst_zero (p s) (q s) ?_ ?_ ?_
    · intro he; exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hc1) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, he⟩)
    · intro he; exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hc2) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, he⟩)
    · intro he; exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hc4) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, he⟩)
  unfold rawMoment weightA
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun pq _ => pq.2) ?_ ?_ ?_ ?_
  · intro ⟨p, q⟩ h
    have ht := (Finset.mem_filter.mp h).2
    have hp0 := hfst0 p q ht
    subst hp0
    have h3 : (Finset.univ.filter fun s : Fin n => pairProfile 0 q s = 3).card = w :=
      congr_arg (fun t : Tuple5 => t.2.2.2.1) ht
    have hqwt : (Finset.univ.filter fun s : Fin n => q s ≠ 0) =
        Finset.univ.filter fun s : Fin n => pairProfile 0 q s = 3 :=
      Finset.filter_congr fun s _ => (pairType1_zero_eq_three (q s)).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, by rw [pauliWeight, hqwt, h3]⟩
  · intro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 hq
    simp only at hq; subst hq
    rw [hfst0 p1 q1 (Finset.mem_filter.mp h1).2, hfst0 p2 q1 (Finset.mem_filter.mp h2).2]
  · intro q hq
    have hwt : pauliWeight q = w := (Finset.mem_filter.mp hq).2
    refine ⟨(0, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hf0 : (Finset.univ.filter fun s : Fin n => pairProfile 0 q s = 0).card = n - w := by
      have h1 : (Finset.univ.filter fun s : Fin n => pairProfile 0 q s = 0) =
          Finset.univ.filter fun s : Fin n => q s = 0 :=
        Finset.filter_congr fun s _ => pairType1_zero_eq_zero (q s)
      rw [h1]
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun s => q s = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have hne : (Finset.univ.filter fun s : Fin n => ¬ q s = 0).card = w := hwt
      omega
    have hf1 : (Finset.univ.filter fun s : Fin n => pairProfile 0 q s = 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _; exact pairType1_zero_ne_1 (q s)
    have hf2 : (Finset.univ.filter fun s : Fin n => pairProfile 0 q s = 2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _; exact pairType1_zero_ne_2 (q s)
    have hf3 : (Finset.univ.filter fun s : Fin n => pairProfile 0 q s = 3).card = w := by
      have h1 : (Finset.univ.filter fun s : Fin n => pairProfile 0 q s = 3) =
          Finset.univ.filter fun s : Fin n => q s ≠ 0 :=
        Finset.filter_congr fun s _ => pairType1_zero_eq_three (q s)
      rw [h1]; exact hwt
    have hf4 : (Finset.univ.filter fun s : Fin n => pairProfile 0 q s = 4).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _; exact pairType1_zero_ne_4 (q s)
    exact Prod.ext hf0 (Prod.ext hf1 (Prod.ext hf2 (Prod.ext hf3 hf4)))
  · intro ⟨p, q⟩ h
    have hp0 := hfst0 p q (Finset.mem_filter.mp h).2
    subst hp0
    have heps : pairEps (0 : PauliStr n) q = 1 :=
      Finset.prod_eq_one fun s _ => pairEps1_zero_left (q s)
    rw [heps, pauliXor_zero_left, hP.pauliCoeff_zero]
    simp only [Int.cast_one, one_mul, sq]
    ring

/-- Exact link between `weightA P w` and `canonMoment7 P (toC7 (7 - w, 0, 0, w, 0))`. -/
lemma weightA_eq_canonMoment7 {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (hK : K ≠ 0) {w : ℕ} (hw : w ≤ 7) :
    weightA P w = ((Nat.choose 7 w : ℝ) / (K : ℝ)) *
      canonMoment7 P (toC7 (7 - w, 0, 0, w, 0)) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hsum : tuple5Sum (7 - w, 0, 0, w, 0) = 7 := by simp [tuple5Sum]; omega
  rw [← normMoment_eq_canonMoment7 P hsum rfl]
  unfold normMoment
  have hm : multinom5 (7 - w, 0, 0, w, 0) = Nat.choose 7 w := by
    have hfin : ∀ a : Fin 8, multinom5 (7 - a.1, 0, 0, a.1, 0) = Nat.choose 7 a.1 := by decide
    exact hfin ⟨w, by omega⟩
  rw [hm, rawMoment_weightA_gen hP hw]
  have hch_pos : (0 : ℝ) < (Nat.choose 7 w : ℝ) := by
    exact_mod_cast Nat.choose_pos hw
  field_simp [hKne, ne_of_gt hch_pos]

lemma pairType1_fst_ne_zero (a b : Fin 4) :
    a ≠ 0 ↔ (pairType1 a b = 1 ∨ pairType1 a b = 2) ∨ pairType1 a b = 4 := by
  fin_cases a <;> fin_cases b <;> decide

lemma pairType1_snd_ne_zero (a b : Fin 4) :
    b ≠ 0 ↔ (pairType1 a b = 1 ∨ pairType1 a b = 3) ∨ pairType1 a b = 4 := by
  fin_cases a <;> fin_cases b <;> decide

lemma pairType1_xor_ne_zero (a b : Fin 4) :
    pauli1Xor a b ≠ 0 ↔ (pairType1 a b = 2 ∨ pairType1 a b = 3) ∨ pairType1 a b = 4 := by
  fin_cases a <;> fin_cases b <;> decide

lemma normMoment_pure_zero_gen {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsPureQuantumCode n K P) (t : Tuple5)
    (h1 : t.2.1 + t.2.2.1 + t.2.2.2.2 = 1 ∨
          t.2.1 + t.2.2.2.1 + t.2.2.2.2 = 1 ∨
          t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 1) :
    normMoment P t = 0 := by
  unfold normMoment rawMoment
  suffices hzero : ∀ pq : PauliStr n × PauliStr n, pairTuple pq.1 pq.2 = t →
      pauliCoeff P pq.1 * pauliCoeff P pq.2 * pauliCoeff P (pauliXor pq.1 pq.2) = 0 by
    have hs : (∑ pq ∈ (Finset.univ.filter fun pq : PauliStr n × PauliStr n =>
        pairTuple pq.1 pq.2 = t),
        (pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
          pauliCoeff P (pauliXor pq.1 pq.2)) = 0 :=
      Finset.sum_eq_zero fun pq hpq => by
        have hz := hzero pq (Finset.mem_filter.mp hpq).2
        calc (pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
              pauliCoeff P (pauliXor pq.1 pq.2)
            = (pairEps pq.1 pq.2 : ℝ) *
                (pauliCoeff P pq.1 * pauliCoeff P pq.2 * pauliCoeff P (pauliXor pq.1 pq.2)) := by ring
          _ = 0 := by rw [hz, mul_zero]
    rw [hs, zero_div]
  intro ⟨p, q⟩ htp
  have hdisj : ∀ a b : Fin 5, a ≠ b →
      Disjoint (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = a)
        (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = b) := by
    intro a b hab
    rw [Finset.disjoint_left]; intro s ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hwt_p : pauliWeight p = (pairTuple p q).2.1 + (pairTuple p q).2.2.1 + (pairTuple p q).2.2.2.2 := by
    have hunion : (Finset.univ.filter fun s : Fin n => p s ≠ 0) =
        ((Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 1) ∪
         (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 2)) ∪
        (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 4) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact pairType1_fst_ne_zero (p s) (q s)
    rw [pauliWeight, hunion,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj 1 4 (by decide), hdisj 2 4 (by decide)⟩),
      Finset.card_union_of_disjoint (hdisj 1 2 (by decide))]
    rfl
  have hwt_q : pauliWeight q = (pairTuple p q).2.1 + (pairTuple p q).2.2.2.1 + (pairTuple p q).2.2.2.2 := by
    have hunion : (Finset.univ.filter fun s : Fin n => q s ≠ 0) =
        ((Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 1) ∪
         (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 3)) ∪
        (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 4) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact pairType1_snd_ne_zero (p s) (q s)
    rw [pauliWeight, hunion,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj 1 4 (by decide), hdisj 3 4 (by decide)⟩),
      Finset.card_union_of_disjoint (hdisj 1 3 (by decide))]
    rfl
  have hwt_r : pauliWeight (pauliXor p q) =
      (pairTuple p q).2.2.1 + (pairTuple p q).2.2.2.1 + (pairTuple p q).2.2.2.2 := by
    have hunion : (Finset.univ.filter fun s : Fin n => pauliXor p q s ≠ 0) =
        ((Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 2) ∪
         (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 3)) ∪
        (Finset.univ.filter fun s : Fin n => pairType1 (p s) (q s) = 4) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact pairType1_xor_ne_zero (p s) (q s)
    rw [pauliWeight, hunion,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj 2 4 (by decide), hdisj 3 4 (by decide)⟩),
      Finset.card_union_of_disjoint (hdisj 2 3 (by decide))]
    rfl
  rw [htp] at hwt_p hwt_q hwt_r
  have hpc : ∀ s : PauliStr n, pauliWeight s = 1 → pauliCoeff P s = 0 := fun s hs => by
    simp [pauliCoeff, hP.pure s hs]
  rcases h1 with hp1 | hq1 | hr1
  · rw [hpc p (hwt_p.trans hp1), zero_mul, zero_mul]
  · rw [hpc q (hwt_q.trans hq1), mul_zero, zero_mul]
  · rw [hpc (pauliXor p q) (hwt_r.trans hr1), mul_zero]

/-- Pure-code zero moments: if a tuple has `n1 + n2 + n4 = 1 ∨ n1 + n3 + n4 = 1 ∨ n2 + n3 + n4 = 1`,
then `canonMoment7 P c = 0` for any pure `((7, K, 2))_2` code! -/
lemma canonMoment7_pure_zero {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsPureQuantumCode 7 K P) (c : Fin 56)
    (h1 : let t := canonTuple7 c
          t.2.1 + t.2.2.1 + t.2.2.2.2 = 1 ∨
          t.2.1 + t.2.2.2.1 + t.2.2.2.2 = 1 ∨
          t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 1) :
    canonMoment7 P c = 0 :=
  normMoment_pure_zero_gen hP (canonTuple7 c) h1

/-! ### Exact site-factored lifted idempotency & Knill–Laflamme equalities (`R_SW`) -/

/-- Pattern indicator `patCoeff a u v w ∈ {0, 1, -1}` for single-qubit basis element `E_a`. -/
def patCoeff (a : Fin 5) (u v w : Fin 4) : ℤ :=
  if w = pauli1Xor u v ∧ pairType1 u v = a then pairEps1 u v else 0

/-- Exact `R_SWAP12` table (`E_a * SWAP12 = ∑_b rSW a b E_b`) in `ℚ × ℚ` (`(re, im)`). -/
def rSWQ (a b : Fin 5) : ℚ × ℚ :=
  match a.1, b.1 with
  | 0, 0 => (1 / 2, 0)
  | 0, 1 => (1 / 2, 0)
  | 1, 0 => (3 / 2, 0)
  | 1, 1 => (-1 / 2, 0)
  | 2, 2 => (1 / 2, 0)
  | 2, 3 => (1 / 2, 0)
  | 2, 4 => (0, -1 / 2)
  | 3, 2 => (1 / 2, 0)
  | 3, 3 => (1 / 2, 0)
  | 3, 4 => (0, 1 / 2)
  | 4, 2 => (0, 1)
  | 4, 3 => (0, -1)
  | _, _ => (0, 0)

def qPairToC (z : ℚ × ℚ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
def qPairAdd (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)
def qPairMul (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

lemma qPairToC_add (a b : ℚ × ℚ) : qPairToC (qPairAdd a b) = qPairToC a + qPairToC b := by
  simp only [qPairToC, qPairAdd, Rat.cast_add]; ring

lemma qPairToC_mul (a b : ℚ × ℚ) : qPairToC (qPairMul a b) = qPairToC a * qPairToC b := by
  simp only [qPairToC, qPairMul, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
  ring_nf; simp [Complex.I_sq]; ring

lemma qPairToC_re (a : ℚ × ℚ) : (qPairToC a).re = (a.1 : ℝ) := by
  simp [qPairToC]

/-- Integer `2 * rSWQ` in `ℤ × ℤ` for instant kernel `decide`. -/
def rSW2Z (a b : Fin 5) : ℤ × ℤ :=
  match a.1, b.1 with
  | 0, 0 => (1, 0)
  | 0, 1 => (1, 0)
  | 1, 0 => (3, 0)
  | 1, 1 => (-1, 0)
  | 2, 2 => (1, 0)
  | 2, 3 => (1, 0)
  | 2, 4 => (0, -1)
  | 3, 2 => (1, 0)
  | 3, 3 => (1, 0)
  | 3, 4 => (0, 1)
  | 4, 2 => (0, 2)
  | 4, 3 => (0, -2)
  | _, _ => (0, 0)

def zPairMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def zPairToC (a : ℤ × ℤ) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

lemma zPairToC_mul (a b : ℤ × ℤ) : zPairToC (zPairMul a b) = zPairToC a * zPairToC b := by
  simp only [zPairToC, zPairMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  ring_nf; simp [Complex.I_sq]; ring

lemma zPairToC_rSW2Z (a b : Fin 5) : zPairToC (rSW2Z a b) = 2 * qPairToC (rSWQ a b) := by
  fin_cases a <;> fin_cases b <;> simp [rSW2Z, rSWQ, zPairToC, qPairToC] <;> ring

def pauli1PhaseZ (a b : Fin 4) : ℤ × ℤ :=
  match a.1, b.1 with
  | 1, 2 => (0, 1)
  | 2, 3 => (0, 1)
  | 3, 1 => (0, 1)
  | 2, 1 => (0, -1)
  | 3, 2 => (0, -1)
  | 1, 3 => (0, -1)
  | _, _ => (1, 0)

lemma zPairToC_pauli1PhaseZ (a b : Fin 4) : zPairToC (pauli1PhaseZ a b) = pauli1Phase a b := by
  fin_cases a <;> fin_cases b <;> simp [pauli1PhaseZ, pauli1Phase, zPairToC]

/-- Exact integer `2 * (1/4) Tr(σ_x σ_y σ_z σ_w)` in `ℤ × ℤ`. -/
def trace4Z2 (x y z w : Fin 4) : ℤ × ℤ :=
  if pauli1Xor (pauli1Xor x y) z = w then
    zPairMul (pauli1PhaseZ x y) (pauli1PhaseZ (pauli1Xor x y) z)
  else (0, 0)

lemma zPairToC_trace4Z2 (x y z w : Fin 4) :
    zPairToC (trace4Z2 x y z w) = 2 * ((4 : ℂ)⁻¹ * (pauli1 x * pauli1 y * pauli1 z * pauli1 w).trace) := by
  rw [pauli1_mul, Matrix.smul_mul, Matrix.smul_mul, pauli1_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, pauli1_trace_mul]
  unfold trace4Z2
  by_cases h : pauli1Xor (pauli1Xor x y) z = w
  · simp only [h, ↓reduceIte, zPairToC_mul, zPairToC_pauli1PhaseZ, smul_eq_mul]
    ring
  · simp [h, zPairToC]

def sum4Z (f : Fin 4 → Fin 4 → ℤ) : ℤ :=
  (f 0 0 + f 0 1 + f 0 2 + f 0 3) +
  (f 1 0 + f 1 1 + f 1 2 + f 1 3) +
  (f 2 0 + f 2 1 + f 2 2 + f 2 3) +
  (f 3 0 + f 3 1 + f 3 2 + f 3 3)

lemma sum4Z_eq_finset (f : Fin 4 → Fin 4 → ℤ) :
    (∑ u : Fin 4, ∑ v : Fin 4, f u v) = sum4Z f := by
  simp [Fin.sum_univ_four, sum4Z, add_assoc]

private lemma single_qubit_rSW_Z :
    ∀ (a : Fin 5) (p q : Fin 4),
      sum4Z (fun u v => (zPairMul (patCoeff a u v (pauli1Xor p q), 0) (trace4Z2 p u q v)).1) =
        (zPairMul (rSW2Z a (pairType1 p q)) (pairEps1 p q, 0)).1 ∧
      sum4Z (fun u v => (zPairMul (patCoeff a u v (pauli1Xor p q), 0) (trace4Z2 p u q v)).2) =
        (zPairMul (rSW2Z a (pairType1 p q)) (pairEps1 p q, 0)).2 := by
  decide

/-- Single-qubit Pauli-expansion identity for `R_SWAP12`:
`∑_{u, v} patCoeff a u v (p ⊕ q) * (1/4) Tr(σ_p σ_u σ_q σ_v) = rSW a (pairType1 p q) * pairEps1 p q`. -/
lemma single_qubit_rSW_identity (a : Fin 5) (p q : Fin 4) :
    ∑ u : Fin 4, ∑ v : Fin 4,
      (patCoeff a u v (pauli1Xor p q) : ℂ) *
        ((4 : ℂ)⁻¹ * (pauli1 p * pauli1 u * pauli1 q * pauli1 v).trace) =
      qPairToC (rSWQ a (pairType1 p q)) * (pairEps1 p q : ℂ) := by
  have hZ := single_qubit_rSW_Z a p q
  have h2eq : (2 : ℂ) * (∑ u : Fin 4, ∑ v : Fin 4,
      (patCoeff a u v (pauli1Xor p q) : ℂ) *
        ((4 : ℂ)⁻¹ * (pauli1 p * pauli1 u * pauli1 q * pauli1 v).trace)) =
      (2 : ℂ) * (qPairToC (rSWQ a (pairType1 p q)) * (pairEps1 p q : ℂ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ u : Fin 4,
        (2 : ℂ) * (∑ v : Fin 4, (patCoeff a u v (pauli1Xor p q) : ℂ) *
          ((4 : ℂ)⁻¹ * (pauli1 p * pauli1 u * pauli1 q * pauli1 v).trace)) =
        ∑ v : Fin 4, zPairToC (zPairMul (patCoeff a u v (pauli1Xor p q), 0) (trace4Z2 p u q v)) := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [zPairToC_mul, zPairToC_trace4Z2]
      simp only [zPairToC, Int.cast_zero, zero_mul, add_zero]
      ring
    simp_rw [hterm]
    have hsumC : ∀ (f : Fin 4 → Fin 4 → ℤ × ℤ),
        (∑ u : Fin 4, ∑ v : Fin 4, zPairToC (f u v)) =
          ((∑ u : Fin 4, ∑ v : Fin 4, (f u v).1 : ℤ) : ℂ) +
          ((∑ u : Fin 4, ∑ v : Fin 4, (f u v).2 : ℤ) : ℂ) * Complex.I := by
      intro f
      simp only [zPairToC, Int.cast_sum, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hsumC, sum4Z_eq_finset, sum4Z_eq_finset, hZ.1, hZ.2]
    change zPairToC (zPairMul (rSW2Z a (pairType1 p q)) (pairEps1 p q, 0)) = _
    rw [zPairToC_mul, zPairToC_rSW2Z]
    simp only [zPairToC, Int.cast_zero, zero_mul, add_zero]
    ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq

/-- Exact `n`-qubit `swapSum` and `idSum` for a site-pattern assignment `α : Fin 7 → Fin 5`. -/
noncomputable def swapSum7 (α : Fin 7 → Fin 5) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) : ℂ :=
  ∑ u : PauliStr 7, ∑ v : PauliStr 7, ∑ w : PauliStr 7,
    (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) *
      (P * pauliMat u * P * pauliMat v).trace * (P * pauliMat w).trace

noncomputable def idSum7 (α : Fin 7 → Fin 5) (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ) : ℂ :=
  ∑ u : PauliStr 7, ∑ v : PauliStr 7, ∑ w : PauliStr 7,
    (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) *
      (P * pauliMat u).trace * (P * pauliMat v).trace * (P * pauliMat w).trace

/-- **First-principles identity**: whenever `α` has at most ONE site in `{1, 2, 4}` (all others in
`{0, 3}`), every nonzero term in `swapSum7 α P` has `pauliWeight u ≤ 1`, so `P² = P` and
Knill–Laflamme `K(P E_u P) = c_u P` immediately give **`K * swapSum7 α P = idSum7 α P`**! -/
theorem K_mul_swapSum7_eq_idSum7 {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (α : Fin 7 → Fin 5)
    (hα : (Finset.univ.filter fun s : Fin 7 => α s ≠ 0 ∧ α s ≠ 3).card ≤ 1) :
    (K : ℂ) * swapSum7 α P = idSum7 α P := by
  unfold swapSum7 idSum7
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hprod : (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) = 0
  · simp [hprod]
  · have hsite : ∀ s : Fin 7, patCoeff (α s) (u s) (v s) (w s) ≠ 0 := by
      intro s hs
      apply hprod
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
    have hu_sub : (Finset.univ.filter fun s : Fin 7 => u s ≠ 0) ⊆
        Finset.univ.filter fun s : Fin 7 => α s ≠ 0 ∧ α s ≠ 3 := by
      intro s hs
      have hus : u s ≠ 0 := (Finset.mem_filter.mp hs).2
      have hpc := hsite s
      simp only [patCoeff, ne_eq, ite_eq_right_iff, Classical.not_imp] at hpc
      have hta : pairType1 (u s) (v s) = α s := hpc.1.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hta]
      generalize u s = a at hus ⊢
      generalize v s = b
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hus | decide
    have hwt_le : pauliWeight u ≤ 1 := (Finset.card_le_card hu_sub).trans hα
    have hkey : (K : ℂ) * (P * pauliMat u * P * pauliMat v).trace =
        (P * pauliMat u).trace * (P * pauliMat v).trace := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hwt_le with hw0 | hw1
      · have hu0 : u = 0 := by
          have hmem : u ∈ Finset.univ.filter (fun s : PauliStr 7 => pauliWeight s = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hw0⟩
          rw [filter_pauliWeight_zero] at hmem
          exact Finset.mem_singleton.mp hmem
        subst hu0
        rw [pauliMat_zero, Matrix.mul_one, hP.idempotent, hP.trace_eq]
      · have hkl := hP.kl_exact hw1
        calc (K : ℂ) * (P * pauliMat u * P * pauliMat v).trace
            = (((K : ℂ) • (P * pauliMat u * P)) * pauliMat v).trace := by
                rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          _ = (((pauliCoeff P u : ℂ) • P) * pauliMat v).trace := by rw [hkl]
          _ = (pauliCoeff P u : ℂ) * (P * pauliMat v).trace := by
                rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          _ = (P * pauliMat u).trace * (P * pauliMat v).trace := by
                rw [trace_mul_pauliMat_eq_coe hP.hermitian u]
    calc (K : ℂ) * ((∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) *
          (P * pauliMat u * P * pauliMat v).trace * (P * pauliMat w).trace)
        = (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) *
          ((K : ℂ) * (P * pauliMat u * P * pauliMat v).trace) * (P * pauliMat w).trace := by ring
      _ = (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) *
          (P * pauliMat u).trace * (P * pauliMat v).trace * (P * pauliMat w).trace := by
            rw [hkey]; ring

/-- Direct evaluation of `idSum7 α P` in terms of `pairProfile`. -/
lemma idSum7_eq_pairProfile {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ} (hP : P.IsHermitian)
    (α : Fin 7 → Fin 5) :
    idSum7 α P =
      ∑ p : PauliStr 7, ∑ q : PauliStr 7,
        if pairProfile p q = α then
          (pairEps p q : ℂ) * (pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ) *
            (pauliCoeff P (pauliXor p q) : ℂ)
        else 0 := by
  unfold idSum7
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (pauliXor u v)]
  · rw [trace_mul_pauliMat_eq_coe hP u, trace_mul_pauliMat_eq_coe hP v,
      trace_mul_pauliMat_eq_coe hP (pauliXor u v)]
    by_cases hprof : pairProfile u v = α
    · simp only [hprof, ↓reduceIte]
      have hprod : (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (pauliXor u v s) : ℂ)) =
          (pairEps u v : ℂ) := by
        simp only [pairEps, Int.cast_prod]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hs : pairType1 (u s) (v s) = α s := congr_fun hprof s
        simp [patCoeff, pauliXor, hs]
      rw [hprod]
    · simp only [hprof, ↓reduceIte]
      obtain ⟨s, hs⟩ : ∃ s : Fin 7, pairType1 (u s) (v s) ≠ α s := Function.ne_iff.mp hprof
      have hz : (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (pauliXor u v s) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) (by simp [patCoeff, hs])
      simp [hz]
  · intro w _ hne
    obtain ⟨s, hs⟩ : ∃ s : Fin 7, w s ≠ pauli1Xor (u s) (v s) := Function.ne_iff.mp hne
    have hz : (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (by simp [patCoeff, hs])
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pauli-basis trace expansion for `(P * E_u * P * E_v).trace` (general `n`). -/
lemma trace_P_E_P_E_gen {n : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hP : P.IsHermitian)
    (u v : PauliStr n) :
    (P * pauliMat u * P * pauliMat v).trace =
      ∑ p : PauliStr n, ∑ q : PauliStr n,
        (pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ) *
          ∏ s : Fin n, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace) := by
  have hexp := pauli_expansion_hermitian hP
  have h1 : P * pauliMat u * P * pauliMat v =
      (((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹) •
        ∑ p : PauliStr n, ∑ q : PauliStr n,
          ((pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ)) •
            (pauliMat p * pauliMat u * pauliMat q * pauliMat v) := by
    let S := ∑ p : PauliStr n, (pauliCoeff P p : ℂ) • pauliMat p
    have hPeq : P = ((2 : ℂ) ^ n)⁻¹ • S := hexp
    have hmul : (S * pauliMat u) * (S * pauliMat v) =
        ∑ p : PauliStr n, ∑ q : PauliStr n,
          ((pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ)) •
            (pauliMat p * pauliMat u * pauliMat q * pauliMat v) := by
      have hSu : S * pauliMat u = ∑ p : PauliStr n, (pauliCoeff P p : ℂ) • (pauliMat p * pauliMat u) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Matrix.smul_mul _ _ _
      have hSv : S * pauliMat v = ∑ q : PauliStr n, (pauliCoeff P q : ℂ) • (pauliMat q * pauliMat v) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => Matrix.smul_mul _ _ _
      rw [hSu, hSv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (pauliMat p)]
    calc P * pauliMat u * P * pauliMat v
        = (P * pauliMat u) * (P * pauliMat v) := by rw [Matrix.mul_assoc]
      _ = (((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹) • ((S * pauliMat u) * (S * pauliMat v)) := by
            rw [hPeq, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = _ := by rw [hmul]
  rw [h1, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  have h4 : ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹ = ∏ _s : Fin n, (4 : ℂ)⁻¹ := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_inv, ← mul_pow, ← inv_pow]
    congr 1; norm_num
  have hprod_tr : (pauliMat p * pauliMat u * pauliMat q * pauliMat v).trace =
      ∏ s : Fin n, (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace := by
    simp only [pauliMat_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauliMat_trace]
    have hsite : ∀ s : Fin n,
        (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace =
          pauli1Phase (p s) (u s) * pauli1Phase (pauli1Xor (p s) (u s)) (q s) *
            pauli1Phase (pauli1Xor (pauli1Xor (p s) (u s)) (q s)) (v s) *
            (if pauli1Xor (pauli1Xor (pauli1Xor (p s) (u s)) (q s)) (v s) = 0 then 2 else 0) := by
      intro s
      simp only [pauli1_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauli1_trace]
      ring
    simp_rw [hsite, Finset.prod_mul_distrib]
    have hite : (if pauliXor (pauliXor (pauliXor p u) q) v = 0 then (2 : ℂ) ^ n else 0) =
        ∏ s : Fin n, (if pauli1Xor (pauli1Xor (pauli1Xor (p s) (u s)) (q s)) (v s) = 0 then (2 : ℂ) else 0) := by
      by_cases h0 : pauliXor (pauliXor (pauliXor p u) q) v = 0
      · simp only [h0, ↓reduceIte]
        have hall : ∀ s : Fin n, pauli1Xor (pauli1Xor (pauli1Xor (p s) (u s)) (q s)) (v s) = 0 :=
          fun s => congr_fun h0 s
        simp [hall]
      · simp only [h0, ↓reduceIte]
        obtain ⟨s, hs⟩ : ∃ s, pauli1Xor (pauli1Xor (pauli1Xor (p s) (u s)) (q s)) (v s) ≠ 0 :=
          Function.ne_iff.mp h0
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])).symm
    rw [hite]
    simp only [pauliPhase, pauliXor]
    ring
  rw [Finset.prod_mul_distrib, ← h4, ← hprod_tr]
  ring

lemma trace_P_E_P_E_7 {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ} (hP : P.IsHermitian)
    (u v : PauliStr 7) :
    (P * pauliMat u * P * pauliMat v).trace =
      ∑ p : PauliStr 7, ∑ q : PauliStr 7,
        (pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ) *
          ∏ s : Fin 7, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace) :=
  trace_P_E_P_E_gen hP u v

/-- Pauli-basis evaluation of `swapSum7 α P` via site-factored `rSWQ`. -/
lemma swapSum7_eq_rSW {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ} (hP : P.IsHermitian)
    (α : Fin 7 → Fin 5) :
    swapSum7 α P =
      ∑ p : PauliStr 7, ∑ q : PauliStr 7,
        (pairEps p q : ℂ) * (pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ) *
          (pauliCoeff P (pauliXor p q) : ℂ) *
          ∏ s : Fin 7, qPairToC (rSWQ (α s) (pairType1 (p s) (q s))) := by
  unfold swapSum7
  simp_rw [trace_P_E_P_E_7 hP, trace_mul_pauliMat_eq_coe hP]
  have hfactor : ∀ p q : PauliStr 7,
      (∑ u : PauliStr 7, ∑ v : PauliStr 7, ∑ w : PauliStr 7,
        (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) *
          ((∏ s : Fin 7, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) *
            (pauliCoeff P w : ℂ))) =
      (pairEps p q : ℂ) * (pauliCoeff P (pauliXor p q) : ℂ) *
        ∏ s : Fin 7, qPairToC (rSWQ (α s) (pairType1 (p s) (q s))) := by
    intro p q
    have hkill_w : ∀ u v w : PauliStr 7, w ≠ pauliXor p q →
        (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) *
          ((∏ s : Fin 7, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) *
            (pauliCoeff P w : ℂ)) = 0 := by
      intro u v w hne
      obtain ⟨s, hs⟩ : ∃ s, w s ≠ pauli1Xor (p s) (q s) := Function.ne_iff.mp hne
      by_cases h1 : w s = pauli1Xor (u s) (v s)
      · have htr0 : (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace = 0 := by
          simp only [pauli1_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauli1_trace]
          have hne0 : pauli1Xor (pauli1Xor (pauli1Xor (p s) (u s)) (q s)) (v s) ≠ 0 := by
            intro h0
            apply hs
            rw [h1]
            generalize p s = a at h0 ⊢; generalize u s = b at h0 ⊢
            generalize q s = c at h0 ⊢; generalize v s = d at h0 ⊢
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
              first | rfl | cases h0
          simp [hne0]
        have hz : (∏ s : Fin 7, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s) (by simp [htr0])
        simp [hz]
      · have hz : (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s) (by simp [patCoeff, h1])
        simp [hz]
    have hsum_w : ∀ u v : PauliStr 7,
        (∑ w : PauliStr 7,
          (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) *
            ((∏ s : Fin 7, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) *
              (pauliCoeff P w : ℂ))) =
        (∏ s : Fin 7, ((patCoeff (α s) (u s) (v s) (pauliXor p q s) : ℂ) *
          ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace))) *
          (pauliCoeff P (pauliXor p q) : ℂ) := by
      intro u v
      rw [Finset.sum_eq_single (pauliXor p q)]
      · rw [← mul_assoc, ← Finset.prod_mul_distrib]
      · intro w _ hne; exact hkill_w u v w hne
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_w, ← Finset.sum_mul]
    have huv : (∑ u : PauliStr 7, ∑ v : PauliStr 7,
          ∏ s : Fin 7, ((patCoeff (α s) (u s) (v s) (pauli1Xor (p s) (q s)) : ℂ) *
            ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace))) =
        ∏ s : Fin 7, (qPairToC (rSWQ (α s) (pairType1 (p s) (q s))) * (pairEps1 (p s) (q s) : ℂ)) := by
      simp_rw [← single_qubit_rSW_identity]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.prod_sum]
    change (∑ u : PauliStr 7, ∑ v : PauliStr 7,
        ∏ s : Fin 7, ((patCoeff (α s) (u s) (v s) (pauli1Xor (p s) (q s)) : ℂ) *
          ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace))) *
        (pauliCoeff P (pauliXor p q) : ℂ) = _
    rw [huv, Finset.prod_mul_distrib]
    simp only [pairEps, Int.cast_prod]
    ring
  trans ∑ p : PauliStr 7, ∑ q : PauliStr 7,
      (pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ) *
        (∑ u : PauliStr 7, ∑ v : PauliStr 7, ∑ w : PauliStr 7,
          (∏ s : Fin 7, (patCoeff (α s) (u s) (v s) (w s) : ℂ)) *
            ((∏ s : Fin 7, ((4 : ℂ)⁻¹ * (pauli1 (p s) * pauli1 (u s) * pauli1 (q s) * pauli1 (v s)).trace)) *
              (pauliCoeff P w : ℂ)))
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hcomm5 : ∀ (F : PauliStr 7 → PauliStr 7 → PauliStr 7 → PauliStr 7 → PauliStr 7 → ℂ),
        (∑ u, ∑ v, ∑ w, ∑ p, ∑ q, F u v w p q) = ∑ p, ∑ q, ∑ u, ∑ v, ∑ w, F u v w p q := by
      intro F
      calc (∑ u, ∑ v, ∑ w, ∑ p, ∑ q, F u v w p q)
          = ∑ u, ∑ v, ∑ p, ∑ w, ∑ q, F u v w p q := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ u, ∑ p, ∑ v, ∑ w, ∑ q, F u v w p q := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ p, ∑ u, ∑ v, ∑ w, ∑ q, F u v w p q := Finset.sum_comm
        _ = ∑ p, ∑ u, ∑ v, ∑ q, ∑ w, F u v w p q := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ =>
                Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ p, ∑ u, ∑ q, ∑ v, ∑ w, F u v w p q := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ u, ∑ v, ∑ w, F u v w p q := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hcomm5]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => by ring
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hfactor p q]; ring

/-- Exact product of `rSWQ (α s) (f s)` over `s : Fin 7` in `ℚ × ℚ`. -/
def rSWProd7 (α f : Fin 7 → Fin 5) : ℚ × ℚ :=
  qPairMul (qPairMul (qPairMul (qPairMul (qPairMul (qPairMul
    (rSWQ (α 0) (f 0))
    (rSWQ (α 1) (f 1)))
    (rSWQ (α 2) (f 2)))
    (rSWQ (α 3) (f 3)))
    (rSWQ (α 4) (f 4)))
    (rSWQ (α 5) (f 5)))
    (rSWQ (α 6) (f 6))

lemma qPairToC_rSWProd7 (α f : Fin 7 → Fin 5) :
    qPairToC (rSWProd7 α f) = ∏ s : Fin 7, qPairToC (rSWQ (α s) (f s)) := by
  simp only [rSWProd7, qPairToC_mul, Fin.prod_univ_seven]

private lemma xor7_eq_true_of_odd (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
     (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
     (if b6 then 1 else 0)) % 2 = 1 →
    xor (xor (xor (xor (xor (xor b0 b1) b2) b3) b4) b5) b6 = true := by
  decide +revert

/-- Crucial purity of `rSWQ` for `α s ∈ {0, 1, 2, 3}`:
`rSWProd7 α f` has ZERO real part whenever `f` has an ODD number of `4`s! -/
lemma rSWProd7_re_eq_zero_of_odd4 (α f : Fin 7 → Fin 5)
    (hα : ∀ s : Fin 7, α s ≠ 4) (hodd : (funCounts f).2.2.2.2 % 2 = 1) :
    (rSWProd7 α f).1 = 0 := by
  have h1 : ∀ a b : Fin 5, a ≠ 4 →
      (b ≠ 4 → (rSWQ a b).2 = 0) ∧ (b = 4 → (rSWQ a b).1 = 0) := by
    intro a b ha
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl ha | decide
  have hstep : ∀ (x y : ℚ × ℚ) (bx by_ : Bool),
      (if bx then x.1 = 0 else x.2 = 0) →
      (if by_ then y.1 = 0 else y.2 = 0) →
      (if xor bx by_ then (qPairMul x y).1 = 0 else (qPairMul x y).2 = 0) := by
    intro x y bx by_ hx hy
    cases bx <;> cases by_ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false,
      Bool.xor_true, qPairMul] at hx hy ⊢ <;> simp [hx, hy]
  have hsite : ∀ s : Fin 7,
      (if decide (f s = 4) then (rSWQ (α s) (f s)).1 = 0 else (rSWQ (α s) (f s)).2 = 0) := by
    intro s
    by_cases hf : f s = 4
    · simp only [hf, decide_true, ↓reduceIte]; exact (h1 (α s) 4 (hα s)).2 rfl
    · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (h1 (α s) (f s) (hα s)).1 hf
  have hcomb :=
    hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _
      (hstep _ _ _ _ (hsite 0) (hsite 1)) (hsite 2)) (hsite 3)) (hsite 4)) (hsite 5)) (hsite 6)
  have hcnt : (funCounts f).2.2.2.2 =
      (if decide (f 0 = 4) then 1 else 0) + (if decide (f 1 = 4) then 1 else 0) +
      (if decide (f 2 = 4) then 1 else 0) + (if decide (f 3 = 4) then 1 else 0) +
      (if decide (f 4 = 4) then 1 else 0) + (if decide (f 5 = 4) then 1 else 0) +
      (if decide (f 6 = 4) then 1 else 0) := by
    simp only [funCounts, Finset.card_filter, Fin.sum_univ_seven, decide_eq_true_eq]
  rw [hcnt] at hodd
  have hpar := xor7_eq_true_of_odd _ _ _ _ _ _ _ hodd
  rw [hpar] at hcomb
  simpa only [rSWProd7, ↓reduceIte] using hcomb

/-- Exact rational linear-equality coefficient for canonical variable `c : Fin 56` from site pattern `α`. -/
def swapRowCoeff (α : Fin 7 → Fin 5) (c : Fin 56) : ℚ :=
  ∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 5 =>
    (funCounts f).2.2.2.2 % 2 = 0 ∧ toC7 (funCounts f) = c), (rSWProd7 α f).1

/-- General-`n` sum-swap connecting `∑ pq, coeff(pq) * ∑_{funCounts f = pairTuple pq} w(f)`
to `∑ f, w(f) * normMoment P (funCounts f)`. -/
lemma sum_pq_sum_funCounts_eq_gen {n : ℕ} (P : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (w : (Fin n → Fin 5) → ℝ) :
    (∑ pq : PauliStr n × PauliStr n,
      ((pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
        pauliCoeff P (pauliXor pq.1 pq.2) / (multinom5 (pairTuple pq.1 pq.2) : ℝ)) *
      (∑ f ∈ (Finset.univ.filter fun f : Fin n → Fin 5 => funCounts f = pairTuple pq.1 pq.2), w f)) =
    ∑ f : Fin n → Fin 5, w f * normMoment P (funCounts f) := by
  trans ∑ pq : PauliStr n × PauliStr n, ∑ f : Fin n → Fin 5,
      if funCounts f = pairTuple pq.1 pq.2 then
        w f * ((pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
          pauliCoeff P (pauliXor pq.1 pq.2) / (multinom5 (funCounts f) : ℝ))
      else 0
  · refine Finset.sum_congr rfl fun pq _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [(Finset.mem_filter.mp hf).2]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_filter, normMoment, rawMoment, Finset.sum_div, Finset.mul_sum]
    have hfeq : (Finset.univ.filter fun pq : PauliStr n × PauliStr n => funCounts f = pairTuple pq.1 pq.2) =
        Finset.univ.filter fun pq : PauliStr n × PauliStr n => pairTuple pq.1 pq.2 = funCounts f :=
      Finset.filter_congr fun _ _ => eq_comm
    rw [hfeq]

/-- **Master Lifted Knill–Laflamme & Idempotency Linear Equality Theorem**:
For ANY `IsQuantumCode 7 K P` and ANY site pattern `α : Fin 7 → Fin 5` with `∀ s, α s ≠ 4`
and at most one site outside `{0, 3}` (covering ALL of `idem_w0..7`, `kl1_E1_w0..6_re`,
`kl1_E2_w1..5_re`!), the canonical 56 moments satisfy the exact rational linear equality:
`K * ∑_{c : Fin 56} swapRowCoeff α c * canonMoment7 P c - canonMoment7 P (toC7 (funCounts α)) = 0`! -/
theorem lifted_kl_equality {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) (α : Fin 7 → Fin 5)
    (hα4 : ∀ s : Fin 7, α s ≠ 4)
    (hα1 : (Finset.univ.filter fun s : Fin 7 => α s ≠ 0 ∧ α s ≠ 3).card ≤ 1) :
    (K : ℝ) * (∑ c : Fin 56, (swapRowCoeff α c : ℝ) * canonMoment7 P c) -
      canonMoment7 P (toC7 (funCounts α)) = 0 := by
  have hperm : ∀ π : Equiv.Perm (Fin 7),
      (K : ℝ) * (swapSum7 (α ∘ π) P).re = (idSum7 (α ∘ π) P).re := by
    intro π
    have hαπ : (Finset.univ.filter fun s : Fin 7 => α (π s) ≠ 0 ∧ α (π s) ≠ 3).card ≤ 1 := by
      have heq : (Finset.univ.filter fun s : Fin 7 => α (π s) ≠ 0 ∧ α (π s) ≠ 3).card =
          (Finset.univ.filter fun s : Fin 7 => α s ≠ 0 ∧ α s ≠ 3).card :=
        Finset.card_bij (fun s _ => π s)
          (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
          (fun _ _ _ _ h => π.injective h)
          (fun s hs => ⟨π.symm s, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hs).2⟩, π.apply_symm_apply s⟩)
      rw [heq]; exact hα1
    have hEq := congr_arg Complex.re (K_mul_swapSum7_eq_idSum7 hP (α ∘ π) hαπ)
    simpa [Complex.mul_re] using hEq
  have hsum_perm : (K : ℝ) * (∑ π : Equiv.Perm (Fin 7), (swapSum7 (α ∘ π) P).re) =
      ∑ π : Equiv.Perm (Fin 7), (idSum7 (α ∘ π) P).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun π _ => hperm π
  have hα_even : (funCounts α).2.2.2.2 % 2 = 0 := by
    have hz : (funCounts α).2.2.2.2 = 0 := by
      simp only [funCounts, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _; exact hα4 s
    rw [hz]
  have hRHS : (∑ π : Equiv.Perm (Fin 7), (idSum7 (α ∘ π) P).re) =
      ((Nat.factorial 7 : ℕ) : ℝ) * canonMoment7 P (toC7 (funCounts α)) := by
    have hid_re : ∀ β : Fin 7 → Fin 5,
        (idSum7 β P).re =
          ∑ p : PauliStr 7, ∑ q : PauliStr 7,
            if pairProfile p q = β then
              (pairEps p q : ℝ) * pauliCoeff P p * pauliCoeff P q * pauliCoeff P (pauliXor p q)
            else 0 := by
      intro β
      rw [idSum7_eq_pairProfile hP.hermitian β]
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    simp_rw [hid_re]
    have havg := sum_perm_eq_sum_funCounts α (fun β =>
      ∑ p : PauliStr 7, ∑ q : PauliStr 7,
        if pairProfile p q = β then
          (pairEps p q : ℝ) * pauliCoeff P p * pauliCoeff P q * pauliCoeff P (pauliXor p q)
        else 0)
    have hfib_sum : (∑ β ∈ (Finset.univ.filter fun g : Fin 7 → Fin 5 => funCounts g = funCounts α),
        ∑ p : PauliStr 7, ∑ q : PauliStr 7,
          if pairProfile p q = β then
            (pairEps p q : ℝ) * pauliCoeff P p * pauliCoeff P q * pauliCoeff P (pauliXor p q)
          else 0) = rawMoment P (funCounts α) := by
      rw [Finset.sum_comm]
      have h2 : ∀ p : PauliStr 7,
          (∑ β ∈ (Finset.univ.filter fun g : Fin 7 → Fin 5 => funCounts g = funCounts α),
            ∑ q : PauliStr 7,
              if pairProfile p q = β then
                (pairEps p q : ℝ) * pauliCoeff P p * pauliCoeff P q * pauliCoeff P (pauliXor p q)
              else 0) =
          ∑ q : PauliStr 7,
            if pairTuple p q = funCounts α then
              (pairEps p q : ℝ) * pauliCoeff P p * pauliCoeff P q * pauliCoeff P (pauliXor p q)
            else 0 := by
        intro p
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_ite_eq]
        by_cases hc : funCounts (pairProfile p q) = funCounts α
        · simp [hc, pairTuple]
        · simp [hc, pairTuple]
      simp_rw [h2]
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      rfl
    rw [hfib_sum] at havg
    have hm_pos : (0 : ℝ) < (multinom5 (funCounts α) : ℝ) := by
      exact_mod_cast multinom5_funCounts_pos α
    rw [← normMoment_eq_canonMoment7 P (tuple5Sum_funCounts α) hα_even, normMoment]
    have hdiv : ((Nat.factorial 7 : ℕ) : ℝ) * (rawMoment P (funCounts α) / (multinom5 (funCounts α) : ℝ)) =
        (((Nat.factorial 7 : ℕ) : ℝ) * rawMoment P (funCounts α)) / (multinom5 (funCounts α) : ℝ) := by ring
    rw [hdiv, ← havg, mul_div_cancel_left₀ _ (ne_of_gt hm_pos)]
  have hLHS : (∑ π : Equiv.Perm (Fin 7), (swapSum7 (α ∘ π) P).re) =
      ((Nat.factorial 7 : ℕ) : ℝ) * ∑ c : Fin 56, (swapRowCoeff α c : ℝ) * canonMoment7 P c := by
    have hsw_re : ∀ π : Equiv.Perm (Fin 7),
        (swapSum7 (α ∘ π) P).re =
          ∑ pq : PauliStr 7 × PauliStr 7,
            (pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
              pauliCoeff P (pauliXor pq.1 pq.2) *
              ((rSWProd7 α (pairProfile pq.1 pq.2 ∘ π.symm)).1 : ℝ) := by
      intro π
      rw [swapSum7_eq_rSW hP.hermitian (α ∘ π), ← Fintype.sum_prod_type']
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun ⟨p, q⟩ _ => ?_
      simp only [Function.comp_apply]
      have hprod_eq : (∏ s : Fin 7, qPairToC (rSWQ (α (π s)) (pairType1 (p s) (q s)))) =
          qPairToC (rSWProd7 α (pairProfile p q ∘ π.symm)) := by
        rw [qPairToC_rSWProd7]
        have hcomp := Equiv.prod_comp π (fun s => qPairToC (rSWQ (α s) ((pairProfile p q ∘ π.symm) s)))
        rw [← hcomp]
        refine Finset.prod_congr rfl fun s _ => ?_
        simp [pairProfile]
      rw [hprod_eq]
      have hreal : ((pairEps p q : ℂ) * (pauliCoeff P p : ℂ) * (pauliCoeff P q : ℂ) *
          (pauliCoeff P (pauliXor p q) : ℂ)) =
          (((pairEps p q : ℝ) * pauliCoeff P p * pauliCoeff P q * pauliCoeff P (pauliXor p q) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, qPairToC_re]
    simp_rw [hsw_re]
    rw [Finset.sum_comm]
    have hper_pq : ∀ pq : PauliStr 7 × PauliStr 7,
        (∑ π : Equiv.Perm (Fin 7),
          (pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
            pauliCoeff P (pauliXor pq.1 pq.2) *
            ((rSWProd7 α (pairProfile pq.1 pq.2 ∘ π.symm)).1 : ℝ)) =
        ((Nat.factorial 7 : ℕ) : ℝ) *
          ((pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
            pauliCoeff P (pauliXor pq.1 pq.2) / (multinom5 (pairTuple pq.1 pq.2) : ℝ)) *
          (∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 5 => funCounts f = pairTuple pq.1 pq.2),
            ((rSWProd7 α f).1 : ℝ)) := by
      intro ⟨p, q⟩
      rw [← Finset.mul_sum]
      have hsymm : (∑ π : Equiv.Perm (Fin 7), ((rSWProd7 α (pairProfile p q ∘ π.symm)).1 : ℝ)) =
          ∑ π : Equiv.Perm (Fin 7), ((rSWProd7 α (pairProfile p q ∘ π)).1 : ℝ) :=
        Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 7)))
          (fun π => ((rSWProd7 α (pairProfile p q ∘ π)).1 : ℝ))
      rw [hsymm]
      have havg := sum_perm_eq_sum_funCounts (pairProfile p q) (fun f => ((rSWProd7 α f).1 : ℝ))
      have hm_pos : (0 : ℝ) < (multinom5 (pairTuple p q) : ℝ) := by
        exact_mod_cast multinom5_funCounts_pos (pairProfile p q)
      have hne : (multinom5 (pairTuple p q) : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hsum_val : (∑ π : Equiv.Perm (Fin 7), ((rSWProd7 α (pairProfile p q ∘ π)).1 : ℝ)) =
          ((Nat.factorial 7 : ℕ) : ℝ) *
            (∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 5 => funCounts f = pairTuple p q),
              ((rSWProd7 α f).1 : ℝ)) / (multinom5 (pairTuple p q) : ℝ) := by
        rw [eq_div_iff hne, mul_comm]; exact havg
      rw [hsum_val]; ring
    simp_rw [hper_pq]
    have hpull7 : (∑ pq : PauliStr 7 × PauliStr 7,
        ((Nat.factorial 7 : ℕ) : ℝ) *
          ((pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
            pauliCoeff P (pauliXor pq.1 pq.2) / (multinom5 (pairTuple pq.1 pq.2) : ℝ)) *
          (∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 5 => funCounts f = pairTuple pq.1 pq.2),
            ((rSWProd7 α f).1 : ℝ))) =
        ((Nat.factorial 7 : ℕ) : ℝ) * ∑ pq : PauliStr 7 × PauliStr 7,
          ((pairEps pq.1 pq.2 : ℝ) * pauliCoeff P pq.1 * pauliCoeff P pq.2 *
            pauliCoeff P (pauliXor pq.1 pq.2) / (multinom5 (pairTuple pq.1 pq.2) : ℝ)) *
          (∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 5 => funCounts f = pairTuple pq.1 pq.2),
            ((rSWProd7 α f).1 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull7]
    apply congr_arg (((Nat.factorial 7 : ℕ) : ℝ) * ·)
    rw [sum_pq_sum_funCounts_eq_gen P (fun f => ((rSWProd7 α f).1 : ℝ))]
    have heven_f : (∑ f : Fin 7 → Fin 5, ((rSWProd7 α f).1 : ℝ) * normMoment P (funCounts f)) =
        ∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 5 => (funCounts f).2.2.2.2 % 2 = 0),
          ((rSWProd7 α f).1 : ℝ) * canonMoment7 P (toC7 (funCounts f)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun f : Fin 7 → Fin 5 => (funCounts f).2.2.2.2 % 2 = 0)]
      have hodd0 : (∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 5 => ¬ (funCounts f).2.2.2.2 % 2 = 0),
          ((rSWProd7 α f).1 : ℝ) * normMoment P (funCounts f)) = 0 :=
        Finset.sum_eq_zero fun f hf => by
          have h1 : (funCounts f).2.2.2.2 % 2 = 1 := by
            have := (Finset.mem_filter.mp hf).2; omega
          rw [rSWProd7_re_eq_zero_of_odd4 α f hα4 h1]; simp
      rw [hodd0, add_zero]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [normMoment_eq_canonMoment7 P (tuple5Sum_funCounts f) (Finset.mem_filter.mp hf).2]
    rw [heven_f]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f => toC7 (funCounts f))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [swapRowCoeff, Rat.cast_sum, Finset.sum_mul]
    have hfil : ((Finset.univ.filter fun f : Fin 7 → Fin 5 => (funCounts f).2.2.2.2 % 2 = 0).filter
        fun f => toC7 (funCounts f) = c) =
        Finset.univ.filter fun f : Fin 7 → Fin 5 =>
          (funCounts f).2.2.2.2 % 2 = 0 ∧ toC7 (funCounts f) = c := by
      ext f; simp
    rw [hfil]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [(Finset.mem_filter.mp hf).2.2]
  rw [hLHS, hRHS] at hsum_perm
  have h7ne : ((Nat.factorial 7 : ℕ) : ℝ) ≠ 0 := by positivity
  have hEq : (K : ℝ) * (∑ c : Fin 56, (swapRowCoeff α c : ℝ) * canonMoment7 P c) =
      canonMoment7 P (toC7 (funCounts α)) := by
    apply mul_left_cancel₀ h7ne
    linarith
  linarith

end OqpA49
