import OqpA49.PauliAlgebra
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Weight Enumerators, Rains Shadow Bounds, Rains Theorem 2, and Partial-Trace Complement

Establishes from first principles:
* Exact Krawtchouk polynomial identity `∑_{wt(s)=j} commSign s t = krawtchouk j (wt t) n`;
* Quantum weight enumerators `weightA`, `weightB`, `weightS` and nonnegativity of `A_j, B_j, S_j`
  for every Hermitian PSD matrix `M` (`M.PosSemidef`);
* Cauchy–Schwarz `K * B_j(P) - A_j(P) ≥ 0` for any projector `P`, with equality at `j = 0, 1`
  for `IsQuantumCode n K P`;
* **Rains Theorem 2** for `n = 7`:
  `K^2 (80 - 3 K) ≥ (3 K - 16) A_1(P)`, yielding BOTH:
  - `rains_upper_bound : ∀ K, ExistsQuantumCode 7 K → K ≤ 26`, and
  - `rains_bloch_bound_26 : ∀ P, IsQuantumCode 7 26 P → ∑ j, blochNormSq P 26 j ≤ 1 / 31`;
* Exact cubic minimal-polynomial identity for the 1-qubit scaled partial trace `T_j = 2 Tr_j(P)`:
  `T_j (T_j^2 - 2 T_j + (1 - ‖c⃗_j‖^2) I) = 0`,
  proving `R_j(ρ) = (1 + ρ) I - T_j` is `PosSemidef` whenever `0 ≤ ρ` and `‖c⃗_j‖^2 ≤ ρ^2`,
  together with the exact 6-qubit qubit-averaged enumerators `B6R_k ≥ 0`, `S6R_k ≥ 0`.
-/

namespace OqpA49

open scoped Matrix BigOperators ComplexOrder

/-! ### Krawtchouk polynomial & Pauli commutation sum -/

/-- Quaternary Krawtchouk polynomial `K_j(i; n) = ∑_{a=0}^j (-1)^a 3^{j-a} C(i, a) C(n - i, j - a)`. -/
def krawtchouk (j i n : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ a * (3 : ℤ) ^ (j - a) * (Nat.choose i a : ℤ) * (Nat.choose (n - i) (j - a) : ℤ)

/-- Support of an `n`-qubit Pauli string: sites where `s q ≠ 0`. -/
def pauliSupp {n : ℕ} (s : PauliStr n) : Finset (Fin n) :=
  Finset.univ.filter fun q => s q ≠ 0

lemma pauliSupp_card {n : ℕ} (s : PauliStr n) : (pauliSupp s).card = pauliWeight s := rfl

lemma sum_commSign1_nonzero (b : Fin 4) :
    ∑ p ∈ (Finset.univ.filter fun a : Fin 4 => a ≠ 0), commSign1 p b =
      if b = 0 then 3 else -1 := by
  fin_cases b <;> decide

/-- For a fixed support `S`, summing `commSign s t` over all `s` with `pauliSupp s = S`
gives `(-1)^{|S ∩ supp(t)|} * 3^{|S \ supp(t)|}`. -/
lemma sum_commSign_of_supp {n : ℕ} (S : Finset (Fin n)) (t : PauliStr n) :
    ∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliSupp s = S), commSign s t =
      (-1 : ℤ) ^ (S ∩ pauliSupp t).card * (3 : ℤ) ^ (S \ pauliSupp t).card := by
  let nz : Finset (Fin 4) := Finset.univ.filter fun a => a ≠ 0
  let choice : Fin n → Finset (Fin 4) := fun q => if q ∈ S then nz else {0}
  have hfilter : (Finset.univ.filter fun s : PauliStr n => pauliSupp s = S) =
      Fintype.piFinset choice := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, choice, nz]
    constructor
    · intro hS q
      by_cases hq : q ∈ S
      · simp only [hq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hS] at hq
        exact (Finset.mem_filter.mp hq).2
      · simp only [hq, ↓reduceIte, Finset.mem_singleton]
        by_contra hne
        apply hq; rw [← hS]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩
    · intro h
      ext q
      simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hq := h q
      by_cases hm : q ∈ S
      · simp only [hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp [hm, hq]
      · simp only [hm, ↓reduceIte, Finset.mem_singleton] at hq
        simp [hm, hq]
  rw [hfilter]
  simp only [commSign]
  have hps : (∑ s ∈ Fintype.piFinset choice, ∏ q : Fin n, commSign1 (s q) (t q)) =
      ∏ q : Fin n, ∑ p ∈ choice q, commSign1 p (t q) :=
    (Finset.prod_univ_sum (t := choice) (f := fun q p => commSign1 p (t q))).symm
  rw [hps]
  have hsite : ∀ q : Fin n,
      (∑ p ∈ choice q, commSign1 p (t q)) =
        if q ∈ S then (if t q = 0 then (3 : ℤ) else -1) else 1 := by
    intro q
    by_cases hq : q ∈ S
    · simp only [choice, hq, ↓reduceIte]
      exact sum_commSign1_nonzero (t q)
    · simp [choice, hq, commSign1]
  simp_rw [hsite]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hS_eq : Finset.univ.filter (fun q : Fin n => q ∈ S) = S := by ext q; simp
  rw [hS_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : S.filter (fun q => t q = 0) = S \ pauliSupp t := by
    ext q; simp [pauliSupp]
  have h2 : S.filter (fun q => ¬ t q = 0) = S ∩ pauliSupp t := by
    ext q; simp [pauliSupp]
  rw [h1, h2, mul_comm]

/-- Exact Krawtchouk identity: `∑_{wt(s)=j} commSign s t = krawtchouk j (wt t) n`. -/
theorem sum_commSign_weight {n : ℕ} (j : ℕ) (t : PauliStr n) :
    ∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = j), commSign s t =
      krawtchouk j (pauliWeight t) n := by
  have hbi : (Finset.univ.filter fun s : PauliStr n => pauliWeight s = j) =
      (Finset.powersetCard j (Finset.univ : Finset (Fin n))).biUnion
        (fun S => Finset.univ.filter fun s : PauliStr n => pauliSupp s = S) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨pauliSupp s, h, rfl⟩, fun ⟨S, hS, hEq⟩ => by rw [← pauliSupp_card, hEq, hS]⟩
  have hdisj : Set.PairwiseDisjoint
      (Finset.powersetCard j (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n)))
      (fun S => Finset.univ.filter fun s : PauliStr n => pauliSupp s = S) := by
    intro S1 _ S2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro s hs1 hs2
    exact hne ((Finset.mem_filter.mp hs1).2.symm.trans (Finset.mem_filter.mp hs2).2)
  rw [hbi, Finset.sum_biUnion hdisj]
  simp_rw [sum_commSign_of_supp]
  let T := pauliSupp t
  have hgroup : Finset.powersetCard j (Finset.univ : Finset (Fin n)) =
      (Finset.range (j + 1)).biUnion fun a =>
        (Finset.powersetCard j (Finset.univ : Finset (Fin n))).filter
          fun S => (S ∩ T).card = a := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hcard
      refine ⟨(S ∩ T).card, ?_, hcard, rfl⟩
      exact Nat.lt_succ_of_le ((Finset.card_le_card Finset.inter_subset_left).trans hcard.le)
    · rintro ⟨_, _, hcard, _⟩; exact hcard
  have hdisj2 : Set.PairwiseDisjoint (Finset.range (j + 1) : Set ℕ)
      (fun a => (Finset.powersetCard j (Finset.univ : Finset (Fin n))).filter
        fun S => (S ∩ T).card = a) := by
    intro a1 _ a2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hgroup, Finset.sum_biUnion hdisj2]
  unfold krawtchouk
  refine Finset.sum_congr rfl fun a ha => ?_
  have hterm : ∀ S ∈ (Finset.powersetCard j (Finset.univ : Finset (Fin n))).filter
      (fun S => (S ∩ T).card = a),
      (-1 : ℤ) ^ (S ∩ T).card * (3 : ℤ) ^ (S \ T).card = (-1 : ℤ) ^ a * (3 : ℤ) ^ (j - a) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSj, hSa⟩
    have hcard : S.card = j := (Finset.mem_powersetCard.mp hSj).2
    have hsdiff : (S \ T).card = j - a := by
      have hsum := Finset.card_sdiff_add_card_inter S T
      omega
    rw [hSa, hsdiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : ((Finset.powersetCard j (Finset.univ : Finset (Fin n))).filter
      fun S => (S ∩ T).card = a).card =
      Nat.choose T.card a * Nat.choose (n - T.card) (j - a) := by
    have hbij : ((Finset.powersetCard j (Finset.univ : Finset (Fin n))).filter
        fun S => (S ∩ T).card = a).card =
        ((Finset.powersetCard a T) ×ˢ (Finset.powersetCard (j - a) Tᶜ)).card := by
      refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSj, hSa⟩
        have hcard : S.card = j := (Finset.mem_powersetCard.mp hSj).2
        have hsdiff : (S \ T).card = j - a := by
          have := Finset.card_sdiff_add_card_inter S T; omega
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSa⟩,
          Finset.mem_powersetCard.mpr ⟨?_, hsdiff⟩⟩
        intro q hq
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hq).2
      · intro S1 _ S2 _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        rw [← Finset.sdiff_union_inter S1 T, ← Finset.sdiff_union_inter S2 T, h1, h2]
      · intro ⟨A, B⟩ hAB
        rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
        rcases Finset.mem_powersetCard.mp hA with ⟨hAT, hAc⟩
        rcases Finset.mem_powersetCard.mp hB with ⟨hBTc, hBc⟩
        have hdis : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro q hqA hqB
          exact Finset.mem_compl.mp (hBTc hqB) (hAT hqA)
        have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hAB_inter : (A ∪ B) ∩ T = A := by
          ext q; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hqA | hqB, hqT⟩
            · exact hqA
            · exact absurd hqT (Finset.mem_compl.mp (hBTc hqB))
          · intro hqA; exact ⟨Or.inl hqA, hAT hqA⟩
        have hAB_sdiff : (A ∪ B) \ T = B := by
          ext q; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hqA | hqB, hqnT⟩
            · exact absurd (hAT hqA) hqnT
            · exact hqB
          · intro hqB; exact ⟨Or.inr hqB, Finset.mem_compl.mp (hBTc hqB)⟩
        refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, by rw [hAB_inter, hAc]⟩, by simp [hAB_inter, hAB_sdiff]⟩
        rw [Finset.card_union_of_disjoint hdis, hAc, hBc]
        omega
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_compl, Fintype.card_fin]
  rw [hcard_eq, pauliSupp_card]
  push_cast; ring

/-! ### Spectral positivity helper lemmas -/

/-- For any two Hermitian PSD complex matrices `A, B`, `Re(Tr(A B)) ≥ 0`. -/
lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ))
  have hspec' : A = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using hA.isHermitian.spectral_theorem
  let M : Matrix ι ι ℂ := Uᴴ * B * U
  have htr : (A * B).trace = (D * M).trace := by
    calc (A * B).trace = (U * D * Uᴴ * B).trace := by rw [hspec']
      _ = (U * (D * (Uᴴ * B))).trace := by simp only [Matrix.mul_assoc]
      _ = ((D * (Uᴴ * B)) * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * M).trace := by simp only [M, Matrix.mul_assoc]
  rw [htr]
  simp only [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hUBU : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_conjTranspose] using hB.mul_mul_conjTranspose_same Uᴴ
  have hv := hUBU.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hv

/-- Cubic minimal-polynomial positivity: if `T` is Hermitian and satisfies
`T (T² - 2 T + (1 - r²) I) = 0`, then `(1 + ρ) I - T` is PSD whenever `0 ≤ ρ` and `r² ≤ ρ²`. -/
lemma posSemidef_sub_of_cubic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : T.IsHermitian) {rSq ρ : ℝ}
    (hcubic : T * (T * T - (2 : ℂ) • T + ((1 - rSq : ℝ) : ℂ) • 1) = 0)
    (hρ : 0 ≤ ρ) (hr : rSq ≤ ρ ^ 2) :
    (((1 + ρ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - T).PosSemidef := by
  let U : Matrix ι ι ℂ := (hT.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hT.eigenvectorUnitary.2
  have hspec : T = U * Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using hT.spectral_theorem
  have hR_eq : (((1 + ρ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - T) =
      U * Matrix.diagonal (fun i => ((1 + ρ - hT.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hdiag : ((1 + ρ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
        Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i => ((1 + ρ - hT.eigenvalues i : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    calc (((1 + ρ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - T)
        = U * (((1 + ρ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) * Uᴴ -
            U * Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) * Uᴴ := by
              rw [← hspec, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
      _ = U * (((1 + ρ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
            Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ))) * Uᴴ := by
              rw [mul_sub, sub_mul]
      _ = U * Matrix.diagonal (fun i => ((1 + ρ - hT.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
              rw [hdiag]
  rw [hR_eq]
  have hD_psd : (Matrix.diagonal (fun i => ((1 + ρ - hT.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    have hge : 0 ≤ 1 + ρ - hT.eigenvalues i := by
      let v : ι → ℂ := ⇑(hT.eigenvectorBasis i)
      let lam : ℝ := hT.eigenvalues i
      have hv_eig : T *ᵥ v = (lam : ℂ) • v := by
        simpa [v, lam, RCLike.real_smul_eq_coe_smul] using hT.mulVec_eigenvectorBasis i
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hn := hT.eigenvectorBasis.orthonormal.1 i
        have : ‖hT.eigenvectorBasis i‖ = 0 := by
          rw [norm_eq_zero]
          ext k; exact congr_fun hv0 k
        linarith
      have hpoly : (T * (T * T - (2 : ℂ) • T + ((1 - rSq : ℝ) : ℂ) • 1)) *ᵥ v =
          ((lam * (lam ^ 2 - 2 * lam + (1 - rSq)) : ℝ) : ℂ) • v := by
        rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hv_eig, Matrix.mulVec_smul, hv_eig, Matrix.mulVec_add, Matrix.mulVec_sub,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hv_eig]
        ext k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat,
          Complex.ofReal_one]
        ring
      rw [hcubic, Matrix.zero_mulVec] at hpoly
      have hzero : ((lam * (lam ^ 2 - 2 * lam + (1 - rSq)) : ℝ) : ℂ) = 0 := by
        by_contra hne
        exact hv_ne ((smul_eq_zero.mp hpoly.symm).resolve_left hne)
      have hreal : lam * (lam ^ 2 - 2 * lam + (1 - rSq)) = 0 := Complex.ofReal_eq_zero.mp hzero
      rcases mul_eq_zero.mp hreal with h0 | hq
      · linarith
      · have hsq : (lam - 1) ^ 2 ≤ ρ ^ 2 := by nlinarith
        have hle : lam - 1 ≤ ρ := by nlinarith [sq_nonneg (ρ - (lam - 1))]
        linarith
    change (0 : ℂ) ≤ ((1 + ρ - hT.eigenvalues i : ℝ) : ℂ)
    simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
      Complex.ofReal_im, and_true]
    linarith
  exact hD_psd.mul_mul_conjTranspose_same U

/-! ### Weight enumerators `A`, `B`, `S` -/

/-- Shor–Laflamme weight enumerator `A_w(M) = ∑_{wt(s)=w} (Tr(M E_s))²`. -/
noncomputable def weightA {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (w : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = w), (pauliCoeff M s) ^ 2

/-- Dual MacWilliams weight enumerator `B_j(M) = 2^{-n} ∑_{i=0}^n K_j(i; n) A_i(M)`. -/
noncomputable def weightB {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    ∑ i ∈ Finset.range (n + 1), (krawtchouk j i n : ℝ) * weightA M i

/-- Rains shadow weight enumerator `S_j(M) = 2^{-n} ∑_{i=0}^n (-1)^i K_j(i; n) A_i(M)`. -/
noncomputable def weightS {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (krawtchouk j i n : ℝ) * weightA M i

lemma weightA_nonneg {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (w : ℕ) :
    0 ≤ weightA M w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pauliWeight_le {n : ℕ} (s : PauliStr n) : pauliWeight s ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

lemma commSign1_symm (a b : Fin 4) : commSign1 a b = commSign1 b a := by
  fin_cases a <;> fin_cases b <;> decide

/-- Pauli-basis bilinear trace formula: for Hermitian `A, B`,
`Tr(A E_s B E_s) = 2^{-n} ∑_t commSign(s, t) c_t(A) c_t(B)`. -/
lemma trace_mul_pauli_mul_pauli {n : ℕ} {A B : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (s : PauliStr n) :
    (A * pauliMat s * B * pauliMat s).trace =
      ((2 : ℂ) ^ n)⁻¹ * ∑ t : PauliStr n,
        (commSign s t : ℂ) * (pauliCoeff A t : ℂ) * (pauliCoeff B t : ℂ) := by
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  conv_lhs => rw [pauli_expansion_hermitian hA, pauli_expansion_hermitian hB]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hpull : ∀ x : PauliStr n,
      (pauliCoeff B x : ℂ) * (((2 : ℂ) ^ n)⁻¹ *
        ∑ t : PauliStr n, (pauliCoeff A t : ℂ) * (pauliMat t * pauliMat s * pauliMat x * pauliMat s).trace) =
      ((2 : ℂ) ^ n)⁻¹ * ∑ t : PauliStr n,
        (pauliCoeff A t : ℂ) * (pauliCoeff B x : ℂ) *
          (pauliMat t * pauliMat s * pauliMat x * pauliMat s).trace := by
    intro x
    rw [← mul_assoc, mul_comm (pauliCoeff B x : ℂ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => by ring
  simp_rw [hpull, ← Finset.mul_sum]
  rw [← mul_assoc, Finset.sum_comm]
  have hinner : ∀ t : PauliStr n,
      (∑ u : PauliStr n,
        (pauliCoeff A t : ℂ) * (pauliCoeff B u : ℂ) *
          (pauliMat t * pauliMat s * pauliMat u * pauliMat s).trace) =
      (2 : ℂ) ^ n * ((commSign s t : ℂ) * (pauliCoeff A t : ℂ) * (pauliCoeff B t : ℂ)) := by
    intro t
    have hterm : ∀ u : PauliStr n,
        (pauliMat t * pauliMat s * pauliMat u * pauliMat s).trace =
          if t = u then (commSign s t : ℂ) * (2 : ℂ) ^ n else 0 := by
      intro u
      have hcomm : pauliMat t * pauliMat s = (commSign s t : ℂ) • (pauliMat s * pauliMat t) := by
        have hc := pauliMat_comm t s
        have hsym : commSign t s = commSign s t :=
          Finset.prod_congr rfl fun q _ => commSign1_symm (t q) (s q)
        rw [hsym] at hc; exact hc
      rw [hcomm, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      calc (commSign s t : ℂ) * (pauliMat s * pauliMat t * pauliMat u * pauliMat s).trace
          = (commSign s t : ℂ) * (pauliMat s * (pauliMat s * pauliMat t * pauliMat u)).trace := by
              rw [Matrix.trace_mul_comm]
        _ = (commSign s t : ℂ) * ((pauliMat s * pauliMat s) * pauliMat t * pauliMat u).trace := by
              simp only [Matrix.mul_assoc]
        _ = (commSign s t : ℂ) * (pauliMat t * pauliMat u).trace := by
              rw [pauliMat_mul_self, Matrix.one_mul]
        _ = if t = u then (commSign s t : ℂ) * (2 : ℂ) ^ n else 0 := by
              rw [pauliMat_trace_mul]; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single t]
    · simp; ring
    · intro u _ hut; simp [hut.symm]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  simp_rw [hinner, ← Finset.mul_sum]
  field_simp [h2ne]

/-- MacWilliams trace identity: for Hermitian `M`,
`weightB M j = ∑_{wt(s)=j} Re(Tr(M E_s M E_s))`. -/
theorem weightB_eq_sum_trace {n : ℕ} {M : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hM : M.IsHermitian) (j : ℕ) :
    weightB M j =
      ∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = j),
        (M * pauliMat s * M * pauliMat s).trace.re := by
  have hsum : (∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = j),
        (M * pauliMat s * M * pauliMat s).trace) =
      ((weightB M j : ℝ) : ℂ) := by
    simp_rw [trace_mul_pauli_mul_pauli hM hM]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hre : ∀ t : PauliStr n,
        (∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = j),
          (commSign s t : ℂ) * (pauliCoeff M t : ℂ) * (pauliCoeff M t : ℂ)) =
        ((krawtchouk j (pauliWeight t) n : ℤ) : ℂ) * ((pauliCoeff M t : ℂ) ^ 2) := by
      intro t
      have hf : ∀ s : PauliStr n,
          (commSign s t : ℂ) * (pauliCoeff M t : ℂ) * (pauliCoeff M t : ℂ) =
            (commSign s t : ℂ) * ((pauliCoeff M t : ℂ) ^ 2) := fun _ => by ring
      simp_rw [hf, ← Finset.sum_mul, ← Int.cast_sum, sum_commSign_weight]
    simp_rw [hre]
    have hpart : (∑ t : PauliStr n,
          (krawtchouk j (pauliWeight t) n : ℂ) * (pauliCoeff M t : ℂ) ^ 2) =
        ∑ i ∈ Finset.range (n + 1),
          (krawtchouk j i n : ℂ) * (weightA M i : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := pauliWeight)
        (fun t _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (pauliWeight_le t)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [weightA, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [(Finset.mem_filter.mp ht).2]
    rw [hpart]
    simp [weightB]
  have := congr_arg Complex.re hsum
  simpa using this.symm

/-- Nonnegativity of `B_j(M)` for any Hermitian PSD `M`. -/
theorem weightB_nonneg {n : ℕ} {M : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hM : M.PosSemidef) (j : ℕ) : 0 ≤ weightB M j := by
  rw [weightB_eq_sum_trace hM.isHermitian]
  refine Finset.sum_nonneg fun s _ => ?_
  have hEME : (pauliMat s * M * pauliMat s).PosSemidef := by
    have hh := (pauliMat_hermitian s).eq
    simpa [hh] using hM.mul_mul_conjTranspose_same (pauliMat s)
  have htr := trace_mul_nonneg_of_posSemidef hM hEME
  simpa [Matrix.mul_assoc] using htr

/-- Rains shadow matrix `M̃ := Y^{⊗ n} Mᵀ Y^{⊗ n}`. -/
def shadowMat {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  pauliMat (allY n) * Mᵀ * pauliMat (allY n)

lemma shadowMat_posSemidef {n : ℕ} {M : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hM : M.PosSemidef) : (shadowMat M).PosSemidef := by
  have hh := (pauliMat_hermitian (allY n)).eq
  simpa [shadowMat, hh] using hM.transpose.mul_mul_conjTranspose_same (pauliMat (allY n))

lemma pauliCoeff_shadowMat {n : ℕ} {M : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hM : M.IsHermitian) (s : PauliStr n) :
    pauliCoeff (shadowMat M) s = (-1 : ℝ) ^ pauliWeight s * pauliCoeff M s := by
  have htr : (shadowMat M * pauliMat s).trace =
      (((-1 : ℝ) ^ pauliWeight s : ℝ) : ℂ) * (M * pauliMat s).trace := by
    calc (shadowMat M * pauliMat s).trace
        = (pauliMat (allY n) * Mᵀ * pauliMat (allY n) * pauliMat s).trace := rfl
      _ = (Mᵀ * (pauliMat (allY n) * pauliMat s * pauliMat (allY n))).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = ((Mᵀ * (pauliMat (allY n) * pauliMat s * pauliMat (allY n)))ᵀ).trace := by
            rw [Matrix.trace_transpose]
      _ = (pauliMat (allY n) * (pauliMat s)ᵀ * pauliMat (allY n) * M).trace := by
            have hYT : (pauliMat (allY n))ᵀ = (-1 : ℂ) ^ n • pauliMat (allY n) := by
              have h1 := pauliMat_allY_conj_transpose (allY n)
              have hwt : pauliWeight (allY n) = n := by
                simp [pauliWeight, allY]
              rw [hwt] at h1
              calc (pauliMat (allY n))ᵀ
                  = pauliMat (allY n) * (pauliMat (allY n) * (pauliMat (allY n))ᵀ * pauliMat (allY n)) * pauliMat (allY n) := by
                      simp only [← Matrix.mul_assoc, pauliMat_mul_self, Matrix.one_mul]
                      rw [Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one]
                _ = pauliMat (allY n) * ((-1 : ℂ) ^ n • pauliMat (allY n)) * pauliMat (allY n) := by
                      rw [h1]
                _ = (-1 : ℂ) ^ n • pauliMat (allY n) := by
                      rw [Matrix.mul_smul, Matrix.smul_mul, pauliMat_mul_self, Matrix.one_mul]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hYT,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
              rw [← mul_pow]; norm_num
            rw [hsq, one_smul]
      _ = (((-1 : ℂ) ^ pauliWeight s • pauliMat s) * M).trace := by
            rw [pauliMat_allY_conj_transpose]
      _ = (((-1 : ℝ) ^ pauliWeight s : ℝ) : ℂ) * (M * pauliMat s).trace := by
            rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul]
            push_cast; rfl
  have hre := congr_arg Complex.re htr
  rw [trace_mul_pauliMat_eq_coe hM s, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

/-- Rains shadow identity & nonnegativity: for any Hermitian PSD `M`, `0 ≤ S_j(M)`. -/
theorem weightS_nonneg {n : ℕ} {M : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hM : M.PosSemidef) (j : ℕ) : 0 ≤ weightS M j := by
  have hMt : (shadowMat M).PosSemidef := shadowMat_posSemidef hM
  have hsum : (∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = j),
        (M * pauliMat s * shadowMat M * pauliMat s).trace) =
      ((weightS M j : ℝ) : ℂ) := by
    simp_rw [trace_mul_pauli_mul_pauli hM.isHermitian hMt.isHermitian]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hre : ∀ t : PauliStr n,
        (∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = j),
          (commSign s t : ℂ) * (pauliCoeff M t : ℂ) * (pauliCoeff (shadowMat M) t : ℂ)) =
        ((-1 : ℂ) ^ pauliWeight t) * (krawtchouk j (pauliWeight t) n : ℂ) *
          (pauliCoeff M t : ℂ) ^ 2 := by
      intro t
      rw [pauliCoeff_shadowMat hM.isHermitian t]
      have hf : ∀ s : PauliStr n,
          (commSign s t : ℂ) * (pauliCoeff M t : ℂ) *
              (((-1 : ℝ) ^ pauliWeight t * pauliCoeff M t : ℝ) : ℂ) =
            (commSign s t : ℂ) * (((-1 : ℂ) ^ pauliWeight t) * (pauliCoeff M t : ℂ) ^ 2) := by
        intro s; push_cast; ring
      simp_rw [hf, ← Finset.sum_mul, ← Int.cast_sum, sum_commSign_weight]
      ring
    simp_rw [hre]
    have hpart : (∑ t : PauliStr n,
          ((-1 : ℂ) ^ pauliWeight t) * (krawtchouk j (pauliWeight t) n : ℂ) *
            (pauliCoeff M t : ℂ) ^ 2) =
        ∑ i ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ i) * (krawtchouk j i n : ℂ) * (weightA M i : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := pauliWeight)
        (fun t _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (pauliWeight_le t)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [weightA, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [(Finset.mem_filter.mp ht).2]
    rw [hpart]
    simp [weightS]
  have hre_eq : weightS M j =
      ∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = j),
        (M * pauliMat s * shadowMat M * pauliMat s).trace.re := by
    have := congr_arg Complex.re hsum
    simpa using this.symm
  rw [hre_eq]
  refine Finset.sum_nonneg fun s _ => ?_
  have hEME : (pauliMat s * shadowMat M * pauliMat s).PosSemidef := by
    have hh := (pauliMat_hermitian s).eq
    simpa [hh] using hMt.mul_mul_conjTranspose_same (pauliMat s)
  have htr := trace_mul_nonneg_of_posSemidef hM hEME
  simpa [Matrix.mul_assoc] using htr

/-! ### Quantum code projector identities & Rains Theorem 2 -/

lemma IsQuantumCode.posSemidef {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsQuantumCode n K P) : P.PosSemidef := by
  have h : P = P * Pᴴ := by rw [hP.hermitian.eq, hP.idempotent]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose P

lemma IsQuantumCode.pauliCoeff_zero {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsQuantumCode n K P) : pauliCoeff P 0 = (K : ℝ) := by
  simp [pauliCoeff, pauliMat_zero, hP.trace_eq]

lemma filter_pauliWeight_zero (n : ℕ) :
    (Finset.univ.filter fun s : PauliStr n => pauliWeight s = 0) = {0} := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pauliWeight,
    Finset.card_eq_zero]
  constructor
  · intro h; funext q
    by_contra hne
    exact Finset.notMem_empty q (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩)
  · rintro rfl; simp

lemma IsQuantumCode.weightA_zero {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsQuantumCode n K P) : weightA P 0 = (K : ℝ) ^ 2 := by
  simp [weightA, filter_pauliWeight_zero, hP.pauliCoeff_zero]

lemma IsQuantumCode.weightB_zero {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsQuantumCode n K P) : weightB P 0 = (K : ℝ) := by
  rw [weightB_eq_sum_trace hP.hermitian]
  simp [filter_pauliWeight_zero, pauliMat_zero, hP.idempotent, hP.trace_eq]

/-- Knill–Laflamme in exact trace form: `K • (P E P) = c_E • P` for any weight-1 Pauli `E`. -/
lemma IsQuantumCode.kl_exact {n K : ℕ} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : IsQuantumCode n K P) {s : PauliStr n} (hs : pauliWeight s = 1) :
    (K : ℂ) • (P * pauliMat s * P) = (pauliCoeff P s : ℂ) • P := by
  obtain ⟨c, hc⟩ := hP.kl s hs
  have htr : (pauliCoeff P s : ℂ) = c * (K : ℂ) := by
    rw [← trace_mul_pauliMat_eq_coe hP.hermitian s]
    calc (P * pauliMat s).trace
        = (P * P * pauliMat s).trace := by rw [hP.idempotent]
      _ = (P * pauliMat s * P).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (c • P).trace := by rw [hc]
      _ = c * (K : ℂ) := by rw [Matrix.trace_smul, hP.trace_eq, smul_eq_mul]
  rw [hc, htr, smul_smul, mul_comm]

/-- Cauchy–Schwarz inequality for projectors: `K * B_j(P) - A_j(P) ≥ 0` for all `j`. -/
theorem IsQuantumCode.K_mul_weightB_sub_weightA_nonneg {n K : ℕ}
    {P : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hP : IsQuantumCode n K P) (j : ℕ) :
    0 ≤ (K : ℝ) * weightB P j - weightA P j := by
  by_cases hK : K = 0
  · subst hK
    have hP0 : P = 0 := (hP.posSemidef.trace_eq_zero_iff).mp (by simpa using hP.trace_eq)
    subst hP0
    simp [weightA, weightB, pauliCoeff]
  · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    rw [weightB_eq_sum_trace hP.hermitian, weightA, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun s _ => ?_
    let D : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
      (K : ℂ) • (P * pauliMat s * P) - (pauliCoeff P s : ℂ) • P
    have hDh : D.IsHermitian := by
      have h1 : (P * pauliMat s * P).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hP.hermitian.eq, (pauliMat_hermitian s).eq, Matrix.mul_assoc]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, h1.eq, hP.hermitian.eq]
      simp [D]
    have hDD : 0 ≤ (D * D).trace.re := by
      have hpsd : (D * Dᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose D
      have htr := trace_mul_nonneg_of_posSemidef hpsd Matrix.PosSemidef.one
      simpa [hDh.eq] using htr
    have hexpand : (D * D).trace =
        (K : ℂ) * ((K : ℂ) * (P * pauliMat s * P * pauliMat s).trace -
          ((pauliCoeff P s ^ 2 : ℝ) : ℂ)) := by
      have h1 : (P * pauliMat s * P * (P * pauliMat s * P)).trace =
          (P * pauliMat s * P * pauliMat s).trace := by
        calc (P * pauliMat s * P * (P * pauliMat s * P)).trace
            = (P * pauliMat s * (P * P) * pauliMat s * P).trace := by simp only [Matrix.mul_assoc]
          _ = (P * pauliMat s * P * pauliMat s * P).trace := by rw [hP.idempotent]
          _ = (P * (P * pauliMat s * P * pauliMat s)).trace := by rw [Matrix.trace_mul_comm]
          _ = ((P * P) * pauliMat s * P * pauliMat s).trace := by simp only [Matrix.mul_assoc]
          _ = (P * pauliMat s * P * pauliMat s).trace := by rw [hP.idempotent]
      have h2 : (P * pauliMat s * P * P).trace = (pauliCoeff P s : ℂ) := by
        calc (P * pauliMat s * P * P).trace
            = (P * pauliMat s * (P * P)).trace := by simp only [Matrix.mul_assoc]
          _ = (P * pauliMat s * P).trace := by rw [hP.idempotent]
          _ = (P * (P * pauliMat s)).trace := by rw [Matrix.trace_mul_comm]
          _ = ((P * P) * pauliMat s).trace := by simp only [Matrix.mul_assoc]
          _ = (P * pauliMat s).trace := by rw [hP.idempotent]
          _ = (pauliCoeff P s : ℂ) := trace_mul_pauliMat_eq_coe hP.hermitian s
      have h3 : (P * (P * pauliMat s * P)).trace = (pauliCoeff P s : ℂ) := by
        rw [Matrix.trace_mul_comm]; exact h2
      simp only [D, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul, h1, h2, h3, hP.idempotent, hP.trace_eq,
        Complex.ofReal_pow]
      ring
    have hre := congr_arg Complex.re hexpand
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.ofReal_re] at hre
    nlinarith

/-- Knill–Laflamme equality at weight `1`: `K * B_1(P) = A_1(P)`. -/
theorem IsQuantumCode.K_mul_weightB_one {n K : ℕ}
    {P : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hP : IsQuantumCode n K P) :
    (K : ℝ) * weightB P 1 = weightA P 1 := by
  rw [weightB_eq_sum_trace hP.hermitian, weightA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hwt : pauliWeight s = 1 := (Finset.mem_filter.mp hs).2
  have hkl := hP.kl_exact hwt
  have htr : (K : ℂ) * (P * pauliMat s * P * pauliMat s).trace = ((pauliCoeff P s ^ 2 : ℝ) : ℂ) := by
    calc (K : ℂ) * (P * pauliMat s * P * pauliMat s).trace
        = (((K : ℂ) • (P * pauliMat s * P)) * pauliMat s).trace := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = (((pauliCoeff P s : ℂ) • P) * pauliMat s).trace := by rw [hkl]
      _ = (pauliCoeff P s : ℂ) * (P * pauliMat s).trace := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = ((pauliCoeff P s ^ 2 : ℝ) : ℂ) := by
            rw [trace_mul_pauliMat_eq_coe hP.hermitian s, Complex.ofReal_pow, sq]
  have hre := congr_arg Complex.re htr
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.ofReal_re] at hre
  exact hre

/-- Weight-1 enumerator equals `K² ∑_j ‖c⃗_j‖²`. -/
lemma weightA_one_eq_sum_bloch {n K : ℕ}
    (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) (hK : K ≠ 0) :
    weightA P 1 = (K : ℝ) ^ 2 * ∑ j : Fin n, blochNormSq P K j := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  rw [Finset.mul_sum]
  have hterm : ∀ j : Fin n,
      (K : ℝ) ^ 2 * blochNormSq P K j =
        ∑ p : Fin 3, (pauliCoeff P (weight1Pauli j p)) ^ 2 := by
    intro j
    rw [blochNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by field_simp [hKne]
  simp_rw [hterm, ← Fintype.sum_prod_type']
  unfold weightA
  symm
  refine Finset.sum_bij (fun (jp : Fin n × Fin 3) _ => weight1Pauli jp.1 jp.2) ?_ ?_ ?_ ?_
  · intro jp _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pauliWeight_weight1Pauli jp.1 jp.2⟩
  · intro ⟨j1, p1⟩ _ ⟨j2, p2⟩ _ heq
    have hj : j1 = j2 := by
      by_contra hne
      have h := congr_fun heq j1
      simp only [weight1Pauli, singleAt, Function.update_self, Function.update_of_ne hne,
        Pi.zero_apply] at h
      exact Fin.succ_ne_zero p1 h
    subst hj
    have hp := congr_fun heq j1
    simp only [weight1Pauli, singleAt, Function.update_self] at hp
    exact Prod.ext rfl (Fin.succ_injective _ hp)
  · intro s hs
    obtain ⟨j, p, rfl⟩ := exists_weight1Pauli_of_weight_one (Finset.mem_filter.mp hs).2
    exact ⟨(j, p), Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- **Rains Theorem 2 algebraic identity** for `n = 7`:
`K² (80 - 3 K) ≥ (3 K - 16) A_1(P)`. -/
theorem rains_identity_7 {K : ℕ} {P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ}
    (hP : IsQuantumCode 7 K P) :
    (3 * (K : ℝ) - 16) * weightA P 1 ≤ (K : ℝ) ^ 2 * (80 - 3 * (K : ℝ)) := by
  have hS0 : 0 ≤ weightS P 0 := weightS_nonneg hP.posSemidef 0
  have hA2 : 0 ≤ weightA P 2 := weightA_nonneg P 2
  have hA3 : 0 ≤ weightA P 3 := weightA_nonneg P 3
  have hA4 : 0 ≤ weightA P 4 := weightA_nonneg P 4
  have hA5 : 0 ≤ weightA P 5 := weightA_nonneg P 5
  have hA0 : weightA P 0 = (K : ℝ) ^ 2 := hP.weightA_zero
  have hB0 : weightB P 0 = (K : ℝ) := hP.weightB_zero
  have hB1 : (K : ℝ) * weightB P 1 = weightA P 1 := hP.K_mul_weightB_one
  have hcomb : 5 * weightB P 0 + weightB P 1 - (3 / 16 : ℝ) * (weightA P 0 + weightA P 1) =
      2 * weightS P 0 + (1 / 8 : ℝ) * weightA P 2 + (1 / 8 : ℝ) * weightA P 3 +
        (1 / 16 : ℝ) * weightA P 4 + (1 / 16 : ℝ) * weightA P 5 := by
    simp only [weightB, weightS, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]
    have hk00 : krawtchouk 0 0 7 = 1 := by decide
    have hk01 : krawtchouk 0 1 7 = 1 := by decide
    have hk02 : krawtchouk 0 2 7 = 1 := by decide
    have hk03 : krawtchouk 0 3 7 = 1 := by decide
    have hk04 : krawtchouk 0 4 7 = 1 := by decide
    have hk05 : krawtchouk 0 5 7 = 1 := by decide
    have hk06 : krawtchouk 0 6 7 = 1 := by decide
    have hk07 : krawtchouk 0 7 7 = 1 := by decide
    have hk10 : krawtchouk 1 0 7 = 21 := by decide
    have hk11 : krawtchouk 1 1 7 = 17 := by decide
    have hk12 : krawtchouk 1 2 7 = 13 := by decide
    have hk13 : krawtchouk 1 3 7 = 9 := by decide
    have hk14 : krawtchouk 1 4 7 = 5 := by decide
    have hk15 : krawtchouk 1 5 7 = 1 := by decide
    have hk16 : krawtchouk 1 6 7 = -3 := by decide
    have hk17 : krawtchouk 1 7 7 = -7 := by decide
    rw [hk00, hk01, hk02, hk03, hk04, hk05, hk06, hk07,
        hk10, hk11, hk12, hk13, hk14, hk15, hk16, hk17]
    norm_num
    ring
  have hge : 0 ≤ 5 * weightB P 0 + weightB P 1 - (3 / 16 : ℝ) * (weightA P 0 + weightA P 1) := by
    rw [hcomb]; linarith
  have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hmul : 0 ≤ 16 * (K : ℝ) * (5 * weightB P 0 + weightB P 1 -
      (3 / 16 : ℝ) * (weightA P 0 + weightA P 1)) := by nlinarith
  have hsimp : 16 * (K : ℝ) * (5 * weightB P 0 + weightB P 1 -
      (3 / 16 : ℝ) * (weightA P 0 + weightA P 1)) =
      (K : ℝ) ^ 2 * (80 - 3 * (K : ℝ)) - (3 * (K : ℝ) - 16) * weightA P 1 := by
    rw [hA0, hB0]
    have : 16 * (K : ℝ) * weightB P 1 = 16 * weightA P 1 := by linarith
    linarith
  linarith

/-- **Rains (1999) Theorem 2 Upper Bound**: Every `((7, K, 2))_2` quantum code (pure or impure)
satisfies `K ≤ 26`. -/
theorem rains_upper_bound (K : ℕ) (h : ExistsQuantumCode 7 K) : K ≤ 26 := by
  obtain ⟨P, hP⟩ := h
  by_contra hgt
  have hge : 27 ≤ K := by omega
  have hKr : (27 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hge
  have hid := rains_identity_7 hP
  have hA1 : 0 ≤ weightA P 1 := weightA_nonneg P 1
  have hpos : 0 ≤ (3 * (K : ℝ) - 16) * weightA P 1 := mul_nonneg (by linarith) hA1
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hneg : (K : ℝ) ^ 2 * (80 - 3 * (K : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg hKsq (by linarith)
  linarith

/-- **Rains Theorem 2 Bloch-Vector Bound at `K = 26`**:
Every `((7, 26, 2))_2` quantum code obeys `∑_{j=0}^6 ‖c⃗_j‖² ≤ 1 / 31`. -/
theorem rains_bloch_bound_26 (P : Matrix (QubitIdx 7) (QubitIdx 7) ℂ)
    (hP : IsQuantumCode 7 26 P) :
    ∑ j : Fin 7, blochNormSq P 26 j ≤ 1 / 31 := by
  have hid := rains_identity_7 hP
  have hA1 := weightA_one_eq_sum_bloch (P := P) (by decide : 26 ≠ 0)
  rw [hA1] at hid
  norm_num at hid
  linarith

/-! ### Partial-trace complement cubic identity & positivity -/

/-- Exact cubic identity for the scaled 1-qubit partial trace `T_j = 2 Tr_j(P)` of ANY
`((n+1, K, 2))_2` quantum code (`K > 0`): `T_j (T_j² - 2 T_j + (1 - ‖c⃗_j‖²) I) = 0`. -/
theorem scaledPartialTrace_cubic {n K : ℕ} {P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ}
    (hP : IsQuantumCode (n + 1) K P) (hK : K ≠ 0) (j : Fin (n + 1)) :
    let T := scaledPartialTrace j P
    T * (T * T - (2 : ℂ) • T + ((1 - blochNormSq P K j : ℝ) : ℂ) • 1) = 0 := by
  intro T
  apply tensorId_injective j
  simp only [tensorId_mul, tensorId_add, tensorId_sub, tensorId_smul, tensorId_one]
  have h0 : tensorId j (0 : Matrix (QubitIdx n) (QubitIdx n) ℂ) = 0 := by
    ext x y; simp [tensorId]
  rw [h0]
  set S : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ := tensorId j T
  have hS_dep : S = ∑ p : Fin 4, pauliMat (singleAt j p) * P * pauliMat (singleAt j p) :=
    (depolarize_eq_tensorId_partialTrace j P).symm
  have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  let c : Fin 3 → ℝ := fun p => pauliCoeff P (weight1Pauli j p) / (K : ℝ)
  let M : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ :=
    ∑ p : Fin 3, (c p : ℂ) • pauliMat (weight1Pauli j p)
  have hP_kl : ∀ p : Fin 3,
      P * pauliMat (weight1Pauli j p) * P = (c p : ℂ) • P := by
    intro p
    have hkl := hP.kl_exact (pauliWeight_weight1Pauli j p)
    have hdiv : (pauliCoeff P (weight1Pauli j p) : ℂ) = (K : ℂ) * (c p : ℂ) := by
      simp only [c, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hKne]
    rw [hdiv, ← smul_smul] at hkl
    exact smul_right_injective _ hKne hkl
  have hSP : S * P = (1 + M) * P := by
    rw [hS_dep, Finset.sum_mul, Fin.sum_univ_succ]
    have h0term : pauliMat (singleAt j 0) * P * pauliMat (singleAt j 0) * P = P := by
      have hs0 : singleAt j 0 = (0 : PauliStr (n + 1)) := by
        funext q; by_cases hq : q = j <;> simp [singleAt, hq]
      rw [hs0, pauliMat_zero, Matrix.one_mul, Matrix.mul_one, hP.idempotent]
    rw [h0term]
    have hrest : (∑ p : Fin 3, pauliMat (singleAt j p.succ) * P * pauliMat (singleAt j p.succ) * P) =
        M * P := by
      simp only [M, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      change pauliMat (weight1Pauli j p) * P * pauliMat (weight1Pauli j p) * P =
        (c p : ℂ) • pauliMat (weight1Pauli j p) * P
      calc pauliMat (weight1Pauli j p) * P * pauliMat (weight1Pauli j p) * P
          = pauliMat (weight1Pauli j p) * (P * pauliMat (weight1Pauli j p) * P) := by
              simp only [Matrix.mul_assoc]
        _ = pauliMat (weight1Pauli j p) * ((c p : ℂ) • P) := by rw [hP_kl p]
        _ = (c p : ℂ) • pauliMat (weight1Pauli j p) * P := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hrest, add_mul, Matrix.one_mul]
  have hSM : S * M = M * S := by
    simp only [M, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    exact tensorId_comm_singleAt j p.succ T
  have hMM : M * M = ((blochNormSq P K j : ℝ) : ℂ) • 1 := by
    have hmul_w1 : ∀ p q : Fin 3,
        pauliMat (weight1Pauli j p) * pauliMat (weight1Pauli j q) =
          pauli1Phase p.succ q.succ • pauliMat (singleAt j (pauli1Xor p.succ q.succ)) := by
      intro p q
      rw [pauliMat_mul]
      have hph : pauliPhase (weight1Pauli j p) (weight1Pauli j q) = pauli1Phase p.succ q.succ := by
        simp only [pauliPhase, weight1Pauli, singleAt]
        rw [Fin.prod_univ_succAbove _ j]
        simp only [Function.update_self]
        have h1 : (∏ i : Fin n, pauli1Phase
            (Function.update (0 : PauliStr (n + 1)) j p.succ (j.succAbove i))
            (Function.update (0 : PauliStr (n + 1)) j q.succ (j.succAbove i))) = 1 :=
          Finset.prod_eq_one fun i _ => by
            rw [Function.update_of_ne (Fin.succAbove_ne j i),
                Function.update_of_ne (Fin.succAbove_ne j i)]
            rfl
        rw [h1, mul_one]
      have hxr : pauliXor (weight1Pauli j p) (weight1Pauli j q) =
          singleAt j (pauli1Xor p.succ q.succ) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [pauliXor, weight1Pauli, singleAt]
        · simp [pauliXor, weight1Pauli, singleAt, hi, pauli1Xor_self]
      rw [hph, hxr]
    simp only [M, Fin.sum_univ_three, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hmul_w1, smul_smul]
    have h00 : pauli1Xor (1 : Fin 4) 1 = 0 := by decide
    have h11 : pauli1Xor (2 : Fin 4) 2 = 0 := by decide
    have h22 : pauli1Xor (3 : Fin 4) 3 = 0 := by decide
    have h01 : pauli1Xor (1 : Fin 4) 2 = 3 := by decide
    have h10 : pauli1Xor (2 : Fin 4) 1 = 3 := by decide
    have h02 : pauli1Xor (1 : Fin 4) 3 = 2 := by decide
    have h20 : pauli1Xor (3 : Fin 4) 1 = 2 := by decide
    have h12 : pauli1Xor (2 : Fin 4) 3 = 1 := by decide
    have h21 : pauli1Xor (3 : Fin 4) 2 = 1 := by decide
    have hp11 : pauli1Phase 1 1 = 1 := rfl
    have hp22 : pauli1Phase 2 2 = 1 := rfl
    have hp33 : pauli1Phase 3 3 = 1 := rfl
    have hp12 : pauli1Phase 1 2 = Complex.I := rfl
    have hp21 : pauli1Phase 2 1 = -Complex.I := rfl
    have hp13 : pauli1Phase 1 3 = -Complex.I := rfl
    have hp31 : pauli1Phase 3 1 = Complex.I := rfl
    have hp23 : pauli1Phase 2 3 = Complex.I := rfl
    have hp32 : pauli1Phase 3 2 = -Complex.I := rfl
    have hs0 : singleAt j (0 : Fin 4) = 0 := by
      funext q; by_cases hq : q = j <;> simp [singleAt, hq]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
      h00, h11, h22, h01, h10, h02, h20, h12, h21,
      hp11, hp22, hp33, hp12, hp21, hp13, hp31, hp23, hp32,
      hs0, pauliMat_zero, blochNormSq, Fin.sum_univ_three,
      Complex.ofReal_add, Complex.ofReal_pow, c]
    module
  have hQ_P : (S * S - (2 : ℂ) • S + ((1 - blochNormSq P K j : ℝ) : ℂ) • 1) * P = 0 := by
    have hSSP : S * S * P = (1 + (2 : ℂ) • M + ((blochNormSq P K j : ℝ) : ℂ) • 1) * P := by
      calc S * S * P = S * (S * P) := Matrix.mul_assoc _ _ _
        _ = S * ((1 + M) * P) := by rw [hSP]
        _ = (S + S * M) * P := by rw [← Matrix.mul_assoc, mul_add, Matrix.mul_one]
        _ = (S + M * S) * P := by rw [hSM]
        _ = S * P + M * (S * P) := by rw [add_mul, Matrix.mul_assoc]
        _ = (1 + M) * P + M * ((1 + M) * P) := by rw [hSP]
        _ = (1 + (2 : ℂ) • M + M * M) * P := by
              simp only [add_mul, mul_add, Matrix.one_mul, ← Matrix.mul_assoc, two_smul]
              abel
        _ = (1 + (2 : ℂ) • M + ((blochNormSq P K j : ℝ) : ℂ) • 1) * P := by rw [hMM]
    simp only [add_mul, sub_mul, Matrix.smul_mul, Matrix.one_mul, hSSP, hSP]
    simp only [smul_add, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    module
  let Q := S * S - (2 : ℂ) • S + ((1 - blochNormSq P K j : ℝ) : ℂ) • 1
  have hcomm_Q : ∀ p : Fin 4, Q * pauliMat (singleAt j p) = pauliMat (singleAt j p) * Q := by
    intro p
    have hcs : S * pauliMat (singleAt j p) = pauliMat (singleAt j p) * S :=
      tensorId_comm_singleAt j p T
    simp only [Q, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    have hcs2 : S * S * pauliMat (singleAt j p) = pauliMat (singleAt j p) * (S * S) := by
      rw [Matrix.mul_assoc, hcs, ← Matrix.mul_assoc, hcs, Matrix.mul_assoc]
    rw [hcs2, hcs]
  have hQS : Q * S = 0 := by
    rw [hS_dep, Finset.mul_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    calc Q * (pauliMat (singleAt j p) * P * pauliMat (singleAt j p))
        = (Q * pauliMat (singleAt j p)) * P * pauliMat (singleAt j p) := by
            simp only [Matrix.mul_assoc]
      _ = (pauliMat (singleAt j p) * Q) * P * pauliMat (singleAt j p) := by rw [hcomm_Q p]
      _ = pauliMat (singleAt j p) * (Q * P) * pauliMat (singleAt j p) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQ_P, Matrix.mul_zero, Matrix.zero_mul]
  have hSQ : S * Q = Q * S := by
    simp only [Q, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [hSQ, hQS]

/-- For ANY `((n+1, K, 2))_2` quantum code (`K > 0`), if `0 ≤ ρ` and `‖c⃗_j‖² ≤ ρ²`, then
`R_j(ρ) = (1 + ρ) I_{2^n} - 2 Tr_j(P)` is Hermitian positive semidefinite! -/
theorem scaledComplement_posSemidef {n K : ℕ}
    {P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ}
    (hP : IsQuantumCode (n + 1) K P) (hK : K ≠ 0) (j : Fin (n + 1))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : blochNormSq P K j ≤ ρ ^ 2) :
    (((1 + ρ : ℝ) : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) -
      scaledPartialTrace j P).PosSemidef := by
  have hTh : (scaledPartialTrace j P).IsHermitian := by
    rw [scaledPartialTrace, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (partialTrace_isHermitian j hP.hermitian).eq]
    simp
  exact posSemidef_sub_of_cubic hTh (scaledPartialTrace_cubic hP hK j) hρ hr

/-- Exact Pauli coefficients of `R_j(α) = α I - 2 Tr_j(P)`. -/
lemma pauliCoeff_scaledComplement {n : ℕ} (j : Fin (n + 1))
    (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (α : ℝ) (s : PauliStr n) :
    pauliCoeff ((α : ℂ) • 1 - scaledPartialTrace j P) s =
      (if s = 0 then α * (2 : ℝ) ^ n else 0) - 2 * pauliCoeff P (j.insertNth 0 s) := by
  simp only [pauliCoeff, sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, pauliMat_trace, Complex.sub_re]
  congr 1
  · by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]
      have h2 : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
      rw [h2, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp [hs]
  · simpa [pauliCoeff] using pauliCoeff_scaledPartialTrace j P s

/-- Exact weight-0 enumerator of `R_j(α) = α I_{2^n} - 2 Tr_j(P)`. -/
lemma weightA_scaledComplement_zero {n K : ℕ}
    {P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ}
    (hP : IsQuantumCode (n + 1) K P) (j : Fin (n + 1)) (α : ℝ) :
    weightA ((α : ℂ) • 1 - scaledPartialTrace j P) 0 = (α * (2 : ℝ) ^ n - 2 * (K : ℝ)) ^ 2 := by
  have hins0 : j.insertNth (α := fun _ => Fin 4) (0 : Fin 4) (0 : PauliStr n) = 0 := by
    funext q
    by_cases hq : q = j
    · subst hq; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
      simp
  rw [weightA, filter_pauliWeight_zero, Finset.sum_singleton, pauliCoeff_scaledComplement]
  simp [hins0, hP.pauliCoeff_zero]

lemma pauliWeight_insertNth_zero {n : ℕ} (j : Fin (n + 1)) (s : PauliStr n) :
    pauliWeight (j.insertNth (0 : Fin 4) s) = pauliWeight s := by
  simp only [pauliWeight]
  symm
  refine Finset.card_bij (fun (i : Fin n) _ => j.succAbove i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa [Fin.insertNth_apply_succAbove] using hi
  · intro i1 _ i2 _ h; exact j.succAbove_right_injective h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hqj : q ≠ j := by intro h; subst h; simp at hq
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqj
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
    simpa [Fin.insertNth_apply_succAbove] using hq

/-- Exact sum over `j : Fin (n + 1)` of weight-`w` (`w ≥ 1`) enumerators of `R_j(α)`:
`∑_j A_w(R_j(α)) = 4 * ((n + 1) - w) * A_w(P)`. -/
theorem sum_weightA_scaledComplement {n : ℕ}
    (P : Matrix (QubitIdx (n + 1)) (QubitIdx (n + 1)) ℂ) (α : ℝ) {w : ℕ} (hw : 1 ≤ w) :
    ∑ j : Fin (n + 1), weightA ((α : ℂ) • 1 - scaledPartialTrace j P) w =
      4 * (((n + 1) - w : ℕ) : ℝ) * weightA P w := by
  have hterm : ∀ (j : Fin (n + 1)) (s : PauliStr n), pauliWeight s = w →
      (pauliCoeff ((α : ℂ) • 1 - scaledPartialTrace j P) s) ^ 2 =
        4 * (pauliCoeff P (j.insertNth 0 s)) ^ 2 := by
    intro j s hs
    have hsne : s ≠ 0 := by
      intro h0; subst h0
      have : pauliWeight (0 : PauliStr n) = 0 := by simp [pauliWeight]
      omega
    rw [pauliCoeff_scaledComplement]
    simp only [hsne, ↓reduceIte]
    ring
  have hstep1 : ∑ j : Fin (n + 1), weightA ((α : ℂ) • 1 - scaledPartialTrace j P) w =
      4 * ∑ j : Fin (n + 1),
        ∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = w),
          (pauliCoeff P (j.insertNth 0 s)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [weightA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => hterm j s (Finset.mem_filter.mp hs).2
  rw [hstep1, mul_assoc]
  congr 1
  have hbij : ∀ j : Fin (n + 1),
      (∑ s ∈ (Finset.univ.filter fun s : PauliStr n => pauliWeight s = w),
        (pauliCoeff P (j.insertNth 0 s)) ^ 2) =
      ∑ t ∈ (Finset.univ.filter fun t : PauliStr (n + 1) => pauliWeight t = w),
        if t j = 0 then (pauliCoeff P t) ^ 2 else 0 := by
    intro j
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ => j.insertNth (0 : Fin 4) s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨by rw [pauliWeight_insertNth_zero, hs], by simp⟩
    · intro s1 _ s2 _ h
      funext i
      have := congr_fun h (j.succAbove i)
      simpa using this
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨j.removeNth t, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← pauliWeight_insertNth_zero j (j.removeNth t)]
        have heq : j.insertNth (0 : Fin 4) (j.removeNth t) = t := by
          rw [← ht.2]; exact Fin.insertNth_self_removeNth j t
        rw [heq, ht.1]
      · rw [← ht.2]; exact Fin.insertNth_self_removeNth j t
    · intro _ _; rfl
  simp_rw [hbij]
  rw [Finset.sum_comm, weightA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hwt : pauliWeight t = w := (Finset.mem_filter.mp ht).2
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun j : Fin (n + 1) => t j = 0).card = (n + 1) - w := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
      (p := fun j => t j = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hcomp
    have hne : (Finset.univ.filter fun j : Fin (n + 1) => ¬ t j = 0).card = w := hwt
    omega
  rw [hcard]

end OqpA49
