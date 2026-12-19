import Mathlib
import Target

private lemma mat1_list_prod_apply (L : List (Matrix (Fin 1) (Fin 1) ℂ)) :
    L.prod 0 0 = (L.map (fun M => M 0 0)).prod := by
  induction L with
  | nil => simp
  | cons M L ih =>
    simp [Matrix.mul_apply, ih]

private lemma mat1_ofFn_prod_trace {N : ℕ} (f : Fin N → Matrix (Fin 1) (Fin 1) ℂ) :
    (List.ofFn f).prod.trace = ∏ j : Fin N, f j 0 0 := by
  rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, mat1_list_prod_apply,
    List.map_ofFn, List.prod_ofFn]
  rfl

private lemma finRotate_val_lt {N : ℕ} (hN : 4 ≤ N) (i : Fin N) (hi : i.val + 1 < N) :
    (finRotate N i).val = i.val + 1 := by
  have : NeZero N := ⟨by omega⟩
  have h1 : (finRotate N i) = i + 1 := by simp
  rw [h1, Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hi]

private lemma degree_ge_two_of_mem_span {σ : Type*}
    {S : Set (MvPolynomial σ ℂ)}
    (hS : ∀ g ∈ S, ∀ e ∈ g.support, Finsupp.sum e (fun _ k => k) = 2)
    {h : MvPolynomial σ ℂ} (hh : h ∈ Ideal.span S) :
    ∀ e ∈ h.support, 2 ≤ Finsupp.sum e (fun _ k => k) := by
  classical
  refine Submodule.span_induction (p := fun h _ => ∀ e ∈ h.support, 2 ≤ Finsupp.sum e (fun _ k => k))
    ?_ ?_ ?_ ?_ hh
  · intro g hg e he
    exact le_of_eq (hS g hg e he).symm
  · intro e he
    simp at he
  · intro x y _ _ hx hy e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
    · exact hx e h1
    · exact hy e h2
  · intro p x _ hx e he
    rw [smul_eq_mul] at he
    have hmul := MvPolynomial.support_mul p x he
    rcases Finset.mem_add.mp hmul with ⟨e1, he1, e2, he2, rfl⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    have h2 := hx e2 he2
    omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨M, hM⟩ := h 1 2 (by omega) (by omega)
  let N : ℕ := max M 4
  have hNpos : 0 < N := by omega
  have hMN : M ≤ N := le_max_left M 4
  have hN4 : 4 ≤ N := le_max_right M 4
  have hEq := hM N hNpos hMN
  dsimp only at hEq
  let Word := Fin N → Fin 2
  let rotateRel : Word → Word → Prop := fun u v => v = u ∘ finRotate N
  let CyclicWord := Quot rotateRel
  let w1 : Word := fun i => if i.val = 0 ∨ i.val = 1 then 1 else 0
  let w2 : Word := fun i => if i.val = 0 ∨ i.val = 2 then 1 else 0
  let c1 : CyclicWord := Quot.mk rotateRel w1
  let c2 : CyclicWord := Quot.mk rotateRel w2
  have hc : c1 ≠ c2 := by
    let adjOnes : Word → ℕ := fun w =>
      (Finset.univ.filter (fun i : Fin N => w i = 1 ∧ w (finRotate N i) = 1)).card
    have hadj : ∀ u v : Word, rotateRel u v → adjOnes u = adjOnes v := by
      intro u v huv
      subst huv
      dsimp only [adjOnes]
      symm
      refine Finset.card_equiv (finRotate N) ?_
      intro i
      simp [Function.comp]
    let inv : CyclicWord → ℕ := Quot.lift adjOnes hadj
    intro hce
    have hinv : inv c1 = inv c2 := congrArg inv hce
    dsimp only [inv, c1, c2, adjOnes] at hinv
    have h1 : 0 < (Finset.univ.filter (fun i : Fin N => w1 i = 1 ∧ w1 (finRotate N i) = 1)).card := by
      refine Finset.card_pos.mpr ⟨⟨0, hNpos⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr0 : (finRotate N ⟨0, hNpos⟩).val = 1 :=
        finRotate_val_lt hN4 ⟨0, hNpos⟩ (by dsimp; omega)
      simp only [w1, hr0, true_or, or_true, ite_true, and_self]
    have h2 : (Finset.univ.filter (fun i : Fin N => w2 i = 1 ∧ w2 (finRotate N i) = 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hboth
      rcases hboth with ⟨hi1, hi2⟩
      have hival : i.val = 0 ∨ i.val = 2 := by
        by_contra hne
        simp [w2, hne] at hi1
      rcases hival with h0 | h2v
      · have hr : (finRotate N i).val = 1 := by
          have := finRotate_val_lt hN4 i (by omega)
          omega
        simp only [w2, hr] at hi2
        norm_num at hi2
      · have hr : (finRotate N i).val = 3 := by
          have := finRotate_val_lt hN4 i (by omega)
          omega
        simp only [w2, hr] at hi2
        norm_num at hi2
    omega
  let traceImage : Set (CyclicWord → ℂ) :=
    { t | ∃ A : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ,
        ∀ w : Word, t (Quot.mk rotateRel w) =
          ((List.ofFn fun j => A (w j)).prod).trace }
  let f : MvPolynomial CyclicWord ℂ := MvPolynomial.X c1 - MvPolynomial.X c2
  have hfI : f ∈ MvPolynomial.vanishingIdeal ℂ traceImage := by
    simp only [MvPolynomial.vanishingIdeal]
    intro t ht
    rcases ht with ⟨A, hA⟩
    simp only [f, map_sub, MvPolynomial.aeval_X, sub_eq_zero]
    rw [hA w1, hA w2, mat1_ofFn_prod_trace, mat1_ofFn_prod_trace]
    let i1 : Fin N := ⟨1, by omega⟩
    let i2 : Fin N := ⟨2, by omega⟩
    refine Fintype.prod_equiv (Equiv.swap i1 i2) _ _ ?_
    intro j
    congr 1
    by_cases hj1 : j = i1
    · subst hj1
      simp [w1, w2, i1, i2]
    · by_cases hj2 : j = i2
      · subst hj2
        simp [w1, w2, i1, i2]
      · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
        have hv1 : j.val ≠ 1 := fun hv => hj1 (Fin.ext hv)
        have hv2 : j.val ≠ 2 := fun hv => hj2 (Fin.ext hv)
        simp [w1, w2, hv1, hv2]
  rw [← hEq] at hfI
  have hdeg := degree_ge_two_of_mem_span (fun g hg => hg.2) hfI
  have hmem : Finsupp.single c1 1 ∈ f.support := by
    classical
    rw [MvPolynomial.mem_support_iff]
    have hne : Finsupp.single c2 (1 : ℕ) ≠ Finsupp.single c1 (1 : ℕ) := by
      intro heq
      have := congrArg (fun m : CyclicWord →₀ ℕ => m c1) heq
      simp [hc.symm] at this
    rw [show f = MvPolynomial.X c1 - MvPolynomial.X c2 from rfl, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    simp [hne]
  have hle := hdeg (Finsupp.single c1 1) hmem
  simp at hle
