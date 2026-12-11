import Mathlib

def wishpool_target_prop : Prop :=
  ∀ D d : ℕ, 0 < D → 0 < d →
    ∃ M : ℕ, ∀ N : ℕ, 0 < N → M ≤ N →
      let Word := Fin N → Fin d
      let rotateRel : Word → Word → Prop := fun u v => v = u ∘ finRotate N
      let CyclicWord := Quot rotateRel
      let traceImage : Set (CyclicWord → ℂ) :=
        { t | ∃ A : Fin d → Matrix (Fin D) (Fin D) ℂ,
            ∀ w : Word, t (Quot.mk rotateRel w) =
              ((List.ofFn fun j => A (w j)).prod).trace }
      let I := MvPolynomial.vanishingIdeal ℂ traceImage
      Ideal.span { f : MvPolynomial CyclicWord ℂ |
        f ∈ I ∧ ∀ e ∈ f.support, Finsupp.sum e (fun _ k => k) = 2 } = I
