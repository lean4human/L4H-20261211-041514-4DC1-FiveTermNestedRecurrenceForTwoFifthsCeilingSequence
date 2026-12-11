import Mathlib

def wishpool_target_prop : Prop :=
  let ceilingSequence : ℤ → ℤ := fun n => ⌈(2 : ℚ) * (n : ℚ) / 5⌉
  ∃ (s : Fin 5 → ℤ) (a : Fin 5 → Fin 2 → ℤ) (nu : ℤ) (c : ℕ)
      (initial : Fin c → ℤ),
    let outerIndex (R : ℤ → ℤ) (n : ℤ) (i : Fin 5) : ℤ :=
      n - s i - Finset.sum Finset.univ (fun j : Fin 2 => R (n - a i j))
    let follows (R : ℤ → ℤ) : Prop :=
      (∀ j : Fin c, R ((j.val : ℤ) + 1) = initial j) ∧
        (∀ n : ℤ, (c : ℤ) < n →
          (∀ (i : Fin 5) (j : Fin 2), 0 < n - a i j ∧ n - a i j < n) ∧
          (∀ i : Fin 5, 0 < outerIndex R n i ∧ outerIndex R n i < n) ∧
          R n = Finset.sum Finset.univ (fun i : Fin 5 => R (outerIndex R n i)) + nu)
    0 < c ∧
      (∀ (i : Fin 5) (j : Fin 2), 0 < a i j) ∧
      (∀ j : Fin c, 0 < initial j) ∧
      follows ceilingSequence ∧
      (∀ R : ℤ → ℤ, follows R → ∀ n : ℤ, 0 < n → R n = ceilingSequence n)
