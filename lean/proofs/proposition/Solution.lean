import Target

private def Isgur.B (n : ℤ) : ℤ := ⌈(2 : ℚ) * (n : ℚ) / 5⌉

private theorem Isgur.shift (n k : ℤ) : Isgur.B (n + 5 * k) = Isgur.B n + 2 * k := by
  unfold Isgur.B
  have h : (2 : ℚ) * ((n + 5 * k : ℤ) : ℚ) / 5 =
      (2 : ℚ) * (n : ℚ) / 5 + ((2 * k : ℤ) : ℚ) := by
    push_cast
    ring
  rw [h, Int.ceil_add_intCast]

private def Isgur.window (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range 5, Isgur.B (x + (j : ℤ))

private theorem Isgur.window_step (x : ℤ) : Isgur.window (x + 1) = Isgur.window x + 2 := by
  simp only [Isgur.window, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  have h := Isgur.shift x 1
  norm_num at h
  rw [show x + 1 + 1 = x + 2 by omega, show x + 1 + 2 = x + 3 by omega,
    show x + 1 + 3 = x + 4 by omega, show x + 1 + 4 = x + 5 by omega, h]
  omega

private theorem Isgur.window_linear (x : ℤ) : Isgur.window x = 2 * x + 6 := by
  induction x using Int.induction_on with
  | zero => norm_num [Isgur.window, Finset.sum_range_succ, Isgur.B]
  | succ x ih => rw [Isgur.window_step, ih]; omega
  | pred x ih =>
    have h := Isgur.window_step (-(x : ℤ) - 1)
    rw [sub_add_cancel] at h
    omega

private def Isgur.outer (s : Fin 5 → ℤ) (a : Fin 5 → Fin 2 → ℤ) (n : ℤ) (i : Fin 5) : ℤ :=
  n - s i - ∑ j : Fin 2, Isgur.B (n - a i j)

private theorem Isgur.outer_shift (s : Fin 5 → ℤ) (a : Fin 5 → Fin 2 → ℤ) (n k : ℤ)
    (i : Fin 5) : Isgur.outer s a (n + 5 * k) i = Isgur.outer s a n i + k := by
  unfold Isgur.outer
  simp only [Fin.sum_univ_two, show ∀ l : ℤ, n + 5 * k - l = n - l + 5 * k by intro l; ring,
    Isgur.shift]
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  dsimp only [wishpool_target_prop] at h
  obtain ⟨s, a, ν, c, initial, hc, ha, hi, hB, hu⟩ := h
  have recur (n : ℤ) (hn : (c : ℤ) < n) :
      Isgur.B n = (∑ i : Fin 5, Isgur.B (Isgur.outer s a n i)) + ν :=
    (hB.2 n hn).2.2
  let sumAt (n : ℤ) := ∑ j ∈ Finset.range 5, Isgur.B (n + 5 * (j : ℤ))
  have hsum (n : ℤ) (hn : (c : ℤ) < n) :
      sumAt n = 2 * (∑ i : Fin 5, (Isgur.outer s a n i + 3)) + 5 * ν := by
    unfold sumAt
    calc
      _ = ∑ j ∈ Finset.range 5, ((∑ i : Fin 5, Isgur.B (Isgur.outer s a n i + (j : ℤ))) + ν) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [recur _ (by omega)]
        simp only [Isgur.outer_shift]
      _ = (∑ i : Fin 5, Isgur.window (Isgur.outer s a n i)) + 5 * ν := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        norm_num [Isgur.window]
      _ = _ := by
        simp only [Isgur.window_linear, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
  let k : ℤ := (c : ℤ) + 1
  let n : ℤ := 5 * k
  have hn : (c : ℤ) < n := by
    dsimp [n, k]
    omega
  have hBdiff : Isgur.B (n + 1) = Isgur.B n + 1 := by
    have h0 := Isgur.shift 0 k
    have h1 := Isgur.shift 1 k
    rw [zero_add, show Isgur.B 0 = 0 by norm_num [Isgur.B], zero_add] at h0
    rw [show Isgur.B 1 = 1 by norm_num [Isgur.B]] at h1
    change Isgur.B (5 * k + 1) = Isgur.B (5 * k) + 1
    rw [add_comm (5 * k) 1, h1, h0]
    ring
  have hdiff : sumAt (n + 1) = sumAt n + 5 := by
    unfold sumAt
    simp only [Isgur.shift, hBdiff, add_right_comm (Isgur.B n) 1]
    rw [Finset.sum_add_distrib]
    norm_num
  have h₀ := hsum n hn
  have h₁ := hsum (n + 1) (by omega)
  omega
