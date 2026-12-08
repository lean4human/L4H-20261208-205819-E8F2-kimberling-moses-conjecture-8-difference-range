import Target

-- Complement enumeration in seven-integer blocks, adapted from the pinned
-- KimberlingMosesConjectures14To16.lean, lines 26–94.
private def blockA (d : ℕ → ℕ) (q : ℕ) : ℕ := 7 * q + d q

private def blockB (d : ℕ → ℕ) (t : ℕ) : ℕ :=
  7 * (t / 6) + t % 6 + 1 + (if d (t / 6) ≤ t % 6 + 1 then 1 else 0)

private theorem block_b (d : ℕ → ℕ) (q r : ℕ) (hr : r < 6) :
    blockB d (6 * q + r) = 7 * q + r + 1 + (if d q ≤ r + 1 then 1 else 0) := by
  have hq : (6 * q + r) / 6 = q := by omega
  have hm : (6 * q + r) % 6 = r := by omega
  simp only [blockB, hq, hm]

private theorem block_a_bounds (d : ℕ → ℕ) (hd : ∀ q, 2 ≤ d q ∧ d q ≤ 7) (q : ℕ) :
    7 * q < blockA d q ∧ blockA d q ≤ 7 * (q + 1) := by
  have := hd q
  unfold blockA
  omega

private theorem block_b_bounds (d : ℕ → ℕ) (t : ℕ) :
    7 * (t / 6) < blockB d t ∧ blockB d t ≤ 7 * (t / 6 + 1) := by
  unfold blockB
  split <;> omega

private theorem block_a_mono (d : ℕ → ℕ) (hd : ∀ q, 2 ≤ d q ∧ d q ≤ 7) :
    StrictMono (blockA d) := by
  intro q r hqr
  have := (block_a_bounds d hd q).2
  have := (block_a_bounds d hd r).1
  omega

private theorem block_b_mono (d : ℕ → ℕ) : StrictMono (blockB d) := by
  intro t u htu
  have hq : t / 6 ≤ u / 6 := by omega
  rcases eq_or_lt_of_le hq with heq | hlt
  · have hr : t % 6 < u % 6 := by omega
    unfold blockB
    rw [heq]
    split <;> split <;> omega
  · have := (block_b_bounds d t).2
    have := (block_b_bounds d u).1
    omega

private theorem block_disjoint (d : ℕ → ℕ) (hd : ∀ q, 2 ≤ d q ∧ d q ≤ 7) (q t : ℕ) :
    blockA d q ≠ blockB d t := by
  intro heq
  have ha := block_a_bounds d hd q
  have hb := block_b_bounds d t
  have hq : t / 6 = q := by omega
  unfold blockA blockB at heq
  rw [hq] at heq
  split at heq <;> omega

private theorem block_covers (d : ℕ → ℕ) (hd : ∀ q, 2 ≤ d q ∧ d q ≤ 7)
    (x : ℕ) (hx : 0 < x) :
    (∃ q, blockA d q = x) ∨ (∃ t, blockB d t = x) := by
  let q := (x - 1) / 7
  let s := (x - 1) % 7 + 1
  have hs : 1 ≤ s ∧ s ≤ 7 := by dsimp [s]; omega
  have hx' : 7 * q + s = x := by dsimp [q, s]; omega
  have hq := hd q
  rcases lt_trichotomy s (d q) with hlt | heq | hgt
  · right
    refine ⟨6 * q + (s - 1), ?_⟩
    rw [block_b d q (s - 1) (by omega), ite_eq_right (by omega)]
    omega
  · exact Or.inl ⟨q, by simpa only [blockA, heq] using hx'⟩
  · right
    refine ⟨6 * q + (s - 2), ?_⟩
    rw [block_b d q (s - 2) (by omega), ite_eq_left (by omega)]
    omega

/-- The position omitted from B in the nth block. -/
private def offsetOnePosition (n : ℕ) : ℕ :=
  if n % 3 = 0 then 3
  else if n % 3 = 1 then 7 - offsetOnePosition (n / 3)
  else 7 - offsetOnePosition (2 * (n / 3) + 1)
termination_by n
decreasing_by all_goals omega

private theorem offsetOnePosition_bounds (n : ℕ) :
    3 ≤ offsetOnePosition n ∧ offsetOnePosition n ≤ 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [offsetOnePosition]
    split
    · omega
    · split
      · have := ih (n / 3) (by omega)
        omega
      · have := ih (2 * (n / 3) + 1) (by omega)
        omega

private theorem offsetOnePosition_zero (q : ℕ) :
    offsetOnePosition (3 * q) = 3 := by
  rw [offsetOnePosition, ite_eq_left (by omega)]

private theorem offsetOnePosition_one (q : ℕ) :
    offsetOnePosition (3 * q + 1) = 7 - offsetOnePosition q := by
  rw [offsetOnePosition, ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2
  omega

private theorem offsetOnePosition_two (q : ℕ) :
    offsetOnePosition (3 * q + 2) = 7 - offsetOnePosition (2 * q + 1) := by
  rw [offsetOnePosition, ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2
  omega

private theorem offsetOnePosition_block_bounds (n : ℕ) :
    2 ≤ offsetOnePosition n ∧ offsetOnePosition n ≤ 7 := by
  have := offsetOnePosition_bounds n
  omega

private theorem offsetOneEquation (n : ℕ) :
    blockA offsetOnePosition n =
      blockB offsetOnePosition (2 * n) + blockB offsetOnePosition (4 * n) + 1 := by
  let q := n / 3
  have h : n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := by
    dsimp [q]
    omega
  rcases h with h | h | h
  · rw [h, show 2 * (3 * q) = 6 * q + 0 by omega,
      show 4 * (3 * q) = 6 * (2 * q) + 0 by omega,
      block_b _ q 0 (by decide), block_b _ (2 * q) 0 (by decide),
      ite_eq_right (by have := offsetOnePosition_bounds q; omega),
      ite_eq_right (by have := offsetOnePosition_bounds (2 * q); omega)]
    unfold blockA
    rw [offsetOnePosition_zero]
    omega
  · rw [h, show 2 * (3 * q + 1) = 6 * q + 2 by omega,
      show 4 * (3 * q + 1) = 6 * (2 * q) + 4 by omega,
      block_b _ q 2 (by decide), block_b _ (2 * q) 4 (by decide),
      ite_eq_left (show offsetOnePosition (2 * q) ≤ 4 + 1 by
        have := offsetOnePosition_bounds (2 * q)
        omega)]
    unfold blockA
    rw [offsetOnePosition_one]
    have := offsetOnePosition_bounds q
    split <;> omega
  · rw [h, show 2 * (3 * q + 2) = 6 * q + 4 by omega,
      show 4 * (3 * q + 2) = 6 * (2 * q + 1) + 2 by omega,
      block_b _ q 4 (by decide), block_b _ (2 * q + 1) 2 (by decide),
      ite_eq_left (show offsetOnePosition q ≤ 4 + 1 by
        have := offsetOnePosition_bounds q
        omega)]
    unfold blockA
    rw [offsetOnePosition_two]
    have := offsetOnePosition_bounds (2 * q + 1)
    split <;> omega

private theorem offsetOneSolutionExists :
    KimberlingMosesEightOffsetOne (blockA offsetOnePosition) (blockB offsetOnePosition) := by
  refine ⟨block_a_mono _ offsetOnePosition_block_bounds, block_b_mono _,
    fun i => (Nat.zero_le _).trans_lt (block_a_bounds _ offsetOnePosition_block_bounds i).1,
    fun j => (Nat.zero_le _).trans_lt (block_b_bounds _ j).1,
    block_disjoint _ offsetOnePosition_block_bounds, block_covers _ offsetOnePosition_block_bounds,
    ?_, offsetOneEquation⟩
  change 1 + (if offsetOnePosition 0 ≤ 1 then 1 else 0) = 1
  rw [ite_eq_right (by have := offsetOnePosition_bounds 0; omega)]

/-- Table 3 gives a(0) = 3 and a(1) = 11 for this complementary pair. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have equality := claim _ _ offsetOneSolutionExists
  have gap : (8 : ℤ) ∈ Set.range
      (fun n : ℕ => (blockA offsetOnePosition (n + 1) : ℤ) - blockA offsetOnePosition n) :=
    ⟨0, by
      change (blockA offsetOnePosition 1 : ℤ) - blockA offsetOnePosition 0 = 8
      simp [blockA, offsetOnePosition]⟩
  rw [equality] at gap
  exact (by decide : (8 : ℤ) ∉ ({1, 2, 3, 4, 5} : Set ℤ)) gap
