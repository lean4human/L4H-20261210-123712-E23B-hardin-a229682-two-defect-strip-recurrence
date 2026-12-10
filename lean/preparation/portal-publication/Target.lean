import Mathlib

/-- The eight diagonal and antidiagonal bonds between two successive rows. -/
def hardinA229682Bonds : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)}

/-- Count monochromatic bonds from the current row through its successors. -/
def hardinA229682Tail : (Fin 5 → Fin 3) → List (Fin 5 → Fin 3) → ℕ
  | _, [] => 0
  | r, s :: rs =>
      (hardinA229682Bonds.filter fun e => r e.1 = s e.2).card + hardinA229682Tail s rs

def hardinA229682Defects : List (Fin 5 → Fin 3) → ℕ
  | [] => 0
  | r :: rs => hardinA229682Tail r rs

/-- Each smaller colour has appeared at an earlier cell. -/
def hardinA229682Canonical {C : Type*} [LT C] {k : ℕ} (f : C → Fin k) : Prop :=
  ∀ i b, b < f i → ∃ j, j < i ∧ f j = b

/-- The literal count, using the row-major order induced by finProdFinEquiv. -/
def hardinA229682Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun f : Fin n × Fin 5 → Fin 3 =>
    @hardinA229682Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f) :=
    fun _ => by unfold hardinA229682Canonical; infer_instance
  (Finset.univ.filter fun f : Fin n × Fin 5 → Fin 3 =>
    hardinA229682Defects (List.ofFn fun i j => f (i, j)) = 2 ∧
    (@hardinA229682Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f)).card

/-- The empirical recurrence in OEIS A229682 at each index n + 14. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (hardinA229682Count (n + 14) : ℤ) =
      45 * hardinA229682Count (n + 13) - 675 * hardinA229682Count (n + 12) +
      2565 * hardinA229682Count (n + 11) + 25272 * hardinA229682Count (n + 10) -
      211410 * hardinA229682Count (n + 9) + 3805380 * hardinA229682Count (n + 7) -
      8188128 * hardinA229682Count (n + 6) - 14959080 * hardinA229682Count (n + 5) +
      70858800 * hardinA229682Count (n + 4) - 85030560 * hardinA229682Count (n + 3) +
      34012224 * hardinA229682Count (n + 2)
