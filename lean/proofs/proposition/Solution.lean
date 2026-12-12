-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA229682Strip

open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

private theorem hardinA229682Tail_eq (r : Fin 5 → Fin 3) (rs : List (Fin 5 → Fin 3)) :
    hardinA229682Tail r rs =
      tailDefects HardinA203980StripData.horizontal HardinA203980StripData.between r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons s rs ih =>
      simp only [hardinA229682Tail, tailDefects, bondDefects, hardinA229682Bonds,
        HardinA203980StripData.horizontal, HardinA203980StripData.between,
        Finset.filter_empty, Finset.card_empty, Nat.add_zero, ih]

private theorem hardinA229682Defects_eq (rs : List (Fin 5 → Fin 3)) :
    hardinA229682Defects rs =
      defects HardinA203980StripData.horizontal HardinA203980StripData.between rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      simp only [hardinA229682Defects, defects, bondDefects,
        HardinA203980StripData.horizontal, Finset.filter_empty, Finset.card_empty,
        Nat.zero_add, hardinA229682Tail_eq]

private theorem hardinA229682Canonical_iff {C : Type*} [LT C] {k : ℕ}
    (f : C → Fin k) : hardinA229682Canonical f ↔ Canonical f := by
  unfold hardinA229682Canonical Canonical
  first
  | rfl
  | simp only [forall_comm, and_comm, eq_comm] <;> rfl
  | constructor <;> intro canonical <;> (repeat' intro) <;> grind

private theorem hardinA229682Count_eq (n : ℕ) :
    hardinA229682Count n = HardinA229682Strip.a n := by
  unfold hardinA229682Count HardinA229682Strip.a
  apply congrArg Finset.card
  refine Finset.ext fun f => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    hardinA229682Defects_eq, hardinA229682Canonical_iff]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardinA229682Count_eq] using HardinA229682Strip.result n
