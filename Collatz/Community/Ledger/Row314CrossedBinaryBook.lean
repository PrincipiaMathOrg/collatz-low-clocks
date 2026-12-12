import Collatz.Community.Ledger.Row314PublicPairedContacts
import Collatz.Community.Ledger.Original54CrossedRank

namespace CollatzConjecture.Row314CrossedBinaryBook

open ThreeLowPairRank (Q)
open Original54CrossedRank (Swapped)
open private join_eq from Collatz.Community.Ledger.Row314PublicPairedContacts
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

abbrev p (t : ℕ) := 41566413641+77309411328*t
abbrev buyer (t : ℕ) := 9*p t+1
abbrev helper (t : ℕ) := 2*p t

structure Cell where
  residue : ℕ
  bits : ℕ

private def formA (c : Cell) : TriplingLowerAffineForm :=
  ⟨buyer c.residue,695784701952*2^c.bits⟩
private def formC (c : Cell) : TriplingLowerAffineForm :=
  ⟨helper c.residue,154618822656*2^c.bits⟩

private def valid (c : Cell) : Bool := decide (
  0<(formA c).seed ∧ 0<(formC c).seed ∧ c.bits≤12 ∧
  (formA c).upper.Joins (formC c) (33+c.bits) (34+c.bits) ∧
  (formA c).Joins (formC c).upper (33+c.bits) (34+c.bits))

private def part0 : List Cell := [⟨1,3⟩,⟨15,4⟩,⟨19,5⟩,⟨26,5⟩,⟨34,6⟩,⟨43,6⟩,⟨6,7⟩,⟨59,7⟩,⟨82,7⟩,⟨8,8⟩,⟨27,8⟩,⟨102,8⟩,⟨114,8⟩,⟨50,9⟩,⟨150,9⟩,⟨200,9⟩,⟨285,9⟩,⟨347,9⟩,⟨422,9⟩,⟨7,10⟩]
private theorem part0_sound : part0.all valid = true := by decide +kernel

private def part1 : List Cell := [⟨48,10⟩,⟨157,10⟩,⟨178,10⟩,⟨278,10⟩,⟨294,10⟩,⟨328,10⟩,⟨453,10⟩,⟨494,10⟩,⟨731,10⟩,⟨808,10⟩,⟨22,11⟩,⟨160,11⟩,⟨163,11⟩,⟨263,11⟩,⟨342,11⟩,⟨349,11⟩,⟨522,11⟩,⟨604,11⟩,⟨709,11⟩,⟨1064,11⟩]
private theorem part1_sound : part1.all valid = true := by decide +kernel

private def part2 : List Cell := [⟨1096,11⟩,⟨1143,11⟩,⟨1328,11⟩,⟨1437,11⟩,⟨1496,11⟩,⟨1574,11⟩,⟨1774,11⟩,⟨1970,11⟩,⟨2011,11⟩,⟨118,12⟩,⟨197,12⟩,⟨434,12⟩,⟨552,12⟩,⟨828,12⟩,⟨834,12⟩,⟨837,12⟩,⟨861,12⟩,⟨925,12⟩,⟨1034,12⟩,⟨1062,12⟩]
private theorem part2_sound : part2.all valid = true := by decide +kernel

private def part3 : List Cell := [⟨1189,12⟩,⟨1192,12⟩,⟨1262,12⟩,⟨1603,12⟩,⟨1725,12⟩,⟨1799,12⟩,⟨1902,12⟩,⟨2254,12⟩,⟨2315,12⟩,⟨2439,12⟩,⟨2582,12⟩,⟨2679,12⟩,⟨2794,12⟩,⟨2864,12⟩,⟨3164,12⟩,⟨3504,12⟩,⟨3547,12⟩,⟨3656,12⟩,⟨3744,12⟩,⟨3747,12⟩]
private theorem part3_sound : part3.all valid = true := by decide +kernel

private def part4 : List Cell := [⟨3856,12⟩,⟨3926,12⟩,⟨4056,12⟩]
private theorem part4_sound : part4.all valid = true := by decide +kernel

def book : List Cell := part0 ++ part1 ++ part2 ++ part3 ++ part4
private theorem checked : book.all valid=true := by
  simp only [book,List.all_append,part0_sound,part1_sound,part2_sound,part3_sound,part4_sound,Bool.and_self]

def Covered (t : ℕ) : Prop := ∃ c∈book, t%2^c.bits=c.residue

/-- The finite window is a complete period for every cell in the book. -/
theorem periodic (t : ℕ) : Covered (t%4096) ↔ Covered t := by
  have eq {c : Cell} (mem : c∈book) : (t%4096)%2^c.bits=t%2^c.bits := by
    have h := of_decide_eq_true (List.all_eq_true.mp checked c mem)
    exact Nat.mod_mod_of_dvd t (show 2^c.bits ∣ 2^12 from pow_dvd_pow 2 h.2.2.1)
  constructor <;> rintro ⟨c,hc,hit⟩ <;> refine ⟨c,hc,?_⟩
  · rwa [eq hc] at hit
  · rwa [eq hc]

def accepted (t : ℕ) : Bool := book.any (fun c => decide (t%2^c.bits=c.residue))
theorem accepted_iff (t : ℕ) : accepted t=true ↔ Covered t := by
  simp [accepted,Covered,List.any_eq_true]

private def countBlock (s n : ℕ) := ((List.range' s n).filter accepted).length
private theorem combine {s n a b : ℕ} (left : countBlock s n=a) (right : countBlock (s+n) n=b) :
    countBlock s (n+n)=a+b := by
  unfold countBlock at *
  rw [←List.range'_append_1,List.filter_append,List.length_append,left,right]

private theorem block0 : countBlock 0 128 = 48 := by decide +kernel
private theorem block1 : countBlock 128 128 = 46 := by decide +kernel
private theorem block2 : countBlock 256 128 = 51 := by decide +kernel
private theorem block3 : countBlock 384 128 = 43 := by decide +kernel
private theorem block4 : countBlock 512 128 = 47 := by decide +kernel
private theorem block5 : countBlock 640 128 = 43 := by decide +kernel
private theorem block6 : countBlock 768 128 = 50 := by decide +kernel
private theorem block7 : countBlock 896 128 = 41 := by decide +kernel
private theorem block8 : countBlock 1024 128 = 51 := by decide +kernel
private theorem block9 : countBlock 1152 128 = 46 := by decide +kernel
private theorem block10 : countBlock 1280 128 = 49 := by decide +kernel
private theorem block11 : countBlock 1408 128 = 44 := by decide +kernel
private theorem block12 : countBlock 1536 128 = 46 := by decide +kernel
private theorem block13 : countBlock 1664 128 = 44 := by decide +kernel
private theorem block14 : countBlock 1792 128 = 48 := by decide +kernel
private theorem block15 : countBlock 1920 128 = 42 := by decide +kernel
private theorem block16 : countBlock 2048 128 = 47 := by decide +kernel
private theorem block17 : countBlock 2176 128 = 46 := by decide +kernel
private theorem block18 : countBlock 2304 128 = 52 := by decide +kernel
private theorem block19 : countBlock 2432 128 = 43 := by decide +kernel
private theorem block20 : countBlock 2560 128 = 48 := by decide +kernel
private theorem block21 : countBlock 2688 128 = 44 := by decide +kernel
private theorem block22 : countBlock 2816 128 = 47 := by decide +kernel
private theorem block23 : countBlock 2944 128 = 40 := by decide +kernel
private theorem block24 : countBlock 3072 128 = 50 := by decide +kernel
private theorem block25 : countBlock 3200 128 = 43 := by decide +kernel
private theorem block26 : countBlock 3328 128 = 49 := by decide +kernel
private theorem block27 : countBlock 3456 128 = 46 := by decide +kernel
private theorem block28 : countBlock 3584 128 = 46 := by decide +kernel
private theorem block29 : countBlock 3712 128 = 45 := by decide +kernel
private theorem block30 : countBlock 3840 128 = 48 := by decide +kernel
private theorem block31 : countBlock 3968 128 = 43 := by decide +kernel

/-- Exactly 1476 of all 4096 binary residues of this physical progression pass the book. -/
theorem tally : ((List.range 4096).filter accepted).length = 1476 := by
  rw [List.range_eq_range']
  exact (combine (combine (combine (combine (combine block0 block1) (combine block2 block3)) (combine (combine block4 block5) (combine block6 block7))) (combine (combine (combine block8 block9) (combine block10 block11)) (combine (combine block12 block13) (combine block14 block15)))) (combine (combine (combine (combine block16 block17) (combine block18 block19)) (combine (combine block20 block21) (combine block22 block23))) (combine (combine (combine block24 block25) (combine block26 block27)) (combine (combine block28 block29) (combine block30 block31)))))

theorem contacts {t : ℕ} (hit : Covered t) : ∃ j,
    shortcutStep^[j] (9*buyer t-1) = shortcutStep^[j+1] (helper t) ∧
    shortcutStep^[j] (buyer t) = shortcutStep^[j+1] (9*helper t-1) := by
  obtain ⟨c,mem,cong⟩ := hit
  obtain ⟨apos,cpos,_,hi,lo⟩ := of_decide_eq_true (List.all_eq_true.mp checked c mem)
  let z := t/2^c.bits
  have addr : t=c.residue+2^c.bits*z := by
    rw [←cong]; exact (Nat.mod_add_div _ _).symm
  have aa : (formA c).value z=buyer t := by
    rw [addr]; simp only [formA,TriplingLowerAffineForm.value,buyer,p]; ring
  have cc : (formC c).value z=helper t := by
    rw [addr]; simp only [formC,TriplingLowerAffineForm.value,helper,p]; ring
  refine ⟨33+c.bits,?_,?_⟩
  · have h := join_eq hi z
    rw [upper_value apos,aa,cc] at h
    simpa only [show 33+c.bits+1=34+c.bits by omega] using h
  · have h := join_eq lo z
    rw [upper_value cpos,aa,cc] at h
    simpa only [show 33+c.bits+1=34+c.bits by omega] using h

theorem swap {t : ℕ} (hit : Covered t) {W : ℕ → ℕ}
    (price : W (helper t)<W (buyer t)) : Swapped W (buyer t) := by
  obtain ⟨j,hi,lo⟩ := contacts hit
  refine ⟨helper t,j,j+1,j,j+1,?_,?_,price,hi,lo⟩ <;> unfold helper p <;> omega

#print axioms periodic
#print axioms tally
#print axioms swap
end CollatzConjecture.Row314CrossedBinaryBook
