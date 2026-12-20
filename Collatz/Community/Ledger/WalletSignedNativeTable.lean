import Collatz.Community.Ledger.WalletSignedNativeKernel
namespace CollatzConjecture.WalletSignedNativeTable
open WalletSignedNativeKernel (f mu Fits)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
structure Row where
  s : ℤ
  r : ℕ
  d : ℕ
structure Chart where
  z : ℕ
  P : ℕ
  first : ℤ
  rows : List Row
def c68 : Chart := ⟨68,81,-82,[⟨-82, 23015, 15⟩, ⟨-41, 1113, 11⟩, ⟨-61, 877, 13⟩, ⟨-91, 5395, 14⟩, ⟨-136, 11149, 17⟩, ⟨-68, 20617, 15⟩, ⟨-34, 9095, 14⟩, ⟨-17, 449, 9⟩, ⟨-25, 329, 10⟩, ⟨-37, 405, 12⟩, ⟨-55, 3591, 12⟩]⟩
def c112 : Chart := ⟨112,3,-5,[⟨-5, 15, 6⟩, ⟨-7, 59, 6⟩, ⟨-10, 79, 8⟩]⟩
def c182 : Chart := ⟨182,9,-25,[⟨-25, 249, 8⟩, ⟨-37, 901, 10⟩, ⟨-55, 991, 10⟩, ⟨-82, 3751, 12⟩, ⟨-41, 649, 10⟩, ⟨-61, 765, 10⟩, ⟨-91, 667, 11⟩, ⟨-136, 10261, 14⟩, ⟨-68, 209, 13⟩, ⟨-34, 1015, 10⟩, ⟨-17, 153, 9⟩]⟩
def c196 : Chart := ⟨196,81,-244,[⟨-244, 428153, 20⟩, ⟨-122, 41175, 16⟩, ⟨-61, 877, 13⟩, ⟨-91, 5395, 14⟩, ⟨-136, 11149, 17⟩, ⟨-68, 20617, 15⟩, ⟨-34, 9095, 14⟩, ⟨-17, 449, 9⟩, ⟨-25, 329, 10⟩, ⟨-37, 405, 12⟩, ⟨-55, 3591, 12⟩, ⟨-82, 23015, 15⟩, ⟨-41, 1113, 11⟩]⟩
def c272 : Chart := ⟨272,9,-37,[⟨-37, 901, 10⟩, ⟨-55, 991, 10⟩, ⟨-82, 3751, 12⟩, ⟨-41, 649, 10⟩, ⟨-61, 765, 10⟩, ⟨-91, 667, 11⟩, ⟨-136, 10261, 14⟩, ⟨-68, 209, 13⟩, ⟨-34, 1015, 10⟩, ⟨-17, 153, 9⟩, ⟨-25, 249, 8⟩]⟩
def c368 : Chart := ⟨368,3,-17,[⟨-17, 59, 8⟩, ⟨-25, 65, 8⟩, ⟨-37, 69, 8⟩, ⟨-55, 1305, 11⟩, ⟨-82, 8117, 13⟩, ⟨-41, 467, 9⟩, ⟨-61, 1537, 11⟩, ⟨-91, 687, 11⟩, ⟨-136, 6649, 14⟩, ⟨-68, 5449, 13⟩, ⟨-34, 87, 10⟩]⟩
def c496 : Chart := ⟨496,3,-23,[⟨-23, 235, 8⟩, ⟨-34, 87, 10⟩, ⟨-17, 59, 8⟩, ⟨-25, 65, 8⟩, ⟨-37, 69, 8⟩, ⟨-55, 1305, 11⟩, ⟨-82, 8117, 13⟩, ⟨-41, 467, 9⟩, ⟨-61, 1537, 11⟩, ⟨-91, 687, 11⟩, ⟨-136, 6649, 14⟩, ⟨-68, 5449, 13⟩]⟩
def c513 : Chart := ⟨513,729,-5833,[⟨-5833, 1620064961, 31⟩, ⟨-8749, 65035439989, 36⟩, ⟨-13123, 191448443, 29⟩, ⟨-19684, 32126414433, 37⟩, ⟨-9842, 23000053599, 36⟩, ⟨-4921, 460662539057, 40⟩, ⟨-7381, 923376733, 30⟩, ⟨-11071, 4205801431, 33⟩, ⟨-16606, 589460339675, 40⟩, ⟨-8303, 1875222663, 31⟩, ⟨-12454, 956631515683, 41⟩, ⟨-6227, 131160331339, 37⟩, ⟨-9340, 54534171513, 39⟩, ⟨-4670, 29234723899, 35⟩, ⟨-2335, 675479735, 31⟩, ⟨-3502, 1988636895147, 41⟩, ⟨-1751, 7821231, 26⟩, ⟨-2626, 8085700591, 34⟩, ⟨-1313, 2416772185, 33⟩, ⟨-1969, 42074729, 29⟩, ⟨-2953, 3450521473, 32⟩, ⟨-4429, 16745915797, 35⟩, ⟨-6643, 42620940011, 37⟩, ⟨-9964, 30243360681, 36⟩, ⟨-4982, 4120753203, 35⟩, ⟨-2491, 14945060275, 34⟩, ⟨-3736, 2915492149, 38⟩, ⟨-1868, 2715481865, 34⟩, ⟨-934, 1548006691, 33⟩, ⟨-467, 76451275, 27⟩, ⟨-700, 1100133305, 31⟩, ⟨-350, 22605915, 30⟩, ⟨-175, 2480839, 22⟩, ⟨-262, 15545883715, 34⟩, ⟨-131, 54179, 16⟩, ⟨-196, 3953216321, 32⟩, ⟨-98, 5612303, 23⟩, ⟨-49, 10241, 14⟩, ⟨-73, 2417, 16⟩, ⟨-109, 126197, 17⟩, ⟨-163, 41358299, 27⟩, ⟨-244, 43656945, 26⟩, ⟨-122, 32384231, 25⟩, ⟨-61, 16901, 16⟩, ⟨-91, 15163, 16⟩, ⟨-136, 83204645, 30⟩, ⟨-68, 7055553, 24⟩, ⟨-34, 255951, 23⟩, ⟨-17, 13747, 14⟩, ⟨-25, 14561, 14⟩, ⟨-37, 45, 14⟩, ⟨-55, 28303, 15⟩, ⟨-82, 12553343, 24⟩, ⟨-41, 10513, 15⟩]⟩
def book : List Chart := [c68,c112,c182,c196,c272,c368,c496,c513]
private def check (c : Chart) : Bool :=
  decide (c.z≤513 ∧ -5833≤c.first ∧ c.first≤0 ∧ f^[6] (-(c.z:ℤ))=c.first ∧ mu 6 (-(c.z:ℤ))=c.P) &&
  c.rows.any (fun r=>decide (r.s=c.first)) && c.rows.all fun r=>
    Fits r.s c.P r.r r.d && decide (r.d≤41) && c.rows.any (fun v=>decide (v.s=f r.s))
private theorem tested : book.all check=true :=by decide +kernel

theorem chart {c : Chart} (mem : c∈book) : c.z≤513 ∧ -5833≤c.first ∧ c.first≤0 ∧
    f^[6] (-(c.z:ℤ))=c.first ∧ mu 6 (-(c.z:ℤ))=c.P :=by
  have test:=List.all_eq_true.mp tested _ mem
  exact of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1)

theorem receipt {c : Chart} (mem : c∈book) (j : ℕ) :
    ∃ r d : ℕ,d≤41 ∧ Fits (f^[j] c.first) c.P r d=true :=by
  have test:=List.all_eq_true.mp tested _ mem
  have ⟨ab,good⟩:=Bool.and_eq_true_iff.mp test
  have first: c.rows.any (fun r=>decide (r.s=c.first))=true :=(Bool.and_eq_true_iff.mp ab).2
  have seen (j : ℕ) : ∃ w∈c.rows,w.s=f^[j] c.first :=by
    induction j with
    | zero =>
      obtain ⟨v,m,yes⟩:=List.any_eq_true.mp first
      exact ⟨v,m,of_decide_eq_true yes⟩
    | succ j ih =>
      obtain ⟨w,m,hit⟩:=ih
      have truth:=List.all_eq_true.mp good w m
      obtain ⟨v,vm,yes⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp truth).2
      exact ⟨v,vm,(of_decide_eq_true yes).trans (by rw [hit,Function.iterate_succ_apply'])⟩
  obtain ⟨w,m,hit⟩:=seen j
  have yes:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp good _ m)).1)
  exact ⟨w.r,w.d,of_decide_eq_true yes.2,hit ▸ yes.1⟩
#print axioms receipt
end CollatzConjecture.WalletSignedNativeTable
