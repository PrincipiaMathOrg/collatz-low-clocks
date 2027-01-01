import Collatz.Community.Ledger.FourthMixedWordCheck

namespace CollatzConjecture.FifthRowWord
open TriplingAffineRoute (Form value)
open FourthMixedWordCheck (Cell forest menu useMenu nested)
open EightGateMixedRow (source)
open private verify branch from Collatz.Community.Ledger.ThirdTypedWords
open private fits sound small from Collatz.Community.Ledger.DeepTypedWords
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000

structure Sheet where
  old : Cell
  wordL : ℕ
  wordR : ℕ
  gain : ℕ
  endpoints : List Form

def lift (v : Cell) (f : Form) : Form := (f.1+f.2*v.first,f.2*v.step)
def fixed (v : Cell) : Form := lift v (1342,15552)
def spent (v : Cell) (A : Form → Bool) (f : Form) := A f || (f==fixed v)
def permitted (v : Cell) (A : Form→Bool) := menu (spent v A) v.leaves
def outer (v : Cell) (A : Form→Bool) (f : Form) :=
  permitted v A f || (v.extra && decide (f=nested v))

def check (s : Sheet) (A : Form→Bool) := let v:=s.old
  verify A (9+108*v.first) (108*v.step) s.wordL s.wordR &&
  small.all (fun f=>spent v A (lift v f)) &&
  forest (spent v A) v.leaves &&
  (!v.extra || verify (permitted v A) (88+1024*v.first) (1024*v.step) v.innerL v.innerR) &&
  verify (outer v A) (353+4096*v.first) (4096*v.step) v.mainL v.mainR

theorem value_lift (v : Cell) (f : Form) (k : ℕ) : value (lift v f) k=value f (v.first+v.step*k) := by
  unfold lift value;dsimp;ring

theorem cover {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (s : Sheet) (A : Form→Bool) (k : ℕ) (ok : check s A=true)
    (buy : ∀ f,A f=true → (P (value f k) ↔ P (9*value f k-1))) :
    let q:=s.old.first+s.old.step*k
    P (source q) ↔ P (9*source q-1) := by
  let v:=s.old
  obtain ⟨rest,top⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨rest,mid⟩:=Bool.and_eq_true_iff.mp rest
  obtain ⟨rest,trees⟩:=Bool.and_eq_true_iff.mp rest
  obtain ⟨base,light⟩:=Bool.and_eq_true_iff.mp rest
  have fixedPaid : P (value (fixed v) k) ↔ P (9*value (fixed v) k-1) := by
    have run:=branch inv _ _ _ _ _ k base (fun f _ _ h=>buy f h)
    rw [show value (fixed v) k=46+144*((9+108*v.first)+(108*v.step)*k) by unfold fixed lift value;dsimp;ring]
    exact run
  have spentPaid (f : Form) (yes : spent v A f=true) :
      P (value f k) ↔ P (9*value f k-1) := by
    rcases Bool.or_eq_true_iff.mp yes with hit|same
    · exact buy _ hit
    · rw [beq_iff_eq.mp same];exact fixedPaid
  have permit (f : Form) (_ : 0<value f k) (_ : value f k%9=1) (yes : permitted v A f=true) :
      P (value f k) ↔ P (9*value f k-1) :=
    useMenu inv (spent v A) v.leaves trees k spentPaid f yes
  have outerPaid (f : Form) (pos : 0<value f k) (unit : value f k%9=1) (yes : outer v A f=true) :
      P (value f k) ↔ P (9*value f k-1) := by
    rcases Bool.or_eq_true_iff.mp yes with hit|extra
    · exact permit _ pos unit hit
    obtain ⟨flag,eq⟩:=Bool.and_eq_true_iff.mp extra
    have inner : verify (permitted v A) (88+1024*v.first) (1024*v.step) v.innerL v.innerR=true := by
      change (!v.extra || _) = true at mid
      simpa [flag] using mid
    rw [of_decide_eq_true eq,show value (nested v) k=46+144*((88+1024*v.first)+(1024*v.step)*k) by unfold value nested;dsimp;ring]
    exact branch inv _ _ _ _ _ k inner permit
  apply EightGateMixedRow.cover inv (v.first+v.step*k)
  intro f mem
  have either : ∀ f∈EightGateMixedRow.gates, f∈small ∨ f=(50878,589824) := by decide +kernel
  rcases either f mem with old|rfl
  · rw [←value_lift];exact spentPaid _ (List.all_eq_true.mp light f old)
  · rw [show value (50878,589824) (v.first+v.step*k)=46+144*((353+4096*v.first)+(4096*v.step)*k) by unfold value;dsimp;ring]
    exact branch inv _ _ _ _ _ k top outerPaid

def bound (s : Sheet) (M : ℕ) :=
  s.endpoints.all (fits (source s.old.first) (3456*s.old.step) M)

def verifies (s : Sheet) :=
  check s s.endpoints.contains && bound s s.gain && !bound s (s.gain+1)

theorem exact_cover {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (s : Sheet) (k : ℕ)
    (ok : verifies s=true) (pay : ∀ f∈s.endpoints,P (value f k) ↔ P (9*value f k-1)) :
    let q:=s.old.first+s.old.step*k
    P (source q) ↔ P (9*source q-1) := by
  apply cover inv s _ k (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  intro f hit
  exact pay f (List.contains_iff_mem.mp hit)

theorem priced {s : Sheet} {f : Form} (ok : verifies s=true) (mem : f∈s.endpoints) (k : ℕ) :
    DeepTypedWords.cheap (source (s.old.first+s.old.step*k)) s.gain (value f k) := by
  have pass:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  rw [show source (s.old.first+s.old.step*k)=source s.old.first+3456*s.old.step*k by unfold source;ring]
  exact sound (List.all_eq_true.mp pass f mem) k

#print axioms cover
#print axioms exact_cover
#print axioms priced
end CollatzConjecture.FifthRowWord
