import Collatz.Community.Ledger.OriginalSignedWallInverseWords
import Collatz.Community.Ledger.OriginalAffineReturnPrice

/-! # Exact price of an inverse word at the original sparse parent

The initial sparse step, both earlier runs and every inverse letter
have an affine balance with a positive offset. Their product gives
an exact decision for strict rank descent on arbitrarily large
original inputs with prescribed final ternary digits.
-/
namespace CollatzConjecture.OriginalSignedWallInversePrice

open OriginalAffineReturnPrice (Affine compose total compose_balance weakA weakQ)
open OriginalSignedWallInverseWords (Rule Route letter)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSignedWallIterationTariff (tariff)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open OriginalSinglePairReduction (upper Invariant)

def steps : Rule→ℕ | .elastic _ n=>n+17 | .nineteen h _=>h+9
def degree : Rule→ℕ | .elastic _ n=>n+11 | .nineteen h _=>h+1
def offset : Rule→ℕ
  | .elastic b n => 3^n*OriginalElasticInversePair.intercept b+5*2^(n+12)
  | .nineteen h _ => 5*3^h+89*2^h
def coeff (i : Rule) : Affine := ⟨2^steps i,3^degree i,offset i,by positivity,by positivity⟩

theorem letter_balance (i : Rule) {B C : ℕ} (e : (letter i).edge B C) : (coeff i).Balance B C := by
  cases i with
  | elastic b n => exact e.balance
  | nineteen h deep => exact e.balance

theorem word_balance {word : List Rule} {Y W : ℕ} (p : Route word Y W) :
    (total (word.map coeff)).Balance Y W :=
  OriginalAffineReturnPrice.path_balance letter coeff letter_balance p

private def first : Affine := ⟨2^38,3^24,1360719009094,by decide,by decide⟩
private def nextF : Affine := ⟨2^38,3^24,1747985061190,by decide,by decide⟩
private def nextG : Affine := ⟨2^30,3^19,1355769307,by decide,by decide⟩
private def copies (f : Affine) : ℕ→Affine
  | 0=>OriginalAffineReturnPrice.identity
  | n+1=>compose f (copies f n)

private theorem remove_six {x y a q k : ℕ} (h : q*y+(k+a*6)=a*(x+6)) :
    q*y+k=a*x := by
  rw [Nat.mul_add,←Nat.add_assoc] at h
  exact Nat.add_right_cancel h

private theorem copies_scales (f : Affine) (n : ℕ) :
    (copies f n).A=f.A^n ∧ (copies f n).Q=f.Q^n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change f.A*(copies f n).A=f.A^(n+1) ∧ f.Q*(copies f n).Q=f.Q^(n+1)
    rw [ih.1,ih.2,pow_succ',pow_succ'];exact ⟨rfl,rfl⟩

private theorem f_balance {k x y : ℕ} (p : OriginalSignedWallIteration.Run k x y) :
    (copies nextF k).Balance x y := by
  induction p with
  | zero => simp [copies,OriginalAffineReturnPrice.identity,Affine.Balance]
  | @succ _ x z _ e _ ih =>
    apply compose_balance (f:=nextF) _ ih
    change 282429536481*z+3397252502854=274877906944*(x+6) at e
    change 282429536481*z+1747985061190=274877906944*x
    exact remove_six e

private theorem g_balance {r x y : ℕ} (p : OriginalSignedWallExitIteration.Run r x y) :
    (copies nextG r).Balance x y := by
  induction p with
  | zero => simp [copies,OriginalAffineReturnPrice.identity,Affine.Balance]
  | succ e _ ih => exact compose_balance (f:=nextG) e ih

def whole (k r : ℕ) (word : List Rule) :=
  compose first (compose (copies nextF k) (compose (copies nextG (r+1)) (total (word.map coeff))))

def shifts (k r : ℕ) (word : List Rule) := 38*(k+1)+30*(r+1)+(word.map steps).sum
def degrees (k r : ℕ) (word : List Rule) := 24*(k+1)+19*(r+1)+(word.map degree).sum

theorem scales (k r : ℕ) (word : List Rule) :
    (whole k r word).A=2^shifts k r word ∧ (whole k r word).Q=3^degrees k r word := by
  obtain ⟨la,lq⟩:=OriginalAffineReturnPrice.total_powers word coeff 2 3 steps degree (fun _=>rfl) (fun _=>rfl)
  obtain ⟨fa,fq⟩:=copies_scales nextF k
  obtain ⟨ga,gq⟩:=copies_scales nextG (r+1)
  dsimp only [whole,compose]
  rw [fa,fq,ga,gq,la,lq]
  dsimp only [first,nextF,nextG,shifts,degrees]
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul]
  constructor <;> simp only [←pow_add] <;> congr 1 <;> omega

private theorem whole_pos (k r : ℕ) (word : List Rule) : 0<(whole k r word).K := by
  let tail:=compose (copies nextF k) (compose (copies nextG (r+1)) (total (word.map coeff)))
  exact Nat.add_pos_left (Nat.mul_pos tail.posA (by decide : 0<first.K)) _

theorem whole_balance {d k w B C Z Y W r : ℕ} {word : List Rule} (start : ExactChain d k w B C Z)
    (middle : TerminalRun r Z Y) (last : Route word Y W) : (whole k r word).Balance B W := by
  have initial:=start.first.same_pair.equation
  change 282429536481*C+3009986450758=274877906944*(B+6) at initial
  have bal : first.Balance B C := by
    change 282429536481*C+1360719009094=274877906944*B
    exact remove_six initial
  exact compose_balance bal (compose_balance (f_balance start.run)
    (compose_balance (g_balance middle.run) (word_balance last)))

private theorem last_outside {word : List Rule} {Y W : ℕ} (p : Route word Y W) (initial : ¬S Y) : ¬S W := by
  induction word generalizing Y with
  | nil => cases p;exact initial
  | cons i rest ih => cases p with
    | cons _ _ small e tail => exact ih tail (OriginalSignedWallInverseWords.paid_edge (rule:=i) e small initial).1

/-- A physical realization, including the original delay and final digits. -/
def Realized (d k r p c N : ℕ) (word : List Rule) (B W : ℕ) : Prop :=
  ∃ w C Z Y, Odd w ∧ ExactChain d k w B C Z ∧ Apart B N ∧ TerminalRun r Z Y ∧
    W ≡ c [MOD 3^p] ∧ Route word Y W

private theorem realized_balance {d k r p c N B W : ℕ} {word : List Rule}
    (path : Realized d k r p c N word B W) : (whole k r word).Balance B W := by
  obtain ⟨_,_,_,_,_,first,_,middle,_,last⟩:=path
  exact whole_balance first middle last

theorem physical_rank {d k r p c N B W : ℕ} {word : List Rule}
    (path : Realized d k r p c N word B W) : V W<V B ↔ tariff*W<B := by
  obtain ⟨_,_,_,_,_,first,_,middle,_,last⟩:=path
  have ns:=last_outside last (middle.original first).2.1
  have vw : V W=tariff*W := by unfold V TriplingOneFamilySparseRequests.rank;exact ite_eq_right ns
  have vb : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse first.first.parent_sparse
  rw [vw,vb]

private theorem lots (head : Rule) (tail : List Rule) (d k r p c N : ℕ)
    (deep : 244≤d) (digits : 2≤p) (admitted : c%9=1) (L : ℕ) :
    ∃ B W, L<B ∧ Realized d k r p c N (head::tail) B W := by
  obtain ⟨w,_,odd,B,C,Z,Y,W,big,first,apart,middle,_,res,path,_,_⟩:=
    OriginalSignedWallInverseWords.cofinal head tail d k r p c N L deep digits admitted
  exact ⟨B,W,big,w,C,Z,Y,odd,first,apart,middle,res,path⟩

/-- Exact numerical criterion for arbitrarily large genuine original parents
to pay for the final child, with every word, phase and delay fixed. -/
theorem cofinal_price (head : Rule) (tail : List Rule) (d k r p c N : ℕ)
    (deep : 244≤d) (digits : 2≤p) (admitted : c%9=1) :
    (∀ L, ∃ B W, L<B ∧ Realized d k r p c N (head::tail) B W ∧ V W<V B) ↔
    tariff*2^shifts k r (head::tail)≤3^degrees k r (head::tail) := by
  have test:=Affine.cofinal_iff (f:=whole k r (head::tail)) (M:=tariff) (by decide)
    (whole_pos ..) (fun e=>realized_balance e) (lots head tail d k r p c N deep digits admitted)
  rw [(scales k r _).1,(scales k r _).2] at test
  simpa only [and_congr_right fun e=>physical_rank e] using test

/-- The same rate pays every realized path; when it falls short, the
combined offset gives the exact last possible paying original input. -/
theorem last_paying_input {d k r p c N B W : ℕ} {word : List Rule}
    (path : Realized d k r p c N word B W)
    (short : 3^degrees k r word<tariff*2^shifts k r word) :
    V W<V B ↔ B≤(tariff*(whole k r word).K-1)/(tariff*2^shifts k r word-3^degrees k r word) := by
  obtain ⟨la,lq⟩:=scales k r word
  have expensive : (whole k r word).Q<tariff*(whole k r word).A := by simpa only [la,lq] using short
  simpa only [la,lq] using (physical_rank path).trans
    (Affine.payment_bound (realized_balance path) (by decide : 0<tariff) (whole_pos ..) expensive)

#print axioms cofinal_price
#print axioms last_paying_input
end CollatzConjecture.OriginalSignedWallInversePrice
