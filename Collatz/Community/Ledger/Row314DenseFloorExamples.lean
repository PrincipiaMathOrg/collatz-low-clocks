import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Ledger.TriplingLowerPositiveAffine

/-! Three exact `2^330` Ball 1 receipts from the independent dense-floor numerical replay. -/
namespace CollatzConjecture.Row314DenseFloorExamples

open Row314CommonRank (parent Paid)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 3000

structure Witness where
  B : TriplingLowerAffineForm
  C : TriplingLowerAffineForm
  h0 : ℕ
  hstep : ℕ
  ball0 : ℕ
  ballStep : ℕ
  lowerClock : ℕ
  upperCallerClock : ℕ
  upperDonorClock : ℕ

def Witness.h (w : Witness) (v : ℕ) : ℕ := w.h0 + w.hstep*v

def Valid (w : Witness) : Prop :=
  (0 < w.B.seed ∧ 0 < w.C.seed) ∧
  (w.B.seed = parent w.h0 ∧ w.B.stride = 288*w.hstep) ∧
  (w.C.seed = 36658+82944*(95159+177147*w.ball0) ∧
    w.C.stride = 82944*177147*w.ballStep) ∧
  (2^330*w.C.seed < w.B.seed ∧ 2^330*w.C.stride ≤ w.B.stride) ∧
  w.B.Joins w.C w.lowerClock 0 ∧ w.B.upper.Joins w.C.upper w.upperCallerClock w.upperDonorClock

instance (w : Witness) : Decidable (Valid w) := by unfold Valid; infer_instance

private theorem join_eq {a b : TriplingLowerAffineForm} {l r : ℕ}
    (ok : a.Joins b l r) (v : ℕ) : shortcutStep^[l] (a.value v) = shortcutStep^[r] (b.value v) := by
  obtain ⟨left,right,head,rate⟩ := ok
  rw [iterate_value a l v left,iterate_value b r v right,head,rate]

theorem caller_eq {w : Witness} (ok : Valid w) (v : ℕ) : w.B.value v = parent (w.h v) := by
  obtain ⟨_,⟨seed,stride⟩,_,_,_,_⟩ := ok
  unfold TriplingLowerAffineForm.value Witness.h parent
  rw [seed,stride]
  unfold parent
  ring

/-- Each receiver is on the literal Ball 1 ray, including its lower start. -/
theorem donor_ball {w : Witness} (ok : Valid w) (v : ℕ) :
    ∃ t : ℕ, w.C.value v = parent (127+288*t) ∧ t % 177147 = 95159 := by
  obtain ⟨_,_,⟨seed,stride⟩,_,_,_⟩ := ok
  refine ⟨95159+177147*(w.ball0+w.ballStep*v),?_,by omega⟩
  unfold TriplingLowerAffineForm.value parent
  rw [seed,stride]
  ring

theorem gain {w : Witness} (ok : Valid w) (v : ℕ) : 2^330*w.C.value v < w.B.value v := by
  obtain ⟨_,_,_,⟨head,rate⟩,_,_⟩ := ok
  simp only [TriplingLowerAffineForm.value,Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le head (Nat.mul_le_mul_right v rate)

theorem contacts {w : Witness} (ok : Valid w) (v : ℕ) :
    shortcutStep^[w.lowerClock] (w.B.value v) = w.C.value v ∧
    shortcutStep^[w.upperCallerClock] (9*w.B.value v-1) =
      shortcutStep^[w.upperDonorClock] (9*w.C.value v-1) := by
  obtain ⟨⟨bpos,cpos⟩,_,_,_,lower,upper⟩ := ok
  have high := join_eq upper v
  rw [upper_value bpos v, upper_value cpos v] at high
  exact ⟨join_eq lower v,high⟩

/-- The contacts pay at every weight where the literal donor is strictly cheaper. -/
theorem paid {w : Witness} (ok : Valid w) {W : ℕ → ℕ} (v : ℕ)
    (order : W (w.C.value v) < W (w.B.value v)) : Paid W (w.h v) := by
  obtain ⟨t,address,_⟩ := donor_ball ok v
  have source := caller_eq ok v
  obtain ⟨lower,upper⟩ := contacts ok v
  exact Or.inr (Or.inr (Or.inl ⟨w.C.value v,by rw [address]; unfold parent; omega,
    by rw [address]; unfold parent; omega,source ▸ order,
    ⟨w.lowerClock,0,source ▸ lower⟩,⟨w.upperCallerClock,w.upperDonorClock,source ▸ upper⟩⟩))

def heightOne : Witness :=
  ⟨⟨7401952099951996799866282852213949373800630420192323429382338095990596071751758249080746639373977696204974429687026029048695675090,
    189494644407569440559312244397528876856733996370215964059307463837630525005340726174638250817179789290593580574143425362186452598784⟩,
   ⟨910774033985782158130,
    23316389970546096340992⟩,
   25701222569277766666202371014631768659029966736778900796466451722189569693582493920419259164492978111822827880857729267530193316,
   657967515304060557497611959713641933530326376285472097428150916102883767379655299217493926448540935036783265882442449174258515968,
   61985750382,
   1586874322944,
   403, 425, 22⟩

theorem heightOne_valid : Valid heightOne := by decide +kernel

def companionFiveFloor : Witness :=
  ⟨⟨913830504165323765024858292719797777897396127082282330170806239367534841468317411611390757048451881215814173787367087472967061082356991297483957888562,
    2265122367253819702528228575093432449287974564571839055713268031187991459498823763179322840020534936432844232160722202730741442755210780168820268269043712⟩,
   ⟨1079801932785290663720536882,
    2676517690104789404879475965952⟩,
   3173022583907374184114091294165964506588180996813480313093077220026162643987213234761773461973791254221576992317246831503357850980406219782930409335,
   7865008219631318411556349219074418226694356126985552276782180663847192567704249177705982083404635195947375806113618759481741120677815208919514820378624,
   73489505157823896,
   182159296644891377664,
   467, 492, 25⟩

theorem companionFiveFloor_valid : Valid companionFiveFloor := by decide +kernel

def companionFiveMiddle : Witness :=
  ⟨⟨1837301020529314610775476448150021947508788682591226101818965065793797512675647512309777347067159899482324082398355198859560154449149680815410,
    1126368855962960808353554033085251095734020139552424556051145642461082689334018043626469773499800318399736701334290832476683939445512345680347136⟩,
   ⟨1455286651869809074171557682,
    892172563368263134959825321984⟩,
   6379517432393453509637071000520909539961071814552868409093628700672908030123776084408949121760971873202514174994288884929028314059547502831,
   3911002972093613917894284837101566304632014373445918597399811258545426004632007095925242269096528883332419101855176501655152567519140089167872,
   99044364213010121,
   60719765548297125888,
   425, 450, 25⟩

theorem companionFiveMiddle_valid : Valid companionFiveMiddle := by decide +kernel

#print axioms heightOne_valid
#print axioms companionFiveFloor_valid
#print axioms companionFiveMiddle_valid
#print axioms paid
end CollatzConjecture.Row314DenseFloorExamples
