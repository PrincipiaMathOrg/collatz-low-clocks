import Collatz.Community.Ledger.PreparedSharpUpperPhaseCertificatesNow

namespace CollatzConjecture.PreparedLowerQuarterCertificatesNow
open Function TriplingNineStackedThree
open PreparedResidueSignatureNow (sig modPow)
open PreparedDebtConstructiveNow (debtWord recover realize)
open PreparedMersenneClockSync (signedCarry)
open PreparedSharpUpperPhaseCertificatesNow
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (C)
open PurePreparedLowerAnyClock (W)
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 10000

theorem lower_sig (r m v x o : ℕ) (A : ℤ)
    (hx : x < 2^(m+3))
    (hp : modPow 3 (2^(m+3)) (808+66*r) = (x+1)%2^(m+3))
    (hs : sig (m+3) 1 x = (o,A)) :
    let t := r+2^m*v
    (shortcutOddCount (m+3) (3^(808+66*t)-1),
      signedCarry (808+66*t) 1 (m+3)) = (o,A) := by
  have hd : 1 ≤ (3:ℕ)^(808+66*r) :=
    (by decide : 1≤(3:ℕ)^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := fixed_sig (808+66*r) 33 m v 1 x o A hd hx hp hs
  rw [show 808+66*r+2*(2^m*33*v)=808+66*(r+2^m*v) by ring] at h
  exact h

theorem lower_nonempty (t K h q o : ℕ) (A : ℤ)
    (hs : (shortcutOddCount K (3^(808+66*t)-1),
      signedCarry (808+66*t) 1 K)=(o,A))
    (hc : h+q=808+66*t+o) (hn : debtWord K q A≠none) :
    shortcutStep^[K] (3^(808+66*t)-1)=shortcutStep^[K] (3^h-1) := by
  have ho := congrArg Prod.fst hs
  have hA := congrArg Prod.snd hs
  change shortcutOddCount K (3^(808+66*t)-1)=o at ho
  change signedCarry (808+66*t) 1 K=A at hA
  cases hd : debtWord K q A with
  | none => contradiction
  | some w =>
    apply realize (w:=w) (q:=q)
    · rw [hA]; exact hd
    · omega

/-- The count filter excludes every quarter-eligible rounded wallet
at every independent clock within the synchronized cap. -/
theorem quarter_empty (t K h I J o : ℕ) (A : ℤ)
    (hs : (shortcutOddCount K (3^(808+66*t)-1),
      signedCarry (808+66*t) 1 K)=(o,A))
    (empty : ∀ q : Fin (K+1), o+16≤q.val → debtWord K q.val A=none)
    (wedge : 49*K≤24180+1980*t) (hI : I≤K) (hJ : J≤K)
    (hf : 64≤h+h%2) (hp : 4*C (h+h%2)<B t) :
    shortcutStep^[I] (3^(808+66*t)-1) ≠ shortcutStep^[J] (3^h-1) := by
  intro hit
  have hm := max_le hI hJ
  have eq := (PreparedMersenneClockSync.pure_lower t h I J (by omega) hit).1
  rw [eq] at hit
  have pad : shortcutStep^[K] (3^(808+66*t)-1)=shortcutStep^[K] (3^h-1) := calc
    _=shortcutStep^[K-J] (shortcutStep^[J] (3^(808+66*t)-1)) := by rw [←iterate_add_apply,show K-J+J=K by omega]
    _=shortcutStep^[K-J] (shortcutStep^[J] (3^h-1)) := by rw [hit]
    _=_ := by rw [←iterate_add_apply,show K-J+J=K by omega]
  have hc := (PreparedMersenneClockSync.pure_lower t h K K (by simpa using wedge) pad).2.1
  have hr := recover pad hc.symm
  have ho := congrArg Prod.fst hs
  have hA := congrArg Prod.snd hs
  change shortcutOddCount K (3^(808+66*t)-1)=o at ho
  change signedCarry (808+66*t) 1 K=A at hA
  rw [hA] at hr
  have room := (PreparedExactWalletNow.exact_quarter t (h+h%2) hf (by omega)).mp hp
  unfold a at room
  let q : Fin (K+1) := ⟨shortcutOddCount K (3^h-1),by have hh := shortcutOddCount_le K (3^h-1);omega⟩
  have hq : o+16≤q.val := by dsimp [q];omega
  have hn := empty q hq
  change debtWord K (shortcutOddCount K (3^h-1)) A=none at hn
  rw [hn] at hr
  contradiction

def r191 : ℕ := 163786388873008435018405376397109992090885103402730464447
def r195 : ℕ := 5719526588405119491107283481715416048727016006655320335551
def t191 (v : ℕ) := r191+2^188*v
def t195 (v : ℕ) := r195+2^192*v

theorem refines191 (v : ℕ) : t191 v=t168 (3502099+2^23*v) := by
  unfold t191 t168 r191 r168
  ring

theorem refines195 (v : ℕ) : t195 v=t169 (61147795+2^26*v) := by
  unfold t195 t169 r195 r169
  ring

private theorem empty190 : ∀ q : Fin 191, 91≤q.val →
    debtWord 190 q.val (-224457578723728905787947862927346047265289110610109)=none := by
  decide +kernel

private theorem empty194 : ∀ q : Fin 195, 91≤q.val →
    debtWord 194 q.val (-505065893091262266083055350808872387039228158861501)=none := by
  decide +kernel

theorem no_quarter190 (v h I J : ℕ) (hI : I≤190) (hJ : J≤190)
    (hf : 64≤h+h%2) (hp : 4*C (h+h%2)<B (t191 v)) :
    shortcutStep^[I] (3^(808+66*t191 v)-1) ≠ shortcutStep^[J] (3^h-1) := by
  have hs := lower_sig r191 187 (2*v)
    942088218055045314485545511998983737977282204856184693336 75
    (-224457578723728905787947862927346047265289110610109)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  dsimp only at hs
  rw [show r191+2^187*(2*v)=t191 v by unfold t191;rw [pow_succ];ring] at hs
  exact quarter_empty (t191 v) 190 h I J 75 _ hs empty190 (by omega) hI hJ hf hp

theorem no_quarter194 (v h I J : ℕ) (hI : I≤194) (hJ : J≤194)
    (hf : 64≤h+h%2) (hp : 4*C (h+h%2)<B (t195 v)) :
    shortcutStep^[I] (3^(808+66*t195 v)-1) ≠ shortcutStep^[J] (3^h-1) := by
  have hs := lower_sig r195 191 (2*v)
    11104626524340546298380253978685983342653669880335008752216 75
    (-505065893091262266083055350808872387039228158861501)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  dsimp only at hs
  rw [show r195+2^191*(2*v)=t195 v by unfold t195;rw [pow_succ];ring] at hs
  exact quarter_empty (t195 v) 194 h I J 75 _ hs empty194 (by omega) hI hJ hf hp

theorem lower191 (v : ℕ) :
    shortcutStep^[191] (3^(808+66*t191 v)-1)=shortcutStep^[191] (3^(808+66*t191 v-22)-1) := by
  have hs := lower_sig r191 188 v
    942088218055045314485545511998983737977282204856184693336 76
    (-1569276107219406362145664719645505386063730656983340458551)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lower_nonempty (t191 v) 191 (808+66*t191 v-22) 98 76 _ hs
  · omega
  · decide +kernel

theorem lower195 (v : ℕ) :
    shortcutStep^[195] (3^(808+66*t195 v)-1)=shortcutStep^[195] (3^(808+66*t195 v-22)-1) := by
  have hs := lower_sig r195 192 v
    36213033465887269353723411671516649007063091658191146803800 76
    (-25108408456744402329129955941996718091026582895540614636087)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lower_nonempty (t195 v) 195 (808+66*t195 v-22) 98 76 _ hs
  · omega
  · decide +kernel

/-- Both new lower donors are in the small row303 price class.
The exact wallet bound gains five shrink bits over conservative room. -/
theorem lower_physical (t K : ℕ)
    (hit : shortcutStep^[K] (3^(808+66*t)-1)=shortcutStep^[K] (3^(808+66*t-22)-1)) :
    let e := 808+66*t-22
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
    2^13*C e<B t ∧
    shortcutStep^[e+K+13] (C e)=shortcutStep^[a t+K] (B t) := by
  let e := 808+66*t-22
  have ev : e%2=0 := by dsimp [e];omega
  have ep : e%6=0 := by dsimp [e];omega
  have hf : 64≤e+e%2 := by dsimp [e];omega
  have hr : e+e%2+18+2≤a t := by dsimp [e];unfold a;omega
  have hi : shortcutStep^[K] (3^(a t-4)-1)=shortcutStep^[K] (3^e-1) := by
    unfold a
    rw [show 812+66*t-4=808+66*t by omega]
    exact hit
  have hh := PurePreparedLowerAnyClock.any_clock_lower t e K K 2 (by decide) hf hr hi
  dsimp only at hh
  simp only [ev,add_zero,if_true,ep] at hh
  obtain ⟨hp,hu,hw,_,_,hc⟩ := hh
  have hclock : 21+e+K-8=e+K+13 := by omega
  rw [hclock] at hc
  have hsh : 2^13*C e<B t := (PreparedExactWalletNow.exact_shrink t e 13 (by omega) ev (by decide)).mpr (by
    rw [PreparedExactWalletNow.kappa,if_pos ep]
    dsimp [e];unfold a;omega)
  exact ⟨hp,hu,hw,hsh,hc⟩

theorem joint_of_hits {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t u K H : ℕ)
    (hu : u%2=0) (hf : 64≤u) (hg : u+18≤808+66*t-22)
    (lo : shortcutStep^[K] (3^(808+66*t)-1)=shortcutStep^[K] (3^(808+66*t-22)-1))
    (hi : shortcutStep^[H] (3^(b t)-17)=shortcutStep^[H] (3^u-1))
    (below : TriplingAgreementBelowWith W P (B t)) :
    W (C u)<W (C (808+66*t-22)) ∧ W (C (808+66*t-22))<W (B t) ∧
      (P (B t) ↔ P (9*B t-1)) := by
  let e := 808+66*t-22
  have ev : e%2=0 := by dsimp [e];omega
  have l : shortcutStep^[K] (3^(a t-4)-1)=shortcutStep^[K] (3^e-1) := by
    unfold a
    rw [show 812+66*t-4=808+66*t by omega]
    exact lo
  have h := PurePreparedLowerAnyClock.any_clock_joint inv t e u K K H H
    (by omega) (by omega) (by omega) (by dsimp [e];unfold a;omega) l hi below
  simpa only [ev,hu,add_zero] using h

theorem joint191 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (v : ℕ) (below : TriplingAgreementBelowWith W P (B (t191 v))) :
    W (C (b (t191 v)-65))<W (C (808+66*t191 v-22)) ∧
    W (C (808+66*t191 v-22))<W (B (t191 v)) ∧
      (P (B (t191 v)) ↔ P (9*B (t191 v)-1)) := by
  have hi : shortcutStep^[168] (3^(b (t191 v))-17)=shortcutStep^[168] (3^(b (t191 v)-65)-1) := by
    rw [refines191]
    exact contact168 _
  apply joint_of_hits inv (t191 v) (b (t191 v)-65) 191 168
    (by unfold b;omega) (by unfold b;omega) (by unfold b;omega) (lower191 v) hi below

theorem joint195 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (v : ℕ) (below : TriplingAgreementBelowWith W P (B (t195 v))) :
    W (C (b (t195 v)-71))<W (C (808+66*t195 v-22)) ∧
    W (C (808+66*t195 v-22))<W (B (t195 v)) ∧
      (P (B (t195 v)) ↔ P (9*B (t195 v)-1)) := by
  have hi : shortcutStep^[169] (3^(b (t195 v))-17)=shortcutStep^[169] (3^(b (t195 v)-71)-1) := by
    rw [refines195]
    exact contact169 _
  apply joint_of_hits inv (t195 v) (b (t195 v)-71) 195 169
    (by unfold b;omega) (by unfold b;omega) (by unfold b;omega) (lower195 v) hi below

#print axioms lower_sig
#print axioms lower_nonempty
#print axioms quarter_empty
#print axioms no_quarter190
#print axioms no_quarter194
#print axioms lower191
#print axioms lower195
#print axioms lower_physical
#print axioms joint191
#print axioms joint195
end CollatzConjecture.PreparedLowerQuarterCertificatesNow
