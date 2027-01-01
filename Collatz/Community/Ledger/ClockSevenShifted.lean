import Mathlib
import Collatz.Community.Ledger.ClockSevenEarly

/-!
# Shifted two-neighbor comparisons at clock seven

The entry points are ShiftedPair.group3 and ShiftedPair.group78.
Both retain the smaller price B = (8192*s+344)/243 and give five
ReachesOne conclusions under the original R6 induction hypothesis.
Window records one sufficient odd-part class in each phase, at any lap
count j >= 7. These classes do not exhaust the two progressions.

ReturnRank.triple permits advancing any one of three weighted starts.
ShiftedPair.window_chain bounds the length of a certified chain ending
at a Window inside its budget. Rank zero excludes these terminals only.
No claim of a general exit or of closure of a profile is made here.

Built on the Principia low-clock reduction of
Eric Hou, Alexander Kolpakov, Christian Kudeba, Anton Shakov, Sven Ullrich
and the other contributors (see NOTICE and CITATION.cff). -/
namespace CollatzConjecture.ShiftedPair
open ClockSevenUnitMatch (T run run_add along)
open ClockSevenEarly (shift)
open TriplingClockSevenPair (R6)
open SquareTriplingDepthSevenPriceBank
open TriplingAffineRoute
open private walk walk_label from Collatz.Ledger.TriplingIntervalRoute
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

private theorem compat : TriplingRaisedWeightCompatible extendedTriplingWeight := by
  refine ⟨fun _ => le_rfl, ?_, fun _ he _ _ => he.le⟩
  intro n
  unfold extendedTriplingWeight
  split_ifs <;> omega

private theorem floorR (a : ℕ) : a ≤ R6 a :=
  (extendedTriplingWeight_ge a).trans (bounds compat a).1

private theorem nextStep (a : Nat) : ReachesOne a ↔ ReachesOne (shortcutStep a) := by
  rw [reachesOne_iff_shortcut a, reachesOne_iff_shortcut (shortcutStep a)]
  exact (shortcutReachesOne_step_iff a).symm

private theorem step (a : Nat) : ReachesOne a ↔ ReachesOne (T a) := by
  simpa only [T, shortcutStep, Nat.even_iff] using nextStep a

abbrev Below (p : ℕ) := TriplingAgreementBelowWith R6 ReachesOne p

theorem interval {p a : ℕ} (H : Below p) (pos : 0<a) (low : 38*a<p) :
    ReachesOne a :=
  (initial_interval nextStep (prices compat) H pos (low.trans_le (floorR _))).mpr ⟨0,rfl⟩

def decode (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'E' => 0 | 'e' => 1 | 'o' => 2 | 'O' => 3 | 'g' => 4 | 'G' => 5 | _ => 6


def hit (a s b d c t : ℕ) (u : String) : Bool :=
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < b ∧ fee*x.2 ≤ d)
  match walk (fun x => rule.permit x && small (rule.fee x) x) (a,s) (decode u) with
  | none => false
  | some x => decide (x=(c,t))

theorem link {a s b d c t p : ℕ} {u : String} (pass : hit a s b d c t u=true) (k : ℕ)
    (budget : b+d*k ≤ p) (below : Below p) : ReachesOne (a+s*k) ↔ ReachesOne (c+t*k) := by
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < b ∧ fee*x.2 ≤ d)
  have bound {fee : ℕ} {x : Form} (h : small fee x=true) : fee*value x k < p := by
    obtain ⟨base,slope⟩ := of_decide_eq_true h
    dsimp [value]; nlinarith only [budget,base,Nat.mul_le_mul_right k slope]
  let pay (x : Form) := rule.permit x && small (rule.fee x) x

  change (match walk pay (a,s) (decode u) with | none => false | some x => decide (x=(c,t)))=true at pass
  cases path : walk pay (a,s) (decode u) with
  | none => simp [path] at pass
  | some x =>
    simp only [path,decide_eq_true_eq] at pass
    subst x
    change ReachesOne (value (a,s) k) ↔ ReachesOne (value (c,t) k)
    apply walk_label nextStep _ (decode u) (a,s) (c,t) path
    intro z hc hm paid
    obtain ⟨free,size⟩ := Bool.and_eq_true_iff.mp paid
    exact below _ hc hm (((prices compat) z k free).trans_lt ((bound size).trans_le (floorR _)))

private theorem matchEven (n : ℕ) (even : n%2=0)
    (lo : ReachesOne n) (hi : ReachesOne (9*n+8)) : ReachesOne (3*n+2) := by
  by_cases h : n%4=2
  · have eq : T (T (3*n+2)) = T (T n) := by
      unfold T
      split_ifs <;> omega
    rw [step (3*n+2), step (T (3*n+2)), eq]
    exact (step (T n)).mp ((step n).mp lo)
  · have eq : T (T (3*n+2)) = T (T (9*n+8)) := by
      unfold T
      split_ifs <;> omega
    rw [step (3*n+2), step (T (3*n+2)), eq]
    exact (step (T (9*n+8))).mp ((step (9*n+8)).mp hi)

private theorem shrink (x c n : ℕ) (hc : c%2=1) (hx : n+1=c*(x+1))
    (lo : ReachesOne n) (hi : ReachesOne (9*n+8)) : ReachesOne (3*n+2) := by
  induction x using Nat.strongRecOn generalizing c n with
  | ind x ih =>
    by_cases hn : n%2=0
    · exact matchEven n hn lo hi
    have odd : x%2=1 := by
      have m := congrArg (fun z : ℕ => z%2) hx
      change (n+1)%2=(c*(x+1))%2 at m
      rw [Nat.mul_mod, hc, one_mul, Nat.mod_mod] at m
      omega
    have eq : T n + 1 = 3*c*(x/2+1) := by
      have a : 3*c*(x/2+1)*2 = 3*(n+1) := by
        rw [hx, show x+1=2*(x/2+1) by omega]
        ring
      unfold T
      split <;> omega
    rw [step n] at lo
    rw [step (9*n+8), show T (9*n+8)=9*T n+8 by unfold T; split_ifs <;> omega] at hi
    rw [step (3*n+2), show T (3*n+2)=3*T n+2 by unfold T; split_ifs <;> omega]
    exact ih (x/2) (by omega) (3*c) (T n) (by omega) eq lo hi

/-- At offset −1 the two outer labels imply the middle one with no limit on the meeting time. -/
theorem middle (n : ℕ) (lo : ReachesOne n) (hi : ReachesOne (9*n+8)) :
    ReachesOne (3*n+2) :=
  shrink n 1 n (by decide) (by omega) lo hi

theorem lap (n : ℕ) :
    run 11 (2048*(n+1)-17) = 2187*(n+1)-17 := by
  rw [show 2048*(n+1)-17=2031+2^11*n by omega, shift]
  change 2170+2187*n=_
  omega

/-- Strip arbitrarily many eleven-step laps at offset −17. -/
theorem travel (j w : ℕ) (pos : 0 < w) :
    ReachesOne (2048^j*w-17) ↔ ReachesOne (2187^j*w-17) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    have h : 0 < 2048^j*w := Nat.mul_pos (Nat.pow_pos (by decide)) pos
    have e : run 11 (2048*(2048^j*w)-17)=2187*(2048^j*w)-17 := by
      simpa only [Nat.sub_add_cancel h] using lap (2048^j*w-1)
    rw [show 2048^(j+1)*w=2048*(2048^j*w) by ring, along step 11, e,
        show 2187*(2048^j*w)=2048^j*(2187*w) by ring, ih _ (by omega),
        show 2187^(j+1)*w=2187^j*(2187*w) by ring]


private theorem lap3 (c z : ℕ) (hc : c = 5 ∨ c = 7 ∨ c = 10) (hz : 2 ≤ z) :
    ReachesOne (8*z-c) ↔ ReachesOne (9*z-c) := by
  obtain ⟨n, rfl⟩ : ∃ n, z = n+2 := ⟨z-2, by omega⟩
  rcases hc with rfl | rfl | rfl
  · rw [along step 3,show 8*(n+2)-5=11+2^3*n by omega, shift]
    change ReachesOne (13+9*n) ↔ _
    rw [show 9*(n+2)-5=13+9*n by omega]
  · rw [along step 3,show 8*(n+2)-7=9+2^3*n by omega, shift]
    change ReachesOne (11+9*n) ↔ _
    rw [show 9*(n+2)-7=11+9*n by omega]
  · rw [along step 3,show 8*(n+2)-10=6+2^3*n by omega, shift]
    change ReachesOne (8+9*n) ↔ _
    rw [show 9*(n+2)-10=8+9*n by omega]

/-- Supply an outer label from the interval using the three-step cycle. -/
theorem bank {b : ℕ} (H : Below b) (c : ℕ) (hc : c=5 ∨ c=7 ∨ c=10)
    (a w d : ℕ) (hw : 0<w) (ha : 4≤a) (hd : 3*a≤2*d)
    (cost : 38*(2^d*w)<b) : ReachesOne (3^a*w-c) := by
  induction a using Nat.strongRecOn generalizing w d with
  | ind a ih =>
    by_cases h4 : a=4
    · subst a
      have small : 38*(64*w)<b := by
        have hpow : 2^6 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 38 (Nat.mul_le_mul_right w hpow)) cost
      obtain ⟨m,rfl⟩ : ∃ m, w=m+1 := ⟨w-1, by omega⟩
      rcases hc with rfl | rfl | rfl
      · have h := interval (a:=59+2^6*m) H (by omega) (by omega)
        rw [along step 6,shift] at h
        change ReachesOne (76+81*m) at h
        rwa [show 3^4*(m+1)-5=76+81*m by omega]
      · have h := interval (a:=57+2^6*m) H (by omega) (by omega)
        rw [along step 6,shift] at h
        change ReachesOne (74+81*m) at h
        rwa [show 3^4*(m+1)-7=74+81*m by omega]
      · have h := interval (a:=55+2^6*m) H (by omega) (by omega)
        rw [along step 6,shift] at h
        change ReachesOne (71+81*m) at h
        rwa [show 3^4*(m+1)-10=71+81*m by omega]
    by_cases h5 : a=5
    · subst a
      have small : 38*(256*w)<b := by
        have hpow : 2^8 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 38 (Nat.mul_le_mul_right w hpow)) cost
      obtain ⟨m,rfl⟩ : ∃ m, w=m+1 := ⟨w-1, by omega⟩
      rcases hc with rfl | rfl | rfl
      · have h := interval (a:=249+2^8*m) H (by omega) (by omega)
        rw [along step 8,shift] at h
        change ReachesOne (238+243*m) at h
        rwa [show 3^5*(m+1)-5=238+243*m by omega]
      · have h := interval (a:=247+2^8*m) H (by omega) (by omega)
        rw [along step 8,shift] at h
        change ReachesOne (236+243*m) at h
        rwa [show 3^5*(m+1)-7=236+243*m by omega]
      · have h := interval (a:=243+2^8*m) H (by omega) (by omega)
        rw [along step 8,shift] at h
        change ReachesOne (233+243*m) at h
        rwa [show 3^5*(m+1)-10=233+243*m by omega]

    have r : 2 ≤ 3^(a-2)*w := by
      have t : 3^1 ≤ (3:ℕ)^(a-2) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul t (show 1≤w by omega)
      omega
    have low : 38*(2^(d-3)*(8*w)) < b := by
      rw [show 2^(d-3)*(8*w) = 2^d*w by
            calc
              _ = 2^(d-3+3)*w := by rw [pow_add]; ring
              _ = _ := by rw [show d-3+3=d by omega]]
      exact cost
    have prev := ih (a-2) (by omega) (8*w) (d-3) (by omega) (by omega) (by omega) low
    rw [show 3^(a-2)*(8*w)=8*(3^(a-2)*w) by ring] at prev
    have ans := (lap3 c _ hc r).mp prev
    rw [show 3^a*w=9*(3^(a-2)*w) by
           calc
             _ = 3^(a-2+2)*w := by rw [show a-2+2=a by omega]
             _ = _ := by rw [pow_add]; ring]
    exact ans


theorem phase0 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 85+128*k)
    (cost : 38*(2^(11*j+0-6)*w)<b) :
    ReachesOne (2^(11*j+0)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 10 (by decide) (7*j-4+1) w (11*j+0-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (245+384*k) := by
    rwa [show 245+384*k = (85+128*k)*3^1-10 by omega]
  have endL := (link (a:=245) (s:=384) (b:=1) (d:=0) (c:=53) (t:=81) (u:="oeeeeoo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 5 (by decide) (7*j-4+2) w (11*j+0-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (760+1152*k) := by
    rwa [show 760+1152*k = (85+128*k)*3^2-5 by omega]
  have endR := (link (a:=760) (s:=1152) (b:=1) (d:=0) (c:=485) (t:=729) (u:="eeeoooo") (by decide +kernel) k small H).mp startR
  have mid := middle (53+81*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (161+243*k) := by convert mid using 1; ring
  have got := (link (a:=6868) (s:=10368) (b:=1) (d:=0) (c:=161) (t:=243) (u:="eeoeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+0)*w=2048^j*(2^0*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^0*w) = (85+128*k)*81 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^0*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (85+128*k)*81-17=6868+10368*k by omega]

theorem phase1 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 101+512*k)
    (cost : 38*(2^(11*j+1-6)*w)<b) :
    ReachesOne (2^(11*j+1)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 10 (by decide) (7*j-4+2) w (11*j+1-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (899+4608*k) := by
    rwa [show 899+4608*k = (101+512*k)*3^2-10 by omega]
  have endL := (link (a:=899) (s:=4608) (b:=1) (d:=0) (c:=143) (t:=729) (u:="ooeeeoeeo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 5 (by decide) (7*j-4+3) w (11*j+1-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (2722+13824*k) := by
    rwa [show 2722+13824*k = (101+512*k)*3^3-5 by omega]
  have endR := (link (a:=2722) (s:=13824) (b:=1) (d:=0) (c:=1295) (t:=6561) (u:="eoeoeeooo") (by decide +kernel) k small H).mp startR
  have mid := middle (143+729*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (431+2187*k) := by convert mid using 1; ring
  have got := (link (a:=16345) (s:=82944) (b:=1) (d:=0) (c:=431) (t:=2187) (u:="oeooeeeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+1)*w=2048^j*(2^1*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^1*w) = (101+512*k)*162 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^1*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (101+512*k)*162-17=16345+82944*k by omega]

theorem phase2 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 417+512*k)
    (cost : 38*(2^(11*j+2-6)*w)<b) :
    ReachesOne (2^(11*j+2)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 7 (by decide) (7*j-4+1) w (11*j+2-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (1244+1536*k) := by
    rwa [show 1244+1536*k = (417+512*k)*3^1-7 by omega]
  have endL := (link (a:=1244) (s:=1536) (b:=1) (d:=0) (c:=593) (t:=729) (u:="eeoooeeoo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 7 (by decide) (7*j-4+3) w (11*j+2-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (11252+13824*k) := by
    rwa [show 11252+13824*k = (417+512*k)*3^3-7 by omega]
  have endR := (link (a:=11252) (s:=13824) (b:=1) (d:=0) (c:=5345) (t:=6561) (u:="eeoeeoooo") (by decide +kernel) k small H).mp startR
  have mid := middle (593+729*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (1781+2187*k) := by convert mid using 1; ring
  have got := (link (a:=135091) (s:=165888) (b:=1) (d:=0) (c:=1781) (t:=2187) (u:="ooeeoeeeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+2)*w=2048^j*(2^2*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^2*w) = (417+512*k)*324 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^2*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (417+512*k)*324-17=135091+165888*k by omega]

theorem phase3 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 257+512*k)
    (cost : 38*(2^(11*j+3-6)*w)<b) :
    ReachesOne (2^(11*j+3)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 10 (by decide) (7*j-4+3) w (11*j+3-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (6929+13824*k) := by
    rwa [show 6929+13824*k = (257+512*k)*3^3-10 by omega]
  have endL := (link (a:=6929) (s:=13824) (b:=1) (d:=0) (c:=1097) (t:=2187) (u:="oeoeeoeeo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 7 (by decide) (7*j-4+4) w (11*j+3-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (20810+41472*k) := by
    rwa [show 20810+41472*k = (257+512*k)*3^4-7 by omega]
  have endR := (link (a:=20810) (s:=41472) (b:=1) (d:=0) (c:=9881) (t:=19683) (u:="eoeeeoooo") (by decide +kernel) k small H).mp startR
  have mid := middle (1097+2187*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (3293+6561*k) := by convert mid using 1; ring
  have got := (link (a:=166519) (s:=331776) (b:=1) (d:=0) (c:=3293) (t:=6561) (u:="oooeeoeeeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+3)*w=2048^j*(2^3*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^3*w) = (257+512*k)*648 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^3*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (257+512*k)*648-17=166519+331776*k by omega]

theorem phase4 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 383+1024*k)
    (cost : 38*(2^(11*j+4-6)*w)<b) :
    ReachesOne (2^(11*j+4)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 10 (by decide) (7*j-4+4) w (11*j+4-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (31013+82944*k) := by
    rwa [show 31013+82944*k = (383+1024*k)*3^4-10 by omega]
  have endL := (link (a:=31013) (s:=82944) (b:=1) (d:=0) (c:=7361) (t:=19683) (u:="oeeeoooeeo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 7 (by decide) (7*j-4+5) w (11*j+4-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (93062+248832*k) := by
    rwa [show 93062+248832*k = (383+1024*k)*3^5-7 by omega]
  have endR := (link (a:=93062) (s:=248832) (b:=1) (d:=0) (c:=66257) (t:=177147) (u:="eooeeeoooo") (by decide +kernel) k small H).mp startR
  have mid := middle (7361+19683*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (22085+59049*k) := by convert mid using 1; ring
  have got := (link (a:=496351) (s:=1327104) (b:=1) (d:=0) (c:=22085) (t:=59049) (u:="oooooeeoeeeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+4)*w=2048^j*(2^4*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^4*w) = (383+1024*k)*1296 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^4*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (383+1024*k)*1296-17=496351+1327104*k by omega]

theorem phase5 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 243+256*k)
    (cost : 38*(2^(11*j+5-6)*w)<b) :
    ReachesOne (2^(11*j+5)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 7 (by decide) (7*j-4+4) w (11*j+5-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (19676+20736*k) := by
    rwa [show 19676+20736*k = (243+256*k)*3^4-7 by omega]
  have endL := (link (a:=19676) (s:=20736) (b:=1) (d:=0) (c:=6227) (t:=6561) (u:="eeoooeeo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 5 (by decide) (7*j-4+5) w (11*j+5-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (59044+62208*k) := by
    rwa [show 59044+62208*k = (243+256*k)*3^5-5 by omega]
  have endR := (link (a:=59044) (s:=62208) (b:=1) (d:=0) (c:=56051) (t:=59049) (u:="eeoeoooo") (by decide +kernel) k small H).mp startR
  have mid := middle (6227+6561*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (18683+19683*k) := by convert mid using 1; ring
  have got := (link (a:=629839) (s:=663552) (b:=1) (d:=0) (c:=18683) (t:=19683) (u:="ooooeeoeeeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+5)*w=2048^j*(2^5*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^5*w) = (243+256*k)*2592 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^5*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (243+256*k)*2592-17=629839+663552*k by omega]

theorem phase6 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 151+256*k)
    (cost : 38*(2^(11*j+6-6)*w)<b) :
    ReachesOne (2^(11*j+6)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 5 (by decide) (7*j-4+4) w (11*j+6-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (12226+20736*k) := by
    rwa [show 12226+20736*k = (151+256*k)*3^4-5 by omega]
  have endL := (link (a:=12226) (s:=20736) (b:=1) (d:=0) (c:=11609) (t:=19683) (u:="eoeoeooo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 7 (by decide) (7*j-4+6) w (11*j+6-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (110072+186624*k) := by
    rwa [show 110072+186624*k = (151+256*k)*3^6-7 by omega]
  have endR := (link (a:=110072) (s:=186624) (b:=1) (d:=0) (c:=104489) (t:=177147) (u:="eeeooooo") (by decide +kernel) k small H).mp startR
  have mid := middle (11609+19683*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (34829+59049*k) := by convert mid using 1; ring
  have got := (link (a:=782767) (s:=1327104) (b:=1) (d:=0) (c:=34829) (t:=59049) (u:="ooooeoeeeoeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+6)*w=2048^j*(2^6*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^6*w) = (151+256*k)*5184 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^6*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (151+256*k)*5184-17=782767+1327104*k by omega]

theorem phase7 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 35+64*k)
    (cost : 38*(2^(11*j+7-6)*w)<b) :
    ReachesOne (2^(11*j+7)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 7 (by decide) (7*j-4+6) w (11*j+7-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (25508+46656*k) := by
    rwa [show 25508+46656*k = (35+64*k)*3^6-7 by omega]
  have endL := (link (a:=25508) (s:=46656) (b:=1) (d:=0) (c:=10763) (t:=19683) (u:="eeoeoo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 5 (by decide) (7*j-4+7) w (11*j+7-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (76540+139968*k) := by
    rwa [show 76540+139968*k = (35+64*k)*3^7-5 by omega]
  have endR := (link (a:=76540) (s:=139968) (b:=1) (d:=0) (c:=96875) (t:=177147) (u:="eeoooo") (by decide +kernel) k small H).mp startR
  have mid := middle (10763+19683*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (32291+59049*k) := by convert mid using 1; ring
  have got := (link (a:=362863) (s:=663552) (b:=1) (d:=0) (c:=32291) (t:=59049) (u:="ooooeooeeeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+7)*w=2048^j*(2^7*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^7*w) = (35+64*k)*10368 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^7*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (35+64*k)*10368-17=362863+663552*k by omega]

theorem phase8 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 1863+2048*k)
    (cost : 38*(2^(11*j+8-6)*w)<b) :
    ReachesOne (2^(11*j+8)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 10 (by decide) (7*j-4+6) w (11*j+8-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (1358117+1492992*k) := by
    rwa [show 1358117+1492992*k = (1863+2048*k)*3^6-10 by omega]
  have endL := (link (a:=1358117) (s:=1492992) (b:=1) (d:=0) (c:=483434) (t:=531441) (u:="oeeeoooeeoo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 7 (by decide) (7*j-4+7) w (11*j+8-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (4074374+4478976*k) := by
    rwa [show 4074374+4478976*k = (1863+2048*k)*3^7-7 by omega]
  have endR := (link (a:=4074374) (s:=4478976) (b:=1) (d:=0) (c:=4350914) (t:=4782969) (u:="eooeeeooooo") (by decide +kernel) k small H).mp startR
  have mid := middle (483434+531441*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (1450304+1594323*k) := by convert mid using 1; ring
  have got := (link (a:=38631151) (s:=42467328) (b:=1) (d:=0) (c:=1450304) (t:=1594323) (u:="ooooeooooeeeeeoeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+8)*w=2048^j*(2^8*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^8*w) = (1863+2048*k)*20736 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^8*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (1863+2048*k)*20736-17=38631151+42467328*k by omega]

theorem phase9 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 203+512*k)
    (cost : 38*(2^(11*j+9-6)*w)<b) :
    ReachesOne (2^(11*j+9)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 7 (by decide) (7*j-4+7) w (11*j+9-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (443954+1119744*k) := by
    rwa [show 443954+1119744*k = (203+512*k)*3^7-7 by omega]
  have endL := (link (a:=443954) (s:=1119744) (b:=1) (d:=0) (c:=210707) (t:=531441) (u:="eoeooeeoo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 7 (by decide) (7*j-4+8) w (11*j+9-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (1331876+3359232*k) := by
    rwa [show 1331876+3359232*k = (203+512*k)*3^8-7 by omega]
  have endR := (link (a:=1331876) (s:=3359232) (b:=1) (d:=0) (c:=1896371) (t:=4782969) (u:="eeoeooooo") (by decide +kernel) k small H).mp startR
  have mid := middle (210707+531441*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (632123+1594323*k) := by convert mid using 1; ring
  have got := (link (a:=8418799) (s:=21233664) (b:=1) (d:=0) (c:=632123) (t:=1594323) (u:="ooooeoooeoeeeoeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+9)*w=2048^j*(2^9*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^9*w) = (203+512*k)*41472 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^9*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (203+512*k)*41472-17=8418799+21233664*k by omega]

theorem phase10 {b : ℕ} (H : Below b) (j w k : ℕ) (hj : 7≤j) (hw : 0<w)
    (res : 3^(7*j-4)*w = 73+128*k)
    (cost : 38*(2^(11*j+10-6)*w)<b) :
    ReachesOne (2^(11*j+10)*w-17) := by
  have small : 1+0*k ≤ b := by omega
  have lowL := bank H 10 (by decide) (7*j-4+9) w (11*j+10-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowL
  have startL : ReachesOne (1436849+2519424*k) := by
    rwa [show 1436849+2519424*k = (73+128*k)*3^9-10 by omega]
  have endL := (link (a:=1436849) (s:=2519424) (b:=1) (d:=0) (c:=303086) (t:=531441) (u:="oeoeeeo") (by decide +kernel) k small H).mp startL
  have lowR := bank H 5 (by decide) (7*j-4+9) w (11*j+10-6) hw (by omega) (by omega) cost
  rw [pow_add, Nat.mul_right_comm _ _ w, res] at lowR
  have startR : ReachesOne (1436854+2519424*k) := by
    rwa [show 1436854+2519424*k = (73+128*k)*3^9-5 by omega]
  have endR := (link (a:=1436854) (s:=2519424) (b:=1) (d:=0) (c:=2727782) (t:=4782969) (u:="eooeooo") (by decide +kernel) k small H).mp startR
  have mid := middle (303086+531441*k) endL (by convert endR using 1; ring)
  have endY : ReachesOne (909260+1594323*k) := by convert mid using 1; ring
  have got := (link (a:=6054895) (s:=10616832) (b:=1) (d:=0) (c:=909260) (t:=1594323) (u:="ooooeoooeeoeoeeee") (by decide +kernel) k small H).mpr endY
  rw [show 2^(11*j+10)*w=2048^j*(2^10*w) by rw [pow_add,pow_mul]; ring,
      travel j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hw)]
  have eq : 2187^j*(2^10*w) = (73+128*k)*82944 := by
    rw [← res,show (2187:ℕ)^j=3^(7*j) by change (3^7)^j=_; rw [pow_mul]]
    calc
      _ = 3^(7*j-4+4)*(2^10*w) := by rw [show 7*j-4+4=7*j by omega]
      _ = _ := by rw [pow_add]; ring
  rwa [eq,show (73+128*k)*82944-17=6054895+10616832*k by omega]

end CollatzConjecture.ShiftedPair

/-! Budget rank for shifted returns in the Collatz low-clock comparison.
  x is the argument times the center weight. Each row gives source weight,
  target weight, odd steps and total steps after deleting whole laps. -/
namespace CollatzConjecture.ReturnRank
set_option maxHeartbeats 1500000
abbrev Shape := ℕ × ℕ × ℕ × ℕ
def shapes : List Shape :=
  [(4,9,3,5),(4,9,2,4),(4,9,2,4),(4,4,3,4),(4,4,9,14),(4,9,4,6),
   (4,4,5,7),(4,9,6,9),(4,4,11,17),(4,4,14,22),(4,9,8,13),
   (4,9,3,5),(4,9,5,9),(4,9,3,5),(4,4,4,6),(4,4,8,12),(4,9,5,9),
   (4,4,5,7),(4,4,9,14),(4,4,11,16),(4,4,15,23),(4,4,13,20),
   (4,9,2,3),(4,4,2,3),(9,9,1,1),(9,4,3,3)]
def num (s : Shape) : ℕ := s.2.1 * 3^s.2.2.1
def den (s : Shape) : ℕ := s.1 * 2^s.2.2.2
theorem slopes : ∀ s ∈ shapes, 0 < den s ∧ 2187 * den s ≤ 2048 * num s := by
  decide +kernel

def Jump (x y : ℕ) : Prop :=
  0 < x ∧ ∃ s ∈ shapes, num s * x ≤ den s * y

theorem jump_growth {x y : ℕ} (h : Jump x y) : 2187*x ≤ 2048*y := by
  obtain ⟨_,s,hs,hxy⟩ := h
  obtain ⟨hp,hslope⟩ := slopes s hs
  apply le_of_mul_le_mul_left _ hp
  calc
    den s * (2187*x) = (2187*den s)*x := by ring
    _ ≤ (2048*num s)*x := Nat.mul_le_mul_right x hslope
    _ = 2048*(num s*x) := by ring
    _ ≤ 2048*(den s*y) := Nat.mul_le_mul_left _ hxy
    _ = den s * (2048*y) := by ring

def cap (B : ℕ) := 81 * ((B-1)/38+1)^3
def rank (B x : ℕ) := cap B - 16*x^2

-- A necessary seed inequality for the two terminal tables.
def SeedBound (B x : ℕ) : Prop :=
  ∃ H w d : ℕ, 0 < w ∧ x < 9*(2^H*w) ∧ 2*H+4 ≤ 3*d ∧ 38*(2^d*w-1) < B

theorem terminal_lt {B x : ℕ} (h : SeedBound B x) : 16*x^2 < cap B := by
  obtain ⟨H,w,d,hw,hx,he,hb⟩ := h
  have sm : 2^d*w ≤ (B-1)/38+1 := by omega
  have pe : 2^(2*H+4) ≤ (2:ℕ)^(3*d) := Nat.pow_le_pow_right (by decide) he
  have we : w^2 ≤ w^3 := Nat.pow_le_pow_right hw (by decide)
  have st : x^2 < (9*(2^H*w))^2 := by nlinarith
  unfold cap
  calc
    16*x^2 < 16*(9*(2^H*w))^2 := by omega
    _ = 81*(2^(2*H+4)*w^2) := by
      rw [pow_add, Nat.mul_comm 2 H, pow_mul]
      ring
    _ ≤ 81*(2^(3*d)*w^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul pe we)
    _ = 81*(2^d*w)^3 := by rw [Nat.mul_comm 3 d, pow_mul, mul_pow]
    _ ≤ 81*((B-1)/38+1)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm _)

theorem falls {B x y : ℕ} (h : Jump x y) (hx : 16*x^2 < cap B) :
    rank B y < rank B x := by
  have hp := h.1
  have hxy := jump_growth h
  have e : x < y := by omega
  have e2 : x^2 < y^2 := by nlinarith
  unfold rank
  omega

/-- Exactly k weighted returns, with the terminal weight retained. -/
def Chain (x y k : ℕ) : Prop :=
  Nat.rec (motive := fun _ => ℕ → Prop)
    (fun z => z = y)
    (fun _ prev z => ∃ a : ℕ, Jump z a ∧ prev a) k x

def Finishes (B x k : ℕ) : Prop :=
  ∃ y : ℕ, Chain x y k ∧ SeedBound B y

theorem chain_length {B x y k : ℕ} (ch : Chain x y k) (s : SeedBound B y) :
    k < rank B x := by
  induction k generalizing x with
  | zero =>
    change x = y at ch
    subst x
    have := terminal_lt s
    unfold rank
    omega
  | succ k ih =>
    change ∃ a : ℕ, Jump x a ∧ Chain a y k at ch
    obtain ⟨a,j,t⟩ := ch
    have h : k < rank B a := ih (x:=a) t
    have hp := j.1
    have := jump_growth j
    have e : x < a := by omega
    have e2 : x^2 < a^2 := by nlinarith
    unfold rank at h ⊢
    omega

theorem length_lt {B x k : ℕ} (h : Finishes B x k) : k < rank B x := by
  obtain ⟨y,ch,seed⟩ := h
  exact chain_length ch seed

theorem beyond {B x : ℕ} (hx : cap B ≤ 16*x^2) (k : ℕ) : ¬ Finishes B x k := by
  intro h
  have z := length_lt h
  unfold rank at z
  omega

-- Generic strong induction. States can retain all other trajectories.
theorem propagate {B : ℕ} {S : Type} (weight : S → ℕ) (P : S → Prop)
    (boundary : ∀ x, cap B ≤ 16*(weight x)^2 → P x)
    (inside : ∀ x, 16*(weight x)^2 < cap B →
      P x ∨ ∃ y, Jump (weight x) (weight y) ∧ (P y → P x)) (x : S) : P x := by
  by_cases hb : cap B ≤ 16*(weight x)^2
  · exact boundary x hb
  have h := lt_of_not_ge hb
  rcases inside x h with done | ⟨y,j,step⟩
  · exact done
  · exact step (propagate weight P boundary inside y)
termination_by rank B (weight x)
decreasing_by exact falls j h

-- Growth along an actual sequence of shortcuts with a recorded odd count.
open ClockSevenUnitMatch (T)
def walk : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x => walk t (T x)
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => odds t (T x) + (if x % 2 = 0 then 0 else 1)

theorem shortcut_bound (t x : ℕ) : 3^(odds t x)*x ≤ 2^t*walk t x := by
  induction t generalizing x with
  | zero => simp [odds, walk]
  | succ t ih =>
    have h : 3^(if x % 2 = 0 then 0 else 1 : ℕ)*x ≤ 2*T x := by
      unfold T
      split_ifs <;> simp only [pow_zero, pow_one, one_mul] <;> omega
    rw [odds, walk, pow_add, pow_succ]
    calc
      _ = 3^(odds t (T x)) * (3^(if x % 2 = 0 then 0 else 1 : ℕ)*x) := by ring
      _ ≤ 3^(odds t (T x)) * (2*T x) := Nat.mul_le_mul_left _ h
      _ = 2*(3^(odds t (T x))*T x) := by ring
      _ ≤ 2*(2^t*walk t (T x)) := Nat.mul_le_mul_left 2 (ih _)
      _ = _ := by ring

theorem from_shortcuts (s : Shape) (hs : s ∈ shapes) (x h g : ℕ)
    (pos : 0 < s.1*x) (lap : 2^h ≤ (3:ℕ)^g)
    (parity : odds (h+s.2.2.2) x = g+s.2.2.1) :
    Jump (s.1*x) (s.2.1*walk (h+s.2.2.2) x) := by
  have b := shortcut_bound (h+s.2.2.2) x
  rw [parity, pow_add, pow_add] at b
  have b' := (Nat.mul_le_mul_right x (Nat.mul_le_mul_right (3^s.2.2.1) lap)).trans b
  refine ⟨pos,s,hs,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^h by positivity)
  unfold num den
  calc
    _ = (s.1*s.2.1)*(2^h * 3^s.2.2.1*x) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (s.1*s.2.1) b'
    _ = _ := by ring

def total (B x y z : ℕ) := rank B x + rank B y + rank B z

theorem triple {B x y z a b c : ℕ}
    (h : (Jump x a ∧ 0 < rank B x ∧ b=y ∧ c=z) ∨
         (Jump y b ∧ 0 < rank B y ∧ a=x ∧ c=z) ∨
         (Jump z c ∧ 0 < rank B z ∧ a=x ∧ b=y)) :
    total B a b c < total B x y z := by
  unfold total
  rcases h with ⟨j,p,rfl,rfl⟩ | ⟨j,p,rfl,rfl⟩ | ⟨j,p,rfl,rfl⟩
  all_goals
    have := falls (B:=B) j (by unfold rank at p; omega)
    omega


end CollatzConjecture.ReturnRank

namespace CollatzConjecture.ShiftedPair
set_option maxHeartbeats 16000000

/-- D = 2^(11*j+r)*w with j ≥ 7 and the sufficient odd-part condition
for phase r. Oddness need not be assumed separately. -/
def Window (D : ℕ) : Prop :=
  ∃ j w k : ℕ, 7 ≤ j ∧ 0 < w ∧ (
    (D = 2^(11*j+0)*w ∧ 3^(7*j-4)*w = 85+128*k) ∨
    (D = 2^(11*j+1)*w ∧ 3^(7*j-4)*w = 101+512*k) ∨
    (D = 2^(11*j+2)*w ∧ 3^(7*j-4)*w = 417+512*k) ∨
    (D = 2^(11*j+3)*w ∧ 3^(7*j-4)*w = 257+512*k) ∨
    (D = 2^(11*j+4)*w ∧ 3^(7*j-4)*w = 383+1024*k) ∨
    (D = 2^(11*j+5)*w ∧ 3^(7*j-4)*w = 243+256*k) ∨
    (D = 2^(11*j+6)*w ∧ 3^(7*j-4)*w = 151+256*k) ∨
    (D = 2^(11*j+7)*w ∧ 3^(7*j-4)*w = 35+64*k) ∨
    (D = 2^(11*j+8)*w ∧ 3^(7*j-4)*w = 1863+2048*k) ∨
    (D = 2^(11*j+9)*w ∧ 3^(7*j-4)*w = 203+512*k) ∨
    (D = 2^(11*j+10)*w ∧ 3^(7*j-4)*w = 73+128*k))

private theorem debit {n w B : ℕ} (hn : 77 ≤ n) (hw : 0 < w)
    (cost : 38*(2^n*w) < 64*B) :
    38*(2^(n-6)*w) < B ∧ ReturnRank.SeedBound B (4*(2^n*w-17)) := by
  have e : 64*(2^(n-6)*w) = 2^n*w := by
    rw [show (64:ℕ) = 2^6 by decide, ← mul_assoc, ← pow_add,
      show 6+(n-6)=n by omega]
  have small : 38*(2^(n-6)*w) < B := by omega
  have pos : 0 < 2^n*w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  exact ⟨small, n, w, n-6, hw, by omega, by omega, by omega⟩

/-- The same cost both funds the comparison and supplies the necessary
seed inequality for the return rank. -/
theorem window_exit {D B p : ℕ} (hwnd : Window D)
    (cost : 38*D < 64*B) (size : B ≤ p) (below : Below p) :
    ReachesOne (D-17) ∧ ReturnRank.SeedBound B (4*(D-17)) := by
  obtain ⟨j,w,k,hj,hw,choice⟩ := hwnd
  rcases choice with
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩ |
    ⟨rfl,res⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+0) (by omega) hw cost
    exact ⟨phase0 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+1) (by omega) hw cost
    exact ⟨phase1 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+2) (by omega) hw cost
    exact ⟨phase2 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+3) (by omega) hw cost
    exact ⟨phase3 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+4) (by omega) hw cost
    exact ⟨phase4 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+5) (by omega) hw cost
    exact ⟨phase5 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+6) (by omega) hw cost
    exact ⟨phase6 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+7) (by omega) hw cost
    exact ⟨phase7 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+8) (by omega) hw cost
    exact ⟨phase8 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+9) (by omega) hw cost
    exact ⟨phase9 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩
  · obtain ⟨low,seed⟩ := debit (n:=11*j+10) (by omega) hw cost
    exact ⟨phase10 below j w k hj hw res (lt_of_lt_of_le low size),seed⟩


/-- An actual in-budget window proves the label and bounds every listed chain to it. -/
theorem window_chain {D B p x k : ℕ} (hwnd : Window D)
    (cost : 38*D < 64*B) (size : B ≤ p) (below : Below p)
    (ch : ReturnRank.Chain x (4*(D-17)) k) :
    ReachesOne (D-17) ∧ k < ReturnRank.rank B x := by
  obtain ⟨yes,seed⟩ := window_exit hwnd cost size below
  exact ⟨yes, ReturnRank.chain_length ch seed⟩

/-- The two displaced labels and the three original trajectory labels. -/
def Five (s : ℕ) : Prop :=
  ReachesOne (3*s) ∧ ReachesOne (9*s+2) ∧ ReachesOne (12*s) ∧
  ReachesOne (24*s+1) ∧ ReachesOne (72*s+5)

/-- E ≡ 3 modulo 512, D = (E-3)/2. This is the entire shared
s progression for this residue, subject to the displayed Window condition. -/
theorem group3 {p : ℕ} (k : ℕ) (size : 29725650760+68719476736*k ≤ p)
    (below : Below p) (hwnd : Window (42901658112+99179645184*k)) :
    Five (881754533+2038431744*k) := by
  have start := (window_exit hwnd (B:=29725650760+68719476736*k) (by omega) size below).1
  rw [show 42901658112+99179645184*k-17 = 42901658095+99179645184*k by omega] at start
  have hQ := (link (a:=7935790799) (s:=18345885696) (b:=29725650760) (d:=68719476736)
      (c:=42901658095) (t:=99179645184) (u:="OEOOEEgooeoeeeoegoeeeooooeeoe") (by decide +kernel) k size below).mpr start
  unfold Five
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show 3*(881754533+2038431744*k) = 2645263599+6115295232*k by omega]
    exact (link (a:=2645263599) (s:=6115295232) (b:=29725650760) (d:=68719476736)
      (c:=7935790799) (t:=18345885696) (u:="ooooeoEEOOOO") (by decide +kernel) k size below).mpr hQ
  · rw [show 9*(881754533+2038431744*k)+2 = 7935790799+18345885696*k by omega]
    exact hQ
  · rw [show 12*(881754533+2038431744*k) = 10581054396+24461180928*k by omega]
    exact (link (a:=10581054396) (s:=24461180928) (b:=29725650760) (d:=68719476736)
      (c:=7935790799) (t:=18345885696) (u:="eeooooeoEEOOOO") (by decide +kernel) k size below).mpr hQ
  · rw [show 24*(881754533+2038431744*k)+1 = 21162108793+48922361856*k by omega]
    exact (link (a:=21162108793) (s:=48922361856) (b:=29725650760) (d:=68719476736)
      (c:=7935790799) (t:=18345885696) (u:="oeooeoEEOGeoEEEEEEOGeooee") (by decide +kernel) k size below).mpr hQ
  · rw [show 72*(881754533+2038431744*k)+5 = 63486326381+146767085568*k by omega]
    exact (link (a:=63486326381) (s:=146767085568) (b:=29725650760) (d:=68719476736)
      (c:=7935790799) (t:=18345885696) (u:="oeeoeoEEOGeoEEEEEEOGeooee") (by decide +kernel) k size below).mpr hQ

/-- E ≡ 78 modulo 512, D = (81*E+2386)/256. This is the entire shared
s progression for this residue, subject to the displayed Window condition. -/
theorem group78 {p : ℕ} (k : ℕ) (size : 62340558664+68719476736*k ≤ p)
    (below : Below p) (hwnd : Window (56936195710+62762119218*k)) :
    Five (1849213349+2038431744*k) := by
  have start := (window_exit hwnd (B:=62340558664+68719476736*k) (by omega) size below).1
  rw [show 56936195710+62762119218*k-17 = 56936195693+62762119218*k by omega] at start
  have hQ := (link (a:=16642920143) (s:=18345885696) (b:=62340558664) (d:=68719476736)
      (c:=56936195693) (t:=62762119218) (u:="ooooeeOEOOOEgoeeoooeeoeooooeoeooeeo") (by decide +kernel) k size below).mpr start
  unfold Five
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show 3*(1849213349+2038431744*k) = 5547640047+6115295232*k by omega]
    exact (link (a:=5547640047) (s:=6115295232) (b:=62340558664) (d:=68719476736)
      (c:=16642920143) (t:=18345885696) (u:="ooooeoEEOOOO") (by decide +kernel) k size below).mpr hQ
  · rw [show 9*(1849213349+2038431744*k)+2 = 16642920143+18345885696*k by omega]
    exact hQ
  · rw [show 12*(1849213349+2038431744*k) = 22190560188+24461180928*k by omega]
    exact (link (a:=22190560188) (s:=24461180928) (b:=62340558664) (d:=68719476736)
      (c:=16642920143) (t:=18345885696) (u:="eeooooeoEEOOOO") (by decide +kernel) k size below).mpr hQ
  · rw [show 24*(1849213349+2038431744*k)+1 = 44381120377+48922361856*k by omega]
    exact (link (a:=44381120377) (s:=48922361856) (b:=62340558664) (d:=68719476736)
      (c:=16642920143) (t:=18345885696) (u:="oeooeoEEOGeoEEEEEEOGeooee") (by decide +kernel) k size below).mpr hQ
  · rw [show 72*(1849213349+2038431744*k)+5 = 133143361133+146767085568*k by omega]
    exact (link (a:=133143361133) (s:=146767085568) (b:=62340558664) (d:=68719476736)
      (c:=16642920143) (t:=18345885696) (u:="oeeoeoEEOGeoEEEEEEOGeooee") (by decide +kernel) k size below).mpr hQ

end CollatzConjecture.ShiftedPair
