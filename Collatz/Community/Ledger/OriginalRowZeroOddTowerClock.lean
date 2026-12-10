import Collatz.Community.Ledger.OriginalRowZeroSevenTicks

/-! # Smaller-source odd clocks along the entire wide-row tower

A path which fails to use the last forced odd step would have to end
with two even steps. Its last six plus the tower height lift to a word
at a positive integer on an orbit from a seed through 22. This integer
is at most 80, leaving room for only those two even steps. The resulting
shifted ternary mass cannot have the required value.
-/
namespace CollatzConjecture.OriginalRowZeroOddTowerClock
open Function
open TriplingPhysicalBitHorizonWords (Route odds odds_le offset itinerary route_iff)
open private center small_orbits from Collatz.Community.Ledger.OriginalRowZeroSevenTicks
open private route_append odds_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
local notation "T" => shortcutStep

private theorem shifted_offset (w : List Bool) :
    offset w+2^w.length ≤ 3^odds w*2^(w.length-odds w) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have fits := odds_le w
    cases b with
    | false =>
      simp only [odds,offset,List.length_cons,pow_succ (2:ℕ) w.length]
      rw [show w.length+1-odds w=(w.length-odds w)+1 by omega,pow_succ]
      nlinarith only [ih]
    | true =>
      simp only [odds,offset,List.length_cons,pow_succ,Nat.add_sub_add_right]
      have room := Nat.le_mul_of_pos_right (3^odds w) (by positivity : 0<(2:ℕ)^(w.length-odds w))
      nlinarith only [ih,room]

private theorem loose_offset (w : List Bool) : offset w+2^w.length ≤ 3^w.length := calc
  _ ≤ 3^odds w*2^(w.length-odds w) := shifted_offset w
  _ ≤ 3^odds w*3^(w.length-odds w) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  _ = _ := by rw [←pow_add,Nat.add_sub_of_le (odds_le w)]

private theorem growth {w : List Bool} {p Y K : ℕ} (path : Route w p Y) (room : w.length≤K) :
    2^K*(Y+1)≤3^K*(p+1) := by
  have eqn := (route_iff ..).mp path
  have short : 2^w.length*(Y+1)≤3^w.length*(p+1) := by
    rw [Nat.mul_add,Nat.mul_one,eqn,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (odds_le w))) (loose_offset w)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le room
  calc
    _ = 2^d*(2^w.length*(Y+1)) := by rw [pow_add]; ring
    _ ≤ 3^d*(3^w.length*(p+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) short
    _ = _ := by rw [pow_add]; ring

private theorem at_least {X Y j : ℕ} (tower : 2^j*(Y+1)=3^j*(X+1)) : X≤Y := by
  have le := (Nat.mul_le_mul_right (X+1) (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) j)).trans_eq tower.symm
  have := Nat.le_of_mul_le_mul_left le (by positivity : 0<(2:ℕ)^j)
  omega

private theorem short_doubles {n X Y p j : ℕ} {w : List Bool} (large : 23≤n)
    (mass : 128*X=243*n+251) (tower : 2^j*(Y+1)=3^j*(X+1))
    (cheap : p<n) (short : w.length<j+4) (path : Route w p (4*Y)) : False := by
  have scope := at_least tower
  have cap := growth path (by omega : w.length≤j+3)
  have bad : 3^j*(27*n) < 3^j*(27*n) := calc
    _ < 3^j*(24*(X+1)) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 2^(j+3)*(3*(Y+1)) := by
      calc
        _ = 24*(3^j*(X+1)) := by ring
        _ = _ := by rw [←tower,pow_add]; ring
    _ ≤ 2^(j+3)*(4*Y+1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 3^(j+3)*(p+1) := cap
    _ ≤ 3^j*(27*n) := by
      rw [pow_add,show (3:ℕ)^3=27 by decide,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  exact bad.false

private theorem small_even_count {e z : ℕ} (small : z≤80) (bound : 2741*3^e≤729*(z+2^e)) : e≤2 := by
  by_contra! more
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3≤e)
  have tr := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) k
  have pos : 0<(3:ℕ)^k := by positivity
  have support := Nat.le_mul_of_pos_right 80 pos
  rw [pow_add,pow_add] at bound
  norm_num at bound
  omega

private theorem few_even {v : List Bool} {j z : ℕ} (len : v.length=j+6) (small : z≤80)
    (form : 2741*3^j=3^odds v*z+(offset v+2^v.length)) : v.length-odds v≤2 := by
  apply small_even_count small
  let e := v.length-odds v
  have exp : odds v+e=j+6 := by dsimp only [e]; rw [Nat.add_sub_of_le (odds_le v),len]
  have mass : 2741*3^j ≤ 3^odds v*(z+2^e) := by
    rw [form,Nat.mul_add]
    exact Nat.add_le_add_left (shifted_offset v) _
  apply Nat.le_of_mul_le_mul_left (c:=3^j) _ (by positivity)
  change 3^j*(2741*3^e) ≤ 3^j*(729*(z+2^e))
  calc
    _ = (2741*3^j)*3^e := by ring
    _ ≤ (3^odds v*(z+2^e))*3^e := Nat.mul_le_mul_right _ mass
    _ = 3^(odds v+e)*(z+2^e) := by rw [pow_add]; ring
    _ = _ := by rw [exp,pow_add]; ring

private theorem scaled_cap {D O P Z z n : ℕ} (large : 23≤n) (dp : 0<D)
    (low : 2741*P=D*z+O) (high : 2*(D*Z+O)=P*(243*n+379)) :
    z*n≤23*Z := by
  apply Nat.le_of_mul_le_mul_left (c:=2*D) _ (by positivity)
  have ofit := Nat.mul_le_mul_right O large
  nlinarith only [congrArg (·*(2*n)) low,congrArg (·*23) high,ofit,Nat.zero_le (P*n),Nat.zero_le P]

private theorem last_six {j H n X Y Z p : ℕ} {a v : List Bool} (large : 23≤n)
    (mass : 128*X=243*n+251) (phase : 64*X ≡ 2677 [MOD 3^H])
    (tower : 2^j*(Y+1)=3^j*(X+1)) (cp : 0<p) (cheap : p<n)
    (len : v.length=j+6) (cost : odds a+odds v≤H+j) (pre : Route a p Z) (tail : Route v Z Y) :
    ∃ z≤80, 2741*3^j=3^odds v*z+(offset v+2^v.length) ∧ v.length-odds v≤2 := by
  let D := 3^odds v
  let O := offset v+2^v.length
  let P := 3^j
  have dp : 0<D := by dsimp only [D]; positivity
  have pp : 0<P := by dsimp only [P]; positivity
  have eqn := (route_iff ..).mp tail
  have actual : D*Z+O=P*(64*(X+1)) := calc
    _ = 2^v.length*(Y+1) := by dsimp only [D,O]; rw [Nat.mul_add,eqn]; ring
    _ = 64*(2^j*(Y+1)) := by rw [len,pow_add]; ring
    _ = _ := by dsimp only [P]; rw [tower]; ring
  have near : P*(64*(X+1)) ≡ 2741*P [MOD 3^(H+j)] := by
    have eq := (phase.add_right 64).mul_left' P
    rw [show 3^(H+j)=P*3^H by dsimp [P];rw [Nat.add_comm H,pow_add],
      show 64*(X+1)=64*X+64 by ring,Nat.mul_comm 2741 P]
    exact eq
  have lesser : O<2741*P := calc
    _ ≤ 3^v.length := loose_offset v
    _ = 729*P := by dsimp only [P]; rw [len,pow_add]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) pp
  have equiv : O ≡ P*(64*(X+1)) [MOD D] :=
    (Nat.modEq_iff_exists_eq_add (by omega)).mpr ⟨Z,by omega⟩
  have both := equiv.trans (near.of_dvd (pow_dvd_pow 3 (by omega : odds v≤H+j)))
  obtain ⟨z,form⟩ := (Nat.modEq_iff_exists_eq_add lesser.le).mp both
  have low : 2741*P=D*z+O := by omega
  have zp : 0<z := by
    by_contra! dead
    rw [show z=0 by omega,Nat.mul_zero,Nat.zero_add] at low
    omega
  have spread := Nat.mul_le_mul_left P (by omega : 2741≤64*(X+1))
  have scope : z≤Z := Nat.le_of_mul_le_mul_left (c:=D) (by rw [Nat.mul_comm P 2741] at spread; omega) dp
  have narrow := near.of_dvd (pow_dvd_pow 3 (by omega : odds v+odds a≤H+j))
  rw [←actual,low,pow_add] at narrow
  have share := Nat.ModEq.mul_left_cancel' dp.ne' (Nat.ModEq.add_right_cancel' O narrow)
  obtain ⟨s,_,shadow,price⟩ := center zp scope share cp pre
  have high : 2*(D*Z+O)=P*(243*n+379) := calc
    _ = P*(128*(X+1)) := by rw [actual]; ring
    _ = _ := by rw [Nat.mul_add,mass]
  have scale := scaled_cap large dp low high
  have compare := price.trans_lt ((Nat.mul_lt_mul_of_pos_left cheap zp).trans_le scale)
  rw [Nat.mul_comm 23 Z] at compare
  have floor := (small_orbits (Nat.lt_of_mul_lt_mul_left compare) a.length).1
  rw [(itinerary shadow).1] at floor
  exact ⟨z,floor,low,few_even len floor low⟩

private theorem odd_offset {w : List Bool} (all_odd : odds w=w.length) :
    offset (w++[false,false])+2^w.length=3^w.length := by
  induction w with
  | nil => decide
  | cons bit w ih =>
    cases bit with
    | false =>
      have bound := odds_le w
      simp only [odds,List.length_cons] at all_odd
      omega
    | true =>
      simp only [odds,List.length_cons,Nat.add_right_cancel_iff] at all_odd
      have eq := ih all_odd
      simp only [List.cons_append,offset,odds_append,odds,Nat.add_zero,all_odd,List.length_cons,pow_succ]
      nlinarith only [eq]

private theorem no_terminal_pair {j z : ℕ} (positive : 0<j)
    (eq : 2741*3^j=3^(j+4)*(z+1)+3*2^(j+4)) : False := by
  by_cases one : j=1
  · subst j
    norm_num at eq
    omega
  have d1 : 9 ∣ 2741*3^j := (show 3^2 ∣ 3^j from pow_dvd_pow 3 (by omega)).mul_left _
  have d2 : 9 ∣ 3^(j+4)*(z+1) := (show 3^2 ∣ 3^(j+4) from pow_dvd_pow 3 (by omega)).mul_right _
  rw [eq] at d1
  have imp : 3 ∣ 2^(j+4) := by omega
  exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow imp)

private theorem no_even_tail {n X Y p j H : ℕ} {w : List Bool} (large : 23≤n)
    (mass : 128*X=243*n+251) (phase : 64*X ≡ 2677 [MOD 3^H]) (jp : 0<j)
    (tower : 2^j*(Y+1)=3^j*(X+1)) (cp : 0<p) (cheap : p<n) (budget : odds w≤H+j)
    (pre : Route w p (4*Y)) : False := by
  by_cases short : w.length<j+4
  · exact short_doubles large mass tower cheap short pre
  let a := w.take (w.length-(j+4))
  let u := w.drop (w.length-(j+4))
  let v := u++[false,false]
  have join : a++u=w := List.take_append_drop ..
  have clock : u.length=j+4 := by dsimp only [u]; rw [List.length_drop]; omega
  have len : v.length=j+6 := by dsimp only [v]; rw [List.length_append,clock]; rfl
  have ov : odds v=odds u := by simp [v,odds_append,odds]
  have cost : odds a+odds v≤H+j := by rw [ov,←odds_append,join]; exact budget
  obtain ⟨Z,first,back⟩ := (route_append a u p (4*Y)).mp (join ▸ pre)
  have evens : Route [false,false] (4*Y) Y := ⟨2*Y,by omega,Y,rfl,rfl⟩
  have tail := (route_append u [false,false] Z Y).mpr ⟨4*Y,back,evens⟩
  obtain ⟨z,_,form,room⟩ := last_six large mass phase tower cp cheap len cost first tail
  have full : odds u=u.length := by rw [len,ov] at room; have :=odds_le u; omega
  have delta := odd_offset full
  change offset v+2^u.length=3^u.length at delta
  rw [ov,full,clock,len] at form
  rw [clock] at delta
  rw [show j+6=(j+4)+2 by omega,pow_add 2 (j+4) 2] at form
  apply no_terminal_pair jp (z:=z)
  nlinarith only [form,delta]

/-- Each forced odd step adds one to the prohibited incoming odd budget. -/
theorem tower {n X H : ℕ} (large : 23≤n) (mass : 128*X=243*n+251)
    (phase : 64*X ≡ 2677 [MOD 3^H]) (j : ℕ) {Y p : ℕ} {w : List Bool}
    (relation : 2^j*(Y+1)=3^j*(X+1)) (cp : 0<p) (cheap : p<n) (path : Route w p Y) :
    H+j<odds w := by
  induction j generalizing Y w with
  | zero =>
    simp only [pow_zero,one_mul,Nat.add_left_inj] at relation
    subst Y
    exact OriginalRowZeroSevenTicks.seventh large mass phase cp cheap path
  | succ j ih =>
    by_contra! budget
    have scope := at_least relation
    have div : 3 ∣ Y+1 := by
      have whole : 3 ∣ 2^(j+1)*(Y+1) := relation ▸ (dvd_pow_self 3 (Nat.succ_ne_zero j)).mul_right _
      exact ((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left whole
    rcases w.eq_nil_or_concat' with rfl | ⟨u,t,rfl⟩
    · change p=Y at path
      omega
    obtain ⟨z,pre,last⟩ := (route_append u [t] p Y).mp path
    rw [odds_append] at budget
    cases t with
    | true =>
      obtain ⟨y,step,rfl⟩ := last
      have before : 2^j*(z+1)=3^j*(X+1) := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
        calc
          _ = 2^j*(3*(z+1)) := by ring
          _ = 2^(j+1)*(y+1) := by rw [show 3*(z+1)=2*(y+1) by omega,pow_succ]; ring
          _ = _ := by rw [relation,pow_succ]; ring
      have bad := ih before pre
      change odds u+1≤H+(j+1) at budget
      omega
    | false =>
      obtain ⟨y,step,rfl⟩ := last
      rcases u.eq_nil_or_concat' with rfl | ⟨a,t,rfl⟩
      · change p=z at pre
        omega
      obtain ⟨v,earlier,next⟩ := (route_append a [t] p z).mp pre
      cases t with
      | true =>
        obtain ⟨x,bad,rfl⟩ := next
        omega
      | false =>
        obtain ⟨x,double,rfl⟩ := next
        have final : v=4*y := by omega
        rw [final] at earlier
        rw [odds_append] at budget
        exact no_even_tail large mass phase (Nat.succ_pos _) relation cp cheap (by simp only [odds] at budget;omega) earlier

/-- An incoming path from a smaller source pays at least the target clock
plus the precision. It also exceeds the target's own odd count by more
than the precision plus one. -/
theorem wide_bounds {m w k B H p t i : ℕ} (row : B=10+288*k)
    (address : 77+2187*k=2^(1000*m)*w) (phase : 6*B-1 ≡ 32 [MOD 3^(H+2)])
    (cp : 0<p) (small : p<4*B-1) (clock : t≤7+1000*m)
    (hit : T^[i] p=T^[t] (4*B-1)) :
    H+t ≤ shortcutOddCount i p ∧ H+1+shortcutOddCount t (4*B-1)<shortcutOddCount i p := by
  let n := 4*B-1
  let X := T^[7] n
  let j := 1000*m
  have binary : n=39+2^7*(9*k) := by dsimp only [n]; omega
  have endpt : X=76+2187*k := by
    dsimp only [X]
    rw [binary,shortcutIterate_add_pow,show T^[7] 39=76 by decide,show shortcutSlope 7 39=243 by decide]
    ring
  have mass : 128*X=243*n+251 := by omega
  have near : 64*X ≡ 2677 [MOD 3^(H+6)] := by
    rw [show 64*X=81*(6*B-1)+85 by omega,show 2677=81*32+85 by decide]
    rw [show 3^(H+6)=81*3^(H+2) by rw [show H+6=4+(H+2) by omega,pow_add]; rfl]
    exact (phase.mul_left' 81).add_right 85
  have wp : 0<w := by
    by_contra! dead
    rw [show w=0 by omega,Nat.mul_zero] at address
    omega
  have form : X=2^j*w-1 := by dsimp only [j]; omega
  have last : T^[j] X=3^j*w-1 := by
    rw [form,TriplingProfile214ThickOriginalS.odd_run_endpoint j w wp]
  have relation : 2^j*(T^[j] X+1)=3^j*(X+1) := by
    rw [last,form,Nat.sub_add_cancel (Nat.mul_pos (by positivity : 0<(3:ℕ)^j) wp),
      Nat.sub_add_cancel (Nat.mul_pos (by positivity : 0<(2:ℕ)^j) wp)]
    ring
  obtain ⟨bits,len,run⟩ := words i p
  rw [hit] at run
  change Route bits p (T^[t] n) at run
  obtain ⟨v,vl,follow⟩ := words (7+j-t) (T^[t] n)
  have final : T^[7+j-t] (T^[t] n)=T^[j] X := by
    dsimp only [X]
    rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel clock,Nat.add_comm j 7]
  rw [final] at follow
  have past := (route_append bits v p (T^[j] X)).mpr ⟨T^[t] n,run,follow⟩
  have cost := tower (by omega : 23≤n) mass near j relation cp small past
  rw [odds_append] at cost
  have actual := (itinerary run).2
  have future := (itinerary follow).2
  have remaining := odds_le v
  rw [len] at actual
  rw [vl] at future remaining
  have start : shortcutOddCount 7 n=5 := by
    apply Nat.pow_right_injective (by decide : 2≤3)
    change 3^shortcutOddCount 7 n=3^5
    rw [←shortcutSlope_eq_three_pow,binary,shortcutSlope_add_pow]
    decide
  obtain ⟨r,rl,route⟩ := words j X
  have last_cost := (itinerary route).2
  have last_cap := odds_le r
  rw [rl] at last_cost last_cap
  have full := shortcutOddCount_add 7 j n
  change shortcutOddCount (7+j) n=shortcutOddCount 7 n+shortcutOddCount j X at full
  have split := shortcutOddCount_add t (7+j-t) n
  rw [Nat.add_sub_of_le (show t≤7+j from clock)] at split
  change H+t ≤ shortcutOddCount i p ∧ H+1+shortcutOddCount t n<shortcutOddCount i p
  constructor <;> omega

/-- All early target clocks on an actual wide row, through the prescribed
odd tower. The incoming orbit may run for any number of steps. -/
theorem wide {m w k B H p t i : ℕ} (row : B=10+288*k)
    (address : 77+2187*k=2^(1000*m)*w) (phase : 6*B-1 ≡ 32 [MOD 3^(H+2)])
    (cp : 0<p) (small : p<4*B-1) (clock : t≤7+1000*m)
    (hit : T^[i] p=T^[t] (4*B-1)) : H+(t-7)<shortcutOddCount i p := by
  obtain ⟨time,oddcost⟩ := wide_bounds row address phase cp small clock hit
  omega

#print axioms tower
#print axioms wide_bounds
#print axioms wide
end CollatzConjecture.OriginalRowZeroOddTowerClock
