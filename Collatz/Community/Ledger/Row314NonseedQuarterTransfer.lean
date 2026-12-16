import Collatz.Community.Ledger.Row314DirectQuarterMeetings

/- A fixed ordinary gate chain and its independently landed source anchor.
   All purchases remain at the original child. Price bounds are explicit. -/
namespace CollatzConjecture.Row314NonseedQuarterTransfer
open Function
private abbrev Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

private structure Form where
  constant : ℕ
  slope : ℕ
  deriving DecidableEq

private def value (f : Form) (k : ℕ) : ℕ := f.constant+f.slope*k

private def upper (f : Form) : Form := ⟨9*f.constant-1,9*f.slope⟩

private def endpoint (f : Form) (j : ℕ) : Form :=
  ⟨shortcutStep^[j] f.constant,shortcutSlope j f.constant*(f.slope/2^j)⟩

private theorem endpoint_value (f : Form) (j k : ℕ) (precise : 2^j∣f.slope) :
    shortcutStep^[j] (value f k)=value (endpoint f j) k := by
  obtain ⟨b,hb⟩:=precise
  have q : f.slope/2^j=b := by
    rw [hb,Nat.mul_comm, Nat.mul_div_cancel]
    exact Nat.two_pow_pos j
  unfold value endpoint
  dsimp only
  rw [q,show f.constant+f.slope*k=f.constant+2^j*(b*k) by rw [hb];ring,
    shortcutIterate_add_pow]
  ring

private theorem upper_value (f : Form) (k : ℕ) (pos : 0<f.constant) :
    value (upper f) k=9*value f k-1 := by
  unfold value upper
  dsimp only
  rw [Nat.mul_add]
  have h : (9*f.slope)*k=9*(f.slope*k) := by ring
  omega


private structure Gate where
  form : Form
  clocks : ℕ
  backwards : Bool

private def Gate.entry (g : Gate) : Form :=
  endpoint (if g.backwards then upper g.form else g.form) g.clocks

private def Gate.exit (g : Gate) : Form :=
  endpoint (if g.backwards then g.form else upper g.form) g.clocks


private def connects : Form → List Gate → Form → Bool
  | x,[],y => decide (x=y)
  | x,g::gs,y => decide (x=g.entry) && connects g.exit gs y

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem endpoints_labels {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {j k : ℕ} (pos : 0<f.constant) (precise : 2^j∣f.slope) :
    (P (value f k) ↔ P (value (endpoint f j) k)) ∧
    (P (9*value f k-1) ↔ P (value (endpoint (upper f) j) k)) := by
  have first := label inv j (value f k)
  have second := label inv j (value (upper f) k)
  rw [endpoint_value _ _ _ precise] at first
  have twice : 2^j∣(upper f).slope := dvd_mul_of_dvd_right precise _
  rw [endpoint_value _ _ _ twice,upper_value _ _ pos] at second
  exact ⟨first,second⟩


private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (0<g.form.constant ∧ 2^g.clocks ∣ g.form.slope)) = true)
    (links : connects x gs y = true) (t : ℕ) (buy : ∀ g ∈ gs, Q P (value g.form t)) :
    P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true links
    rw [eq]
  | cons g gs ih =>
    obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨entry,tail⟩ := Bool.and_eq_true_iff.mp links
    have e : x=g.entry := of_decide_eq_true entry
    rw [e]
    obtain ⟨pos,prec⟩ := of_decide_eq_true ok
    obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
    have forward := (left.symm.trans (buy g (by simp))).trans right
    have step : P (value g.entry t) ↔ P (value g.exit t) := by
      cases hh : g.backwards
      · simpa [Gate.entry,Gate.exit,hh] using forward
      · simpa [Gate.entry,Gate.exit,hh] using forward.symm
    exact step.trans (ih rest tail fun k hk => buy k (List.mem_cons_of_mem _ hk))

private theorem transport {a b c d : Prop} (left : a ↔ c) (right : b ↔ d) :
    (a ↔ b) ↔ (c ↔ d) := by
  constructor
  · intro middle
    exact left.symm.trans (middle.trans right)
  · intro middle
    exact left.trans (middle.trans right.symm)

private theorem split_links {g : Gate} {after : List Gate} {x y : Form}
    (before : List Gate) (links : connects x (before ++ g::after) y = true) :
    connects x before g.entry = true ∧ connects g.exit after y = true := by
  induction before generalizing x with
  | nil =>
    exact Bool.and_eq_true_iff.mp links
  | cons first rest ih =>
    obtain ⟨entry, tail⟩ := Bool.and_eq_true_iff.mp links
    obtain ⟨headLinks, suffix⟩ := ih tail
    exact ⟨Bool.and_eq_true_iff.mpr ⟨entry, headLinks⟩, suffix⟩

private theorem selected_gate_iff {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {clock : ℕ} {before after : List Gate} {selected : Gate}
    (source_positive : 0<f.constant) (source_precise : 2^clock ∣ f.slope)
    (safe : (before ++ selected::after).all
      (fun g => decide (0<g.form.constant ∧ 2^g.clocks ∣ g.form.slope)) = true)
    (links : connects (endpoint f clock) (before ++ selected::after)
      (endpoint (upper f) clock) = true)
    (t : ℕ)
    (buy_before : ∀ g ∈ before, Q P (value g.form t))
    (buy_after : ∀ g ∈ after, Q P (value g.form t)) :
    Q P (value f t) ↔ Q P (value selected.form t) := by
  have before_safe : before.all
      (fun g => decide (0<g.form.constant ∧ 2^g.clocks ∣ g.form.slope)) = true := by
    apply List.all_eq_true.mpr
    intro g member
    exact List.all_eq_true.mp safe g (List.mem_append_left _ member)
  have after_safe : after.all
      (fun g => decide (0<g.form.constant ∧ 2^g.clocks ∣ g.form.slope)) = true := by
    apply List.all_eq_true.mpr
    intro g member
    exact List.all_eq_true.mp safe g (List.mem_append_right _ (List.mem_cons_of_mem _ member))
  have selected_safe : 0<selected.form.constant ∧ 2^selected.clocks ∣ selected.form.slope :=
    of_decide_eq_true (List.all_eq_true.mp safe selected
      (List.mem_append_right _ (List.mem_cons_self ..)))
  obtain ⟨headLinks, suffix⟩ := split_links before links
  have left := labels inv before_safe headLinks t buy_before
  have right := labels inv after_safe suffix t buy_after
  obtain ⟨source_left, source_right⟩ := endpoints_labels inv (k:=t) source_positive source_precise
  obtain ⟨gate_left, gate_right⟩ := endpoints_labels inv (k:=t) selected_safe.1 selected_safe.2
  have gate_iff : Q P (value selected.form t) ↔
      (P (value selected.entry t) ↔ P (value selected.exit t)) := by
    cases direction : selected.backwards
    · simpa only [Q, Gate.entry, Gate.exit, direction, Bool.false_eq_true, ite_false]
        using transport gate_left gate_right
    · have reverse : (P (value selected.form t) ↔ P (9*value selected.form t-1)) ↔
          (P (value (endpoint (upper selected.form) selected.clocks) t) ↔
            P (value (endpoint selected.form selected.clocks) t)) := by
        constructor
        · intro h
          exact (gate_left.symm.trans (h.trans gate_right)).symm
        · intro h
          exact gate_left.trans (h.symm.trans gate_right.symm)
      simpa only [Q, Gate.entry, Gate.exit, direction, ite_true] using reverse
  exact (transport source_left source_right).trans
    ((transport left right.symm).trans gate_iff.symm)


set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

private def selected : Gate := ⟨⟨14544082,6718464⟩,10,false⟩
private def sideGates : List Gate := [⟨⟨158860161586,73383542784⟩,25,true⟩,
  ⟨⟨2259344521522,1043677052928⟩,32,true⟩,
  ⟨⟨9037378086706,4174708211712⟩,34,true⟩,
  ⟨⟨334717707826,154618822656⟩,34,false⟩,
  ⟨⟨81336403030834,37572373905408⟩,34,false⟩,
  ⟨⟨40668201515314,18786186952704⟩,33,true⟩,
  ⟨⟨18074756228914,8349416423424⟩,35,false⟩,
  ⟨⟨6588248645440306,3043362286338048⟩,34,true⟩,
  ⟨⟨4518689057074,2087354105856⟩,33,true⟩,
  ⟨⟨669435415858,309237645312⟩,35,false⟩,
  ⟨⟨564836135986,260919263232⟩,30,true⟩,
  ⟨⟨9037378178866,4174708211712⟩,34,false⟩,
  ⟨⟨1004153130802,463856467968⟩,34,true⟩,
  ⟨⟨366013816256818,169075682574336⟩,33,true⟩,
  ⟨⟨669435420466,309237645312⟩,35,true⟩]

private theorem comparison_iff {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (buy : ∀ g ∈ sideGates, Q P (value g.form t)) :
    Q P (25856146+11943936*t) ↔ Q P (14544082+6718464*t) := by
  change Q P (value ⟨25856146,11943936⟩ t) ↔ Q P (value selected.form t)
  apply selected_gate_iff inv (clock:=14) (before:=[]) (after:=sideGates)
    (by decide) (by decide) (by decide +kernel)
    (by norm_num [selected, sideGates, connects, Gate.entry, Gate.exit,
      endpoint, upper, Function.iterate_succ_apply, shortcutStep, shortcutSlope,
      Nat.even_iff]) t
  · intro g member
    cases member
  · exact buy

private def sideCheck (g : Gate) : Bool := decide
    (0<g.form.constant ∧ g.form.constant%9=1 ∧ g.form.slope%9=0 ∧
      g.form.constant<2^30*14544082 ∧ g.form.slope≤2^30*6718464)

private theorem checked : sideGates.all sideCheck = true := by decide +kernel

private theorem side_budget {g : Gate} (member : g ∈ sideGates) (t : ℕ) :
    0<value g.form t ∧ value g.form t%9=1 ∧
      value g.form t<2^30*(14544082+6718464*t) := by
  have cert := of_decide_eq_true (List.all_eq_true.mp checked g member)
  change 0<g.form.constant ∧ g.form.constant%9=1 ∧ g.form.slope%9=0 ∧
    g.form.constant<2^30*14544082 ∧ g.form.slope≤2^30*6718464 at cert
  obtain ⟨positive,row,flat,base,slope⟩ := cert
  refine ⟨by unfold value; omega, ?_, ?_⟩
  · simp only [value, Nat.add_mod, Nat.mul_mod, row, flat, Nat.zero_mul,
      Nat.zero_mod, Nat.add_zero]
  · calc
      value g.form t = g.form.constant+g.form.slope*t := rfl
      _ < 2^30*14544082+(2^30*6718464)*t :=
        Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t slope)
      _ = 2^30*(14544082+6718464*t) := by ring

private theorem comparison_iff_at_child {P : ℕ → Prop} {W : ℕ → ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (child_budget : 2^30*(14544082+6718464*t) ≤ W (14544082+6718464*t))
    (side_fees : ∀ g ∈ sideGates, W (value g.form t) ≤ value g.form t)
    (below : ∀ d : ℕ, 0<d → d%9=1 → W d<W (14544082+6718464*t) → Q P d) :
    Q P (25856146+11943936*t) ↔ Q P (14544082+6718464*t) := by
  apply comparison_iff inv t
  intro g member
  obtain ⟨positive,row,small⟩ := side_budget member t
  exact below _ positive row ((side_fees g member).trans_lt (small.trans_le child_budget))

private theorem source_larger (t : ℕ) :
    14544082+6718464*t < 25856146+11943936*t ∧
      9*(25856146+11943936*t) = 16*(14544082+6718464*t)+2 := by
  constructor
  · omega
  · ring

private theorem follow {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (m n : ℕ) : P n ↔ P (shortcutStep^[m] n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

private theorem meeting_label {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (m x y : ℕ)
    (meeting : shortcutStep^[m] x = shortcutStep^[m] y) : P x ↔ P y := by
  have right := follow inv m y
  rw [← meeting] at right
  exact (follow inv m x).trans right.symm

private theorem quarter_at_original_child {P : ℕ → Prop} {W : ℕ → ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (child_budget : 2^30*(19168884946+880602513408*k) ≤ W (19168884946+880602513408*k))
    (side_fees : ∀ g ∈ sideGates,
      W (value g.form (2851+131072*k)) ≤ value g.form (2851+131072*k))
    (below : ∀ d : ℕ, 0 < d → d%9=1 → W d < W (19168884946+880602513408*k) → Q P d) :
    Q P (19168884946+880602513408*k) := by
  have ce : 14544082+6718464*(2851+131072*k)=19168884946+880602513408*k := by ring
  have be : 25856146+11943936*(2851+131072*k)=
      14750664850+19327352832*(1+81*k) := by ring
  have merge := Row314DirectQuarterMeetings.ray4_subfamily_meet (1+81*k)
  have seed : Q P (25856146+11943936*(2851+131072*k)) := by
    rw [be]
    exact meeting_label inv 31 (14750664850+19327352832*(1+81*k))
      (9*(14750664850+19327352832*(1+81*k))-1) merge
  have transport := comparison_iff_at_child inv (2851+131072*k)
    (by simpa only [ce] using child_budget) side_fees (by simpa only [ce] using below)
  simpa only [ce] using transport.mp seed


def sideCallers (k : ℕ) : List ℕ :=
  let t := 2851+131072*k
  [158860161586+73383542784*t,
   2259344521522+1043677052928*t,
   9037378086706+4174708211712*t,
   334717707826+154618822656*t,
   81336403030834+37572373905408*t,
   40668201515314+18786186952704*t,
   18074756228914+8349416423424*t,
   6588248645440306+3043362286338048*t,
   4518689057074+2087354105856*t,
   669435415858+309237645312*t,
   564836135986+260919263232*t,
   9037378178866+4174708211712*t,
   1004153130802+463856467968*t,
   366013816256818+169075682574336*t,
   669435420466+309237645312*t]

theorem nonseed_quarter_paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (child_budget : 2^30*(19168884946+880602513408*k) ≤ W (19168884946+880602513408*k))
    (side_fees : ∀ d ∈ sideCallers k, W d ≤ d)
    (below : ∀ d : ℕ, 0 < d → d%9=1 → W d < W (19168884946+880602513408*k) →
      (P d ↔ P (9*d-1))) :
    P (19168884946+880602513408*k) ↔ P (9*(19168884946+880602513408*k)-1) := by
  apply quarter_at_original_child inv k child_budget ?_ below
  intro g member
  apply side_fees
  change value g.form (2851+131072*k) ∈ sideGates.map (fun x => value x.form (2851+131072*k))
  exact List.mem_map.mpr ⟨g,member,rfl⟩

#print axioms nonseed_quarter_paid
end CollatzConjecture.Row314NonseedQuarterTransfer
