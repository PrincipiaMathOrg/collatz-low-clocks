import Collatz.Community.Ledger.OneFamilyOwnerAnchor

namespace CollatzConjecture.OneFamilyOwnerDonors
open Function OneFamilyOwnerAnchor
open private run transport from Collatz.Community.Ledger.OneFamilyThirdOrdinarySources
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

private abbrev unit2 (t : ℕ) := 345130814001343251020455+7657578535379760946882656*t

private theorem family2 (t : ℕ) :
    shortcutStep^[60] (owner (2+64*t))=shortcutStep^[5] (unit2 t) ∧
    0<unit2 t ∧ unit2 t%3≠0 ∧ 2*unit2 t<3*owner (2+64*t)+1 := by
  have lhs := run 60 248536158898135096988319 5514387815967906273951744 873612372940900104145529 19383245667680019896796723 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rhs := run 5 345130814001343251020455 7657578535379760946882656 873612372940900104145529 19383245667680019896796723 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show owner (2+64*t)=248536158898135096988319+5514387815967906273951744*t by dsimp [owner];ring]
    exact lhs.trans rhs.symm
  all_goals dsimp [unit2,owner]; omega

private abbrev unit18 (t : ℕ) := 2259525447846283487741119+7657578535379760946882656*t

private theorem family18 (t : ℕ) :
    shortcutStep^[60] (owner (18+64*t))=shortcutStep^[5] (unit18 t) ∧
    0<unit18 t ∧ unit18 t%3≠0 ∧ 2*unit18 t<3*owner (18+64*t)+1 := by
  have lhs := run 60 1627133112890111665476255 5514387815967906273951744 17158271369582715235034129 58149737003040059690390169 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rhs := run 5 2259525447846283487741119 7657578535379760946882656 17158271369582715235034129 58149737003040059690390169 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show owner (18+64*t)=1627133112890111665476255+5514387815967906273951744*t by dsimp [owner];ring]
    exact lhs.trans rhs.symm
  all_goals dsimp [unit18,owner]; omega

private abbrev unit19 (t : ℕ) := 2007429001139468463077386+6461081889226673298932241*t

private theorem family19 (t : ℕ) :
    shortcutStep^[60] (owner (19+64*t))=shortcutStep^[0] (unit19 t) ∧
    0<unit19 t ∧ unit19 t%3≠0 ∧ 2*unit19 t<3*owner (19+64*t)+1 := by
  have lhs := run 60 1713295422514610201006751 5514387815967906273951744 2007429001139468463077386 6461081889226673298932241 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rhs := run 0 2007429001139468463077386 6461081889226673298932241 2007429001139468463077386 6461081889226673298932241 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show owner (19+64*t)=1713295422514610201006751+5514387815967906273951744*t by dsimp [owner];ring]
    exact lhs.trans rhs.symm
  all_goals dsimp [unit19,owner]; omega

private abbrev unit26 (t : ℕ) := 2714109832773635855148100+6461081889226673298932241*t

private theorem family26 (t : ℕ) :
    shortcutStep^[60] (owner (26+64*t))=shortcutStep^[0] (unit26 t) ∧
    0<unit26 t ∧ unit26 t%3≠0 ∧ 2*unit26 t<3*owner (26+64*t)+1 := by
  have lhs := run 60 2316431589886099949720223 5514387815967906273951744 2714109832773635855148100 6461081889226673298932241 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rhs := run 0 2714109832773635855148100 6461081889226673298932241 2714109832773635855148100 6461081889226673298932241 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show owner (26+64*t)=2316431589886099949720223+5514387815967906273951744*t by dsimp [owner];ring]
    exact lhs.trans rhs.symm
  all_goals dsimp [unit26,owner]; omega

private abbrev unit50 (t : ℕ) := 6088314715536163961182447+7657578535379760946882656*t

private theorem family50 (t : ℕ) :
    shortcutStep^[60] (owner (50+64*t))=shortcutStep^[5] (unit50 t) ∧
    0<unit50 t ∧ unit50 t%3≠0 ∧ 2*unit50 t<3*owner (50+64*t)+1 := by
  have lhs := run 60 4384327020874064802452127 5514387815967906273951744 15411046623700915026743071 19383245667680019896796723 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rhs := run 5 6088314715536163961182447 7657578535379760946882656 15411046623700915026743071 19383245667680019896796723 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show owner (50+64*t)=4384327020874064802452127+5514387815967906273951744*t by dsimp [owner];ring]
    exact lhs.trans rhs.symm
  all_goals dsimp [unit50,owner]; omega

private abbrev unit58 (t : ℕ) := 7045512032458634079542779+7657578535379760946882656*t

private theorem family58 (t : ℕ) :
    shortcutStep^[60] (owner (58+64*t))=shortcutStep^[5] (unit58 t) ∧
    0<unit58 t ∧ unit58 t%3≠0 ∧ 2*unit58 t<3*owner (58+64*t)+1 := by
  have lhs := run 60 5073625497870053086696095 5514387815967906273951744 17833952332160917513842662 19383245667680019896796723 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rhs := run 5 7045512032458634079542779 7657578535379760946882656 17833952332160917513842662 19383245667680019896796723 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show owner (58+64*t)=5073625497870053086696095+5514387815967906273951744*t by dsimp [owner];ring]
    exact lhs.trans rhs.symm
  all_goals dsimp [unit58,owner]; omega

def donor (m : ℕ) := match m%64 with
  | 2 => unit2 (m/64)
  | 18 => unit18 (m/64)
  | 19 => unit19 (m/64)
  | 26 => unit26 (m/64)
  | 50 => unit50 (m/64)
  | 58 => unit58 (m/64)
  | _ => anchor m

def UsesUnit (m : ℕ) : Prop := m%64=2 ∨ m%64=18 ∨ m%64=19 ∨ m%64=26 ∨ m%64=50 ∨ m%64=58

private theorem unit_data {m : ℕ} (hit : UsesUnit m) :
    (∃ k, shortcutStep^[60] (owner m)=shortcutStep^[k] (donor m)) ∧
    0<donor m ∧ donor m%3≠0 ∧ 2*donor m<3*owner m+1 := by
  rcases hit with h|h|h|h|h|h
  · have atPoint := family2 (m/64)
    have idn : 2+64*(m/64)=m := by omega
    rw [idn] at atPoint
    rw [show donor m=unit2 (m/64) by simp [donor,h]]
    exact ⟨⟨5,atPoint.1⟩,atPoint.2⟩
  · have atPoint := family18 (m/64)
    have idn : 18+64*(m/64)=m := by omega
    rw [idn] at atPoint
    rw [show donor m=unit18 (m/64) by simp [donor,h]]
    exact ⟨⟨5,atPoint.1⟩,atPoint.2⟩
  · have atPoint := family19 (m/64)
    have idn : 19+64*(m/64)=m := by omega
    rw [idn] at atPoint
    rw [show donor m=unit19 (m/64) by simp [donor,h]]
    exact ⟨⟨0,atPoint.1⟩,atPoint.2⟩
  · have atPoint := family26 (m/64)
    have idn : 26+64*(m/64)=m := by omega
    rw [idn] at atPoint
    rw [show donor m=unit26 (m/64) by simp [donor,h]]
    exact ⟨⟨0,atPoint.1⟩,atPoint.2⟩
  · have atPoint := family50 (m/64)
    have idn : 50+64*(m/64)=m := by omega
    rw [idn] at atPoint
    rw [show donor m=unit50 (m/64) by simp [donor,h]]
    exact ⟨⟨5,atPoint.1⟩,atPoint.2⟩
  · have atPoint := family58 (m/64)
    have idn : 58+64*(m/64)=m := by omega
    rw [idn] at atPoint
    rw [show donor m=unit58 (m/64) by simp [donor,h]]
    exact ⟨⟨5,atPoint.1⟩,atPoint.2⟩
theorem fallback {m : ℕ} (h : ¬UsesUnit m) : donor m=anchor m := by
  unfold UsesUnit at h
  unfold donor
  split <;> simp_all

theorem at_unit {m : ℕ} (h : UsesUnit m) : donor m%3≠0 := (unit_data h).2.2.1

theorem outside (m : ℕ) : ¬Omitted (donor m) := by
  by_cases h : UsesUnit m
  · exact unit_outside (at_unit h)
  · rw [fallback h]; exact anchor_outside m

theorem labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {x m : ℕ}
    (hit : x=owner m ∨ x=rowStart m) : P x ↔ P (donor m) := by
  by_cases h : UsesUnit m
  · obtain ⟨k,meet⟩ := (unit_data h).1
    have fromN := transport hp 60 (owner m)
    rw [meet] at fromN
    exact ((OneFamilyOwnerAnchor.labels hp hit).trans
      (OneFamilyOwnerAnchor.labels hp (Or.inl (Eq.refl (owner m)))).symm).trans
      (fromN.trans (transport hp k _).symm)
  · rw [fallback h]; exact OneFamilyOwnerAnchor.labels hp hit

theorem prices {x m : ℕ} (hit : x=owner m ∨ x=rowStart m) :
    0<donor m ∧ donor m<2*x ∧ 2*donor m<3*x+1 := by
  by_cases h : UsesUnit m
  · have pos := (unit_data h).2.1
    have upper := (unit_data h).2.2.2
    have le : owner m≤rowStart m := by dsimp [owner,rowStart];omega
    have enough : 1 < owner m := by dsimp [owner];omega
    rcases hit with rfl|rfl <;> omega
  · rw [fallback h]; exact OneFamilyOwnerAnchor.prices hit

/-- The only remaining shape in the request census has these ordinary endpoints. -/
theorem exceptional_comparison {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (m : ℕ) :
    (P (512*anchor m+394) ↔ P (9*(512*anchor m+394)-1)) ↔
    (P (211662969541451442860744+239299329230617529590083*m) ↔ P (3*(211662969541451442860744+239299329230617529590083*m)-1)) := by
  have low := run 14 42813408555149881973215114 48403459384128859318566912 211662969541451442860744 239299329230617529590083 m
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have high := run 14 385320676996348937758936025 435631134457159733867102208 634988908624354328582231 717897987691852588770249 m
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l := transport hp 14 (512*anchor m+394)
  have r := transport hp 14 (9*(512*anchor m+394)-1)
  rw [show 512*anchor m+394=42813408555149881973215114+48403459384128859318566912*m by dsimp [anchor];omega] at l
  rw [show 9*(512*anchor m+394)-1=385320676996348937758936025+435631134457159733867102208*m by dsimp [anchor];omega] at r
  rw [low] at l
  rw [high] at r
  rw [show 512*anchor m+394=42813408555149881973215114+48403459384128859318566912*m by dsimp [anchor];omega,
      show 9*(42813408555149881973215114+48403459384128859318566912*m)-1=385320676996348937758936025+435631134457159733867102208*m by omega,
      show 3*(211662969541451442860744+239299329230617529590083*m)-1=634988908624354328582231+717897987691852588770249*m by omega]
  exact ⟨fun h => l.symm.trans (h.trans r), fun h => l.trans (h.trans r.symm)⟩

#print axioms labels
#print axioms prices
#print axioms outside
#print axioms exceptional_comparison
end CollatzConjecture.OneFamilyOwnerDonors
