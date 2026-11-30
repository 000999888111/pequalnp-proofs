import PEqualNP.Defs





namespace PEqualNP.Outside.L_meta_114377_aux
namespace CoreSigned



section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

set_option maxRecDepth 100000 in
theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

set_option maxRecDepth 100000 in
theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

set_option maxRecDepth 100000 in
theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

set_option maxRecDepth 100000 in
theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def F (x : Fin 7 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 3) || (x 1 && x 5) || (x 2 && x 3) || (x 2 && x 4)

end CoreSigned

namespace SignedProjection
variable {α β : Type} [DecidableEq α] [DecidableEq β] [Zero β]

def avail (pin : α → β) (S : Finset α) := (S.image pin).erase 0
def lost (pin : α → β) (S : Finset α) := (S.filter fun x => pin x = 0).card

theorem avail_mem (pin : α → β) {S : Finset α} {x : β} :
    x ∈ avail pin S ↔ x ≠ 0 ∧ ∃ a ∈ S, pin a = x := by simp [avail]

theorem avail_mono (pin : α → β) {S T : Finset α} (h : S ⊆ T) : avail pin S ⊆ avail pin T := by
  intro y hy
  obtain ⟨hn,x,hx,rfl⟩ := (avail_mem pin).mp hy
  exact (avail_mem pin).mpr ⟨hn,x,h hx,rfl⟩

theorem avail_cases (pin : α → β) {S : Finset α} {c : α} {x : β} (h : x ∈ avail pin (insert c S)) :
    x = pin c ∨ x ∈ avail pin S := by
  obtain ⟨hn,y,hy,rfl⟩ := (avail_mem pin).mp h
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact Or.inl rfl
  · exact Or.inr ((avail_mem pin).mpr ⟨hn,y,hy,rfl⟩)

theorem lost_insert (pin : α → β) (c : α) (S : Finset α) :
    lost pin (insert c S) = lost pin S + (if pin c = 0 ∧ c ∉ S then 1 else 0) := by
  by_cases mem : c ∈ S
  · rw [Finset.insert_eq_of_mem mem,ite_eq_right (fun q => q.2 mem),Nat.add_zero]
  · by_cases h : pin c = 0
    · rw [ite_eq_left ⟨h,mem⟩]
      unfold lost
      rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem]
      exact fun q => mem (Finset.mem_filter.mp q).1
    · rw [ite_eq_right (fun q => h q.1),Nat.add_zero]
      unfold lost
      rw [Finset.filter_insert,ite_eq_right h]

theorem projected (pin : α → β) (ops : α → α → Finset α) (ops2 : β → β → Finset β) (goal : α)
    (hgoal : pin goal ≠ 0)
    (maps : ∀ {a b c}, c ∈ ops a b → pin c ∈ ops2 (pin a) (pin b))
    (idA : ∀ {a b c}, c ∈ ops2 a b → a = 0 → c = 0 ∨ c = b)
    (idB : ∀ {a b c}, c ∈ ops2 a b → b = 0 → c = 0 ∨ c = a)
    (idS : ∀ {a b c}, c ∈ ops2 a b → a = b → c = 0 ∨ c = b)
    {k : Nat} {S : Finset α} (h : CoreSigned.live ops goal k S) :
    ∃ j, j + lost pin S ≤ k ∧ ∃ T ⊆ avail pin S, CoreSigned.live ops2 (pin goal) j T := by
  induction k generalizing S with
  | zero =>
    change S = {goal} at h
    subst S
    exact ⟨0,by simp [lost,hgoal],{(pin goal)},by simp [avail,hgoal],rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a,_,b,_,ne,c,op,fresh,U,rfl,tail⟩
    · obtain ⟨j,hj,ws,sub,hws⟩ := ih skip
      exact ⟨j,by omega,ws,sub,hws⟩
    let prev := insert a (insert b U)
    have cnew : c ∉ U := fun h => fresh (by simp [h])
    have repr := maps op
    obtain ⟨j,limit,T,sub,path⟩ := ih tail
    have both (ha : pin a = 0) (hb : pin b = 0) : pin c = 0 := by
      exact (idA repr ha).elim id (fun e => e.trans hb)
    have skipcost : lost pin prev ≤ lost pin (insert c U) + 1 := by
      simp only [prev,lost_insert]
      split_ifs <;> grind
    have liftU : avail pin U ⊆ avail pin prev := avail_mono pin (by intro u hu; simp [prev,hu])
    by_cases useful : pin c ∈ T ∧ pin c ∉ avail pin prev
    · have nz := ((avail_mem pin).mp (sub useful.1)).1
      have df (v : α) (hv : v ∈ prev) : pin c ≠ pin v := by
        intro e
        exact useful.2 ((avail_mem pin).mpr ⟨nz,v,hv,e.symm⟩)
      have da := df a (by simp [prev])
      have db := df b (by simp [prev])
      have ha : pin a ≠ 0 := fun e => (idA repr e).elim nz db
      have hb : pin b ≠ 0 := fun e => (idB repr e).elim nz da
      have distinct : pin a ≠ pin b := fun e => (idS repr e).elim nz db
      have vcost : lost pin prev ≤ lost pin (insert c U) := by
        simp only [prev,lost_insert]
        split_ifs <;> grind
      let V := T.erase (pin c)
      have old (v : β) (hv : v ∈ V) : v ∈ avail pin U :=
        (avail_cases pin (sub (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
      let B := insert (pin a) (insert (pin b) V)
      refine ⟨j+1,by change j+1+lost pin prev ≤ k+1; omega,B,?_,Or.inr ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨ha,a,by simp,rfl⟩
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨hb,b,by simp,rfl⟩
        exact liftU (old _ hv)
      · refine ⟨pin a,by simp [B],pin b,by simp [B],distinct,pin c,?_,?_,V,rfl,?_⟩
        · exact repr
        · simp [B,V,da,db]
        · rwa [show insert (pin c) V = T from Finset.insert_erase useful.1]
    · refine ⟨j,by change j+lost pin prev ≤ k+1; omega,T,?_,path⟩
      intro v hv
      rcases avail_cases pin (sub hv) with rfl|old
      · by_contra miss
        exact useful ⟨hv,miss⟩
      · exact liftU old


end SignedProjection

namespace SignedProjection
variable {n : Nat}

def signedOps (a b : BitVec n) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a].toFinset

theorem zero_left {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = 0) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

theorem zero_right {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : b = 0) : c = 0 ∨ c = a := by
  subst b
  simpa [signedOps,or_comm] using h

theorem equal_inputs {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = b) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

def signedPin (mask : BitVec n) (base : Fin n) (x : BitVec n) : BitVec n :=
  (if x[base.val] then ~~~x else x) &&& mask

theorem masked_ops (m : BitVec n) {a b c : BitVec n} (h : c ∈ signedOps a b) :
    c &&& m ∈ signedOps (a &&& m) (b &&& m) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl
  · left; ext i h; simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · right;left; ext i h; simp only [BitVec.getElem_or,BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> simp
  · right;right;left; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide
  · right;right;right; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide

def polarity (b : Bool) (x : BitVec n) := if b then ~~~x else x

theorem polarity_ops (i : Fin n) {a b c : BitVec n} (h : c ∈ signedOps a b) :
    polarity (c[i.val]) c ∈ signedOps (polarity (a[i.val]) a) (polarity (b[i.val]) b) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not] <;>
    cases a[i.val] <;> cases b[i.val] <;>
    simp [polarity,BitVec.not_and,BitVec.not_or,BitVec.and_comm,BitVec.or_comm]

theorem signedPin_ops (m : BitVec n) (i : Fin n) {a b c : BitVec n} (h : c ∈ signedOps a b) :
    signedPin m i c ∈ signedOps (signedPin m i a) (signedPin m i b) :=
  masked_ops m (polarity_ops i h)

theorem live_build {α : Type} [DecidableEq α] {ops : α → α → Finset α} {goal : α}
    {k : Nat} {S V : Finset α} (h : CoreSigned.live ops goal k S) (sub : S ⊆ V) :
    CoreSigned.build ops goal k V := by
  induction k generalizing S V with
  | zero => change S = {goal} at h; subst S; exact sub (Finset.mem_singleton_self _)
  | succ k ih =>
    rcases h with skip|⟨a,ha,b,hb,ne,c,opc,_,rest,eq,tail⟩
    · exact Or.inl (ih skip sub)
    · refine Or.inr ⟨a,sub ha,b,sub hb,ne,c,opc,ih tail ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hr
      · simp
      · exact Finset.mem_insert_of_mem (sub (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)))

end SignedProjection

namespace SignedProjection
variable {α : Type} [DecidableEq α]

def generated (ops : α → α → Finset α) (stock : Finset α) : List (α × α × α) → Finset α → Prop
  | [], result => stock = result
  | (a,b,w) :: rest, result =>
    a ∈ stock ∧ b ∈ stock ∧ a ≠ b ∧ w ∈ ops a b ∧ generated ops (insert w stock) rest result

theorem extend_generated {ops : α → α → Finset α} {goal : α} {stock result : Finset α}
    {recipe : List (α × α × α)} {k : ℕ}
    (h : generated ops stock recipe result) (tail : CoreSigned.build ops goal k result) :
    CoreSigned.build ops goal (k + recipe.length) stock := by
  induction recipe generalizing stock with
  | nil => change stock = result at h; simpa [h] using tail
  | cons step rest ih =>
    obtain ⟨a,b,w⟩ := step
    rcases h with ⟨ha,hb,hn,ho,hrest⟩
    change CoreSigned.build ops goal (k+rest.length+1) stock
    exact Or.inr ⟨a,ha,b,hb,hn,w,ho,ih hrest⟩

theorem pad_build {ops : α → α → Finset α} {goal : α} {S : Finset α} {a b : Nat}
    (le : a ≤ b) (ha : CoreSigned.build ops goal a S) : CoreSigned.build ops goal b S := by
  induction le with
  | refl => exact ha
  | step _ ih => exact Or.inl ih

end SignedProjection

namespace SignedProjection
variable {n : Nat}

theorem exclude_cut (m : BitVec n) (i : Fin n) (goal : BitVec n) (k cap : ℕ)
    (S A U : Finset (BitVec n)) (recipes : List (BitVec n × BitVec n × BitVec n))
    (nonzero : signedPin m i goal ≠ 0)
    (bound : ¬ CoreSigned.build signedOps (signedPin m i goal) cap A)
    (regen : generated signedOps A recipes U) (sub : avail (signedPin m i) S ⊆ U)
    (budget : recipes.length + k ≤ cap + lost (signedPin m i) S) :
    ¬ CoreSigned.live signedOps goal k S := by
  intro h
  obtain ⟨j, hj, T, ht, path⟩ := projected (signedPin m i) signedOps signedOps goal nonzero
    (signedPin_ops m i) zero_left zero_right equal_inputs h
  have localRun := live_build path (ht.trans sub)
  exact bound (pad_build (by omega) (extend_generated regen localRun))

end SignedProjection

namespace SignedProjection
open CoreSigned (live build first_live live_card pairs pick_two live_separates)

abbrev Word := BitVec 128
def signedList (a b : Word) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a]
theorem ops_swap (a b : Word) : signedOps a b = signedOps b a := by
  ext z
  simp only [signedOps, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto
def keepChoices (a b : Word) (r : List Word) : List (List Word) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List Word} {a b : Word} {needed : Finset Word}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : Word} {ws : List Word} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (v : Word) : List Word → List Word
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertW v xs

def ordered (ws : List Word) := ws.foldr insertW []

theorem insertW_perm (v : Word) (ws : List Word) : (insertW v ws).Perm (v :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insertW]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem ordered_perm (ws : List Word) : (ordered ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih => exact (insertW_perm x (ordered xs)).trans (ih.cons x)

theorem perm_set {u v : List Word} (p : u.Perm v) : u.toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (p.mem_iff : a ∈ u ↔ a ∈ v)


def children (k : Nat) (ws : List Word) : List (List Word) :=
  (pairs ws).flatMap fun (a,b,r) => (signedList a b).flatMap fun z =>
    if z ∈ ws then [] else
      (keepChoices a b r).filterMap fun kept =>
        if kept.length ≤ k then some (z :: kept) else none

theorem zero_prune {goal : Word} (nz : goal ≠ 0) {k : Nat} {S : Finset Word}
    (h : live signedOps goal k S) : ∃ j ≤ k, ∃ T ⊆ S.erase 0, live signedOps goal j T := by
  obtain ⟨j,le,T,sub,path⟩ := projected id signedOps signedOps goal nz (fun q => q)
    zero_left zero_right equal_inputs h
  refine ⟨j,by omega,T,?_,path⟩
  simpa [avail] using sub

theorem step_no (goal : Word) (n : Nat) (ws : List Word) (hn : ws.Nodup)
    (done_ : ws ≠ [goal])
    (children_ : ∀ qs ∈ children n ws, ¬ live signedOps goal n qs.toFinset)
    : ¬ live signedOps goal (n+1) ws.toFinset := by
  intro h
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact done_ (singleton_list hn done)
  obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : Word} (hp : ws.Perm (a :: b :: r)) (hmem : (a,b,r) ∈ pairs ws)
      (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ signedOps a b) : False := by
    obtain ⟨kept,hkeep,hnk,hfin⟩ := recover_kept hp hn hset
    have hznew : z ∉ kept := by
      intro hu
      apply hout
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
    have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
    have hraw : live signedOps goal n (z :: kept).toFinset := by simpa [hfin] using tail
    have hc := live_card hraw
    rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
    have hzws : z ∉ ws := by simpa using hout
    have mem : z :: kept ∈ children n ws := by
      apply List.mem_flatMap.mpr
      refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
      simpa only [hzws,ite_false] using
        (List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ n by omega]⟩ :
          (z::kept) ∈ ((keepChoices a b r).filterMap fun kept =>
            if kept.length ≤ n then some (z :: kept) else none))
    exact children_ _ mem hraw
  rcases hm with direct|swap
  · exact go hp direct hs hz
  · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)
end SignedProjection

namespace SignedProjection
abbrev V64 := BitVec 128

def bitAt (w : V64) (n : Nat) := w.getLsbD n
def mismatch (g : V64) (ws : List V64) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V64} {ws : List V64} {p q : Nat} (pp : p < 128) (qq : q < 128)
    (cert : mismatch g ws p q = true) (k : ℕ) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  intro h
  have parts := Bool.and_eq_true_iff.mp cert
  let D : V64 → Prop := fun w => bitAt w p ≠ bitAt w q
  have dg : D g := by simpa [D] using parts.1
  have hop (a b : V64) (z : V64) (hz : z ∈ signedOps a b) (dz : D z) : D a ∨ D b := by
    by_contra! fail
    apply dz
    obtain ⟨ea,eb⟩ := fail
    simp only [D, not_not] at ea eb
    change bitAt a p = bitAt a q at ea
    change bitAt b p = bitAt b q at eb
    simp only [signedOps, List.mem_toFinset,List.mem_cons, List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;>
      simpa only [bitAt, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
        pp,qq,decide_true, Bool.true_and, show a.getLsbD p = a.getLsbD q from ea,
        show b.getLsbD p = b.getLsbD q from eb]
  obtain ⟨x,hx,dx⟩ := CoreSigned.live_separates D dg hop h
  exact dx (beq_iff_eq.mp (List.all_eq_true.mp parts.2 x (List.mem_toFinset.mp hx)))

end SignedProjection

namespace SignedProjection
abbrev View := Word × Fin 128 × Word × List Word × Nat × (Nat → Nat)
abbrev Node := Nat × Nat × List Word × (Nat → Nat)
def vm (v : View) := v.1
def va (v : View) := v.2.1
def vg (v : View) := v.2.2.1
def vs (v : View) := v.2.2.2.1
def vk (v : View) := v.2.2.2.2.1
def vh (v : View) := v.2.2.2.2.2
def nv (a : Node) := a.1
def nk (a : Node) := a.2.1
def ns (a : Node) := a.2.2.1
def nh (a : Node) := a.2.2.2

def recipeRun : Nat → Nat → List Word → Option (List (Word × Word × Word) × List Word)
  | 0, code, ws => if code = 1 then some ([],ws) else none
  | fuel+1, code, ws => if code = 1 then some ([],ws) else
    let i := code % 16
    let j := (code / 16) % 16
    let o := (code / 256) % 4
    match ws[i]?, ws[j]? with
    | some a, some b => if a = b then none else
      let w := (signedList a b).getD o 0
      match recipeRun fuel (code / 1024) (ws++[w]) with
      | some (rs,ws') => some ((a,b,w)::rs,ws')
      | none => none
    | _,_ => none

theorem recipeRun_sound (fuel code : Nat) (ws : List Word) {rs out}
    (h : recipeRun fuel code ws = some (rs,out)) :
    generated signedOps ws.toFinset rs out.toFinset := by
  induction fuel generalizing code ws rs out with
  | zero =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    · contradiction
  | succ k ih =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    split at h <;> try contradiction
    rename_i a b ha hb
    split at h <;> try contradiction
    rename_i ne
    split at h <;> try contradiction
    rename_i tail end_ ht
    cases h
    set r := (code / 256) % 4
    let w := (signedList a b).getD r 0
    change a ∈ ws.toFinset ∧ b ∈ ws.toFinset ∧ a ≠ b ∧ w ∈ signedOps a b ∧ _
    refine ⟨List.mem_toFinset.mpr (List.mem_of_getElem? ha),
      List.mem_toFinset.mpr (List.mem_of_getElem? hb),ne,?_,?_⟩
    · have hr : r < 4 := Nat.mod_lt _ (by decide)
      change w ∈ (signedList a b).toFinset
      simp only [List.mem_toFinset]
      have hr' : r < (signedList a b).length := by simpa [signedList] using hr
      simpa [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr'] using
        (List.getElem_mem (l := signedList a b) (i := r) hr')
    · have eq : (ws++[w]).toFinset = insert w ws.toFinset := by
        ext x
        simp [or_comm]
      rw [← eq]
      exact ih _ _ ht

def ViewOK (v : View) := ¬ CoreSigned.build signedOps (vg v) (vk v) (vs v).toFinset

def cutOK (v : View) (g : Word) (k : Nat) (ws : List Word) (recipe : Nat) : Bool :=
  let p := signedPin (vm v) (va v)
  if p g != vg v || p g == 0 then false else
    match recipeRun 12 recipe (vs v) with
    | none => false
    | some (rs,out) =>
      decide (avail p ws.toFinset ⊆ out.toFinset) &&
      decide (rs.length+k ≤ vk v + lost p ws.toFinset)

theorem cutOK_sound {v : View} {g : Word} {k : Nat} {ws : List Word} {recipe : Nat}
    (hv : ViewOK v) (hc : cutOK v g k ws recipe = true) :
    ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [cutOK] at hc
  split at hc <;> try contradiction
  rename_i ok
  split at hc <;> try contradiction
  rename_i rs out hr
  have parts := Bool.and_eq_true_iff.mp hc
  have good : signedPin (vm v) (va v) g = vg v ∧ signedPin (vm v) (va v) g ≠ 0 := by
    simpa using ok
  apply exclude_cut (vm v) (va v) g k (vk v) ws.toFinset (vs v).toFinset out.toFinset rs good.2
    (good.1 ▸ hv) (recipeRun_sound _ _ _ hr) (of_decide_eq_true parts.1)
    (of_decide_eq_true parts.2)

end SignedProjection
namespace SignedProjection

def quickCut (v : View) (g : Word) (k : Nat) (ws : List Word) (receipt : Nat) : Bool :=
  let p := signedPin (vm v) (va v)
  if p g != vg v || p g == 0 then false else
    match recipeRun 12 receipt (vs v) with
    | none => false
    | some (rs,out) =>
      decide ws.Nodup &&
      ws.all (fun w => p w == 0 || out.contains (p w)) &&
      decide (rs.length+k ≤ vk v + ws.countP (fun w => p w = 0))

theorem quickCut_sound {v : View} {g : Word} {k : Nat} {ws : List Word} {receipt : Nat}
    (hv : ViewOK v) (ok : quickCut v g k ws receipt = true) :
    ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [quickCut] at ok
  split at ok <;> try contradiction
  rename_i good
  split at ok <;> try contradiction
  rename_i rs out hr
  have parts := Bool.and_eq_true_iff.mp ok
  have pp := Bool.and_eq_true_iff.mp parts.1
  have nd := of_decide_eq_true pp.1
  have gg : signedPin (vm v) (va v) g = vg v ∧ signedPin (vm v) (va v) g ≠ 0 := by
    simpa using good
  apply exclude_cut (vm v) (va v) g k (vk v) ws.toFinset (vs v).toFinset out.toFinset rs gg.2
    (gg.1 ▸ hv) (recipeRun_sound _ _ _ hr)
  · intro x hx
    obtain ⟨ne,w,hw,rfl⟩ := (avail_mem _).mp hx
    have has := List.all_eq_true.mp pp.2 w (List.mem_toFinset.mp hw)
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at has
    exact List.mem_toFinset.mpr (has.resolve_left ne)
  · unfold lost
    rw [List.Nodup.card_eq_countP nd]
    exact of_decide_eq_true parts.2

end SignedProjection

namespace SignedProjection.QFast
abbrev Table (α : Type) := Nat × (Nat → Option α)
def get {α : Type} (t : Table α) (i : Nat) : Option α := if i < t.1 then t.2 i else none

def checkHint (views : Table View) (nodes : Table Node) (vID : Nat) (g : Word)
    (k : Nat) (ws : List Word) (hint : Nat) : Bool :=
  let val := hint/4
  match hint % 4 with
  | 0 => mismatch g ws (val % 128) ((val/128)%128)
  | 1 => match (get nodes val) with
    | some a => (nv a == vID) && (nk a == k) && (ns a == ws || ns a == ordered ws)
    | none => false
  | 2 =>
    let j := val % 4
    if j < vID then
      match (get views j) with
      | some v => quickCut v g k ws (val/4)
      | none => false
    else false
  | _ => (k == 0 && ws.toFinset != {g}) || decide (k+1 < ws.toFinset.card)

theorem checkHint_sound {views : Table View} {nodes : Table Node} {vID : Nat} {g : Word}
    {k : Nat} {ws : List Word} {h : Nat}
    (known : ∀ i < vID, ∀ v, (get views i) = some v → ViewOK v)
    (closed : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps g k (ns a).toFinset)
    (ok : checkHint views nodes vID g k ws h = true) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [checkHint] at ok
  split at ok
  · exact mismatch_sound (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ok k
  · split at ok <;> try contradiction
    rename_i a ha
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    have no := closed _ a ha ok.1.1 ok.1.2
    rcases ok.2 with eq | eq
    · exact eq ▸ no
    · rw [eq, perm_set (ordered_perm ws)] at no
      exact no
  · split at ok <;> try contradiction
    rename_i lt
    split at ok <;> try contradiction
    rename_i v hv
    exact quickCut_sound (known _ lt _ hv) ok
  · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
    intro h
    rcases ok with ⟨rfl,ne⟩|wide
    · exact ne h
    · exact (Nat.not_lt_of_ge (CoreSigned.live_card h)) wide

def scanFrom {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, x::xs => f i x && scanFrom f (i+1) xs

theorem scanFrom_sound {α : Type} (f : Nat → α → Bool) {i : Nat} {xs : List α}
    (ok : scanFrom f i xs = true) {x : α} (hx : x ∈ xs) : ∃ j, f j x = true := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ⟨_,parts.1⟩
    · exact ih parts.2 hm

def evalNode (views : Table View) (nodes : Table Node) (a : Node) : Bool :=
  match (get views (nv a)) with
  | none => false
  | some v => decide (ns a).Nodup && (ns a != [vg v]) &&
    match nk a with
    | 0 => true
    | k+1 => scanFrom (fun i ws => checkHint views nodes (nv a) (vg v) k ws (nh a i)) 0
               (children k (ns a))

def evalRoot (views : Table View) (nodes : Table Node) (i : Nat) (v : View) : Bool :=
  scanFrom (fun q ws => checkHint views nodes i (vg v) (vk v) ws (vh v q)) 0 (vs v).sublists

theorem view_from_earlier (views : Table View) (nodes : Table Node) (vID : Nat) (v : View)
    (hv : (get views vID) = some v)
    (earlier : ∀ i < vID, ∀ w, (get views i) = some w → ViewOK w)
    (hroots : evalRoot views nodes vID v = true)
    (hnodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true) :
    ViewOK v := by
  have closed (k : Nat) : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps (vg v) k (ns a).toFinset := by
    induction k with
    | zero =>
      intro i a found owner fuel h
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      exact ok.2 (singleton_list ok.1 h)
    | succ k ih =>
      intro i a found owner fuel
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      apply step_no _ _ _ ok.1.1 ok.1.2
      intro ws hm
      obtain ⟨j,good⟩ := scanFrom_sound _ ok.2 hm
      exact checkHint_sound earlier ih good
  intro build_
  classical
  obtain ⟨S, sub, path⟩ := CoreSigned.compress build_
  let ws := (vs v).filter (· ∈ S)
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (sub hw)
  obtain ⟨q,hq⟩ := scanFrom_sound _ hroots (show ws ∈ (vs v).sublists from
    List.mem_sublists.mpr (List.filter_sublist ..))
  exact checkHint_sound earlier (closed _) hq (eq.symm ▸ path)

theorem whole_sound (views : Table View) (nodes : Table Node)
    (allRoots : ∀ (i : Nat) (v : View), (get views i) = some v → evalRoot views nodes i v = true)
    (allNodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true)
    (i : Nat) (v : View) (hv : (get views i) = some v) : ViewOK v := by
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih => exact view_from_earlier views nodes i v hv ih (allRoots i v hv) allNodes

def checkRootAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get views i) with
  | some v => evalRoot views nodes i v
  | none => true

def checkNodeAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get nodes i) with
  | some a => evalNode views nodes a
  | none => true

def passBlock (check : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => passBlock check start n && check (start+n)

theorem block_at (check : Nat → Bool) {s n i} (ok : passBlock check s n = true)
    (lo : s ≤ i) (hi : i < s+n) : check i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    by_cases lt : i < s+n
    · exact ih parts.1 lt
    · have eq : i = s+n := by omega
      exact eq ▸ parts.2

theorem merge_blocks {c : Nat → Bool} {s a b : Nat} (x : passBlock c s a = true)
    (y : passBlock c (s+a) b = true) : passBlock c s (a+b) = true := by
  induction b with
  | zero => simpa using x
  | succ b ih =>
    have parts := Bool.and_eq_true_iff.mp y
    change passBlock c s (a+b) && c (s+(a+b)) = true
    exact Bool.and_eq_true_iff.mpr ⟨ih parts.1,by simpa [Nat.add_assoc] using parts.2⟩

theorem certified_view (views : Table View) (nodes : Table Node)
    (roots : passBlock (checkRootAt views nodes) 0 views.1 = true)
    (states : passBlock (checkNodeAt views nodes) 0 nodes.1 = true)
    {i : Nat} {v : View} (hv : (get views i) = some v) : ViewOK v := by
  apply whole_sound views nodes _ _ i v hv
  · intro j w hw
    have hj : j < views.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at hw
    have ok := block_at _ roots (i := j) (Nat.zero_le _) (by omega)
    simpa [checkRootAt,hw] using ok
  · intro j a ha
    have hj : j < nodes.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at ha
    have ok := block_at _ states (i := j) (Nat.zero_le _) (by omega)
    simpa [checkNodeAt,ha] using ok

end SignedProjection.QFast
namespace LowerSymSix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or,[0,2]⟩, ⟨.and,[0,3]⟩, ⟨.or,[0,6]⟩, ⟨.and,[1,7]⟩, ⟨.or,[2,6]⟩, ⟨.and,[4,11]⟩, ⟨.and,[5,9]⟩, ⟨.or,[12,13]⟩, ⟨.and,[10,14]⟩, ⟨.or,[8,15]⟩],16⟩

theorem size : witness.size = 10 := rfl

theorem monotone : Monotone2 witness := by
  simp [Monotone2,witness]

set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) =
    Nat.testBit (312082572387519117410281392998510012928) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end LowerSymSix

namespace Direct64
open PEqualNP.CircuitLowerBounds SignedProjection
abbrev W := BitVec 128
abbrev basicOps (a b : W) := signedOps a b
abbrev goal : W := ~~~0xeac8eac8eac8aa00eac8aa88eac0aa00
open CoreSigned (build)
def tableB (x : Fin 7 → Bool) :=
  Nat.testBit (312082572387519117410281392998510012928) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 128 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 128)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,SignedProjection.signedOps] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,SignedProjection.signedOps] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,SignedProjection.signedOps] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,SignedProjection.signedOps] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 128) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#128)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩


def cols : List W := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000]

theorem sample64 : ∀ k : Fin 128, tableB (fun i => (cols.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem zero_open (k : ℕ) {t : W} (av : Finset W) (hz : ∀ u ∈ av, u.getLsbD 0 = false)
    (h : build basicOps t k av) : t.getLsbD 0 = false := by
  induction k generalizing av with
  | zero => exact hz t h
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,_,z,hop,tail⟩
    · exact ih av hz skip
    · apply ih (insert z av) _ tail
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp only [basicOps,signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hop
        rcases hop with rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hz a ha,hz b hb,Bool.false_and,Bool.or_self]
      · exact hz u hu

theorem low (reject : ¬ build basicOps (0xeac8eac8eac8aa00eac8aa88eac0aa00 : W) 8 cols.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = tableB x) : 8 < binaryCost gs := by
  by_contra! low
  have width : cols.length = 7 := rfl
  have init : ∀ u ∈ cols, holds cols.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 128) :
      (gs.foldl step (cols.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 7) : Bool := bit k (cols.getD i.val 0)
    have same : List.ofFn x = cols.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < cols.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (cols.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample64 k
  obtain ⟨t, ht, run⟩ := compile gs o hg cols cols.toFinset init evaluate

  have h0 : ∀ u ∈ cols.toFinset, u.getLsbD 0 = false := by
    intro u hu
    simp only [cols,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rcases ht with rfl|rfl
  · have odd : goal.getLsbD 0 ≠ false := by decide +kernel
    exact odd (zero_open _ _ h0 run)
  · apply reject
    apply pad_build low
    exact run
end Direct64

namespace LowerSymSix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem finish
    (reject : ¬ CoreSigned.build SignedProjection.signedOps (0xeac8eac8eac8aa00eac8aa88eac0aa00 : BitVec 128) 8 Direct64.cols.toFinset) :
∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit (312082572387519117410281392998510012928) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit (312082572387519117410281392998510012928) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro s ⟨C, hg, hs, he⟩
  by_cases neg : ∃ g ∈ C.gates, g.op = .not
  · obtain ⟨g, hm, op⟩ := neg
    have lo := Direct64.low reject C.gates C.output hg he
    have proper : Direct64.binaryCost C.gates < C.gates.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨g, hm, by simp [Direct64.isBinary, op]⟩
    have cap : C.gates.length ≤ s := hs
    exact ⟨witness, monotone, by rw [size]; omega, correct⟩
  · refine ⟨C, ?_, hs, he⟩
    intro g hm
    obtain ⟨hop, hin⟩ := hg g hm
    refine ⟨?_, hin⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (neg ⟨g, hm, h⟩).elim

end LowerSymSix



namespace SignedProjection

def hints (stride bits i : Nat) : Nat := (bits >>> (stride*i)) % (2^stride)

def indexedHints (iw indices vw values i : Nat) : Nat := hints vw values (hints iw indices i)

def v0 : View := ⟨0xcc00cc00cc00cc00cc00cc00cc00cc, 2, 0xc800c800c8000000c8008800c00000, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], 6, (indexedHints 3 0xf522408d2240d522408d2240 15 0x3429d32246068c0918916062c0458)⟩

def v1 : View := ⟨0xcccccccccccccccccccccccccccccccc, 2, 0xc8c8c8c8c8c88800c8c88888c8c08800, [0x88888888888888888888888888888888,0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00cc00cc00cc00cc00,0xcccc0000cccc0000cccc0000cccc0000,0xcccccccc00000000cccccccc00000000,0xcccccccccccccccc0000000000000000], 7, (indexedHints 4 0x8252101042321010625210104232101072521010423210106252101042321010 14 0x129d3068c9160c58116142c18b042c)⟩

def v2 : View := ⟨0xffffffffffffffffffffffffffffffff, 0, 0xeac8eac8eac8aa00eac8aa88eac0aa00, [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000], 8, (indexedHints 4 0xc2928272101010106252423210101010a2928272101010106252423210101010b2928272101010106252423210101010a2928272101010106252423210101010 14 0x169d3068ca1624588160c58216045801610240890024)⟩

def n0 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0080008000800080], (indexedHints 5 0x34e461922319a0303dc0019a06306b4292839cc520c8310020 16 0xe9c868c8c584c58265ca458645804580f4c4c9cc48c448c048c068ca54c0e5c0c58a45c26582458)⟩

def n1 : Node := ⟨0, 4, [0x4c004c004c004c0000000000000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x326861a663948d18412f719a660d632a549418e628c8310020 16 0x4c5864580458874c048ca54c0c5c0e58245c2658868c068c074c8c580c58274ca4582458254cc48c448c)⟩

def n2 : Node := ⟨0, 5, [0x800080008000800080008000800080,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x1917312d5210d420913108d214624801ee035a6614852004b52128398e6290a418820 16 0x868c074c8c584c58a45864580458874c254cc48c048ca54c265800050001274c0e9c068c0e5c0c58265c24584c9c448c)⟩

def n3 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xc8000000c8000000c8000000c80000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3c2871ce4319e23141e211dc26b46c4ad49420e628c8310400 16 0x868c074c8c584c58274c4d980e8c0458874c458cc48c448c048c068c8d980c5c0e580c58265c449c2658)⟩

def n4 : Node := ⟨0, 4, [0xc8000000c8000000c8000000c8,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2ca651ca23196036bdcd2b0ab50d23020e0018a020c0300820 16 0x868c274c84584458054cc4cc4c9c0c9c854c045c26588c58074c4c58068c874c04580e580c5c0c58)⟩

def n5 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xc800c80000000000c800c800000000,0xcc000000cc000000cc000000cc0000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x34e4622a2421a06029e0738cd011804ad49418e62948310020 16 0x74c8c58868c4c58a4580458874c0e8c254c274c4c9c0c5c0e580c58048c068ca54c245c26582458)⟩

def n6 : Node := ⟨0, 4, [0xc800c80000000000c800c8,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2ce4519e232c0af039a0615651a9290a0e1298a12106110020 16 0x74c8c58a4d8065c874c058c848c0c5c0e58049c2658868c274c4c580c582458265ca54c068c048c)⟩

def n7 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xc800c800c800c80000000000000000,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x32a6622a4a89a06029e0738cd011805ad49418e61948310020 16 0x4c58868c074c8c5864580458874c4d98048c068c8d980c5c0e580c58254c274c448c245c26582458)⟩

def n8 : Node := ⟨0, 4, [0xc800c800c800c8,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x3a647226243c0ef4b92069d872056b4a9233a0e62948310820 16 0x4c580e8c065c874c0c9c0c5c0e582658868c068c8c580c58074c2458265c274c448c4c9c254c)⟩

def n9 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xc800c800c800c800c800c800c800c8,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2159413172111622aaaa2268912248094b1090f111c46b1815a8284a0e62148318820 16 0x868c074c8c584c580021001d001900150011000d0e8c065c874c24584d98274c0c9c068c8d980c5c0e580c58448c265c4c9c2658)⟩

def n10 : Node := ⟨0, 5, [0x80008000800080008000800080008,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x191530e9318cd218511084d00bde3224e8499c66b06b1a92141d07314c520c8310400 16 0x868c074c8c584c58a458645804580c9c8d980c5c0e58245c4c9c274c4d98068c0e9c874c0c58265c2458448c)⟩

def n11 : Node := ⟨0, 5, [0x400040004000400040004000400040,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x14f529293210b2224e84a4b149204781cd0318558c832292041d07314c520c8310820 16 0x868c074c8c584c580e8c065c874c254cc48c048ca54c245c265c4d98274c8d98068c0c580e5c24584c9c448c)⟩

def n12 : Node := ⟨0, 5, [0x880000008800000088000000880000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x1936312b4210d320932108d114204781cd031865808a188624a128398e62906218820 16 0x868c0d588c584c58a45864580458c598458cc48c048c8d980e58274c4d9826cc068c0e5c0c58265c245864cc448c)⟩

def n13 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc008800cc008800cc008800cc0088,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2238446f1ba2c8b16b4295132ca408c00043c0e001cd001845a8884a0e63148310020 16 0x868c4d988d98074c8e5c268c0c58274ca4586458c598065c874c254ce4cc24cc068ca54c448c0e5c64cc0e58245c26582458)⟩

def n14 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c800c000c800c000c800c000c8,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3c6a72526421e440460003dc06b48c4ad493a0e62906310020 16 0x868c0d588c584c58274ca45826cc64580458874c254ce4cc4c8c0c8c068ca54c065c0c580658245c26582458)⟩

def n15 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc0004000c0004000c0004000c00040,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3c2871ce4319e23041e001dc06b46c4ad49420e628c8310020 16 0x868c074c8c584c58274ca45864580458874c254cc48c448c048c068ca54c0c5c648c0c58245c26582458)⟩

def n16 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000008800000088], (indexedHints 5 0x99cf31b24319e23041e001dc06b46c5ad493a0e628c8310020 16 0x26cc8c584c58274ca45864580458074c448cc48c64cc848c068ca54c0c5ce48c0c58245c26582458)⟩

def n17 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc004400cc00440000000000000000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x7aa8a1aa631ca2302a0003dc06b46c5ad49320e628c8310020 16 0x4d984c58074c8c586458274ca4580458c598048c068ca54c254cc48c448c0c5c0e580c58245c26582458)⟩

def n18 : Node := ⟨0, 5, [0x88000000880000008800000088,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x1d1a39338210f720516084f50d2849b65169e077b9a46056152128398e62906110400 16 0x868c0d588c584c58a45864580458c598254ce4cc24cca54c0c5c64cc245c265800450041274c068c26cc0e5c0c58003d00392458448c)⟩

def n19 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0044000000cc00cc00440000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x33a46146027bc43039a0080016000b4292839cc52086208020 16 0x868c074c8e5c0c58274ca4584458874c458cc48c448c048c068ca54c0c5c0e5c4c58265c2458)⟩

def n20 : Node := ⟨0, 4, [0x880088008800880088008800880088,0x8800cc00000000008800cc00000000,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x352661be438c4d00bdc1099a608d834ad49418e628c8310820 16 0x74c8c58a4580458874c274c868c4c580e8c254cc48c448c0c5c0e580c58245c26582458048c068ca54c)⟩

def n21 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0044000000440000], (indexedHints 5 0x346067bc4e119a208001019805800a4152839cc52086208020 16 0x274c868c0c580e5c268c64588458874cc48c448c048c068c254c0c5c8e588c58265c2458)⟩

def n22 : Node := ⟨0, 4, [0x880088008800880088008800880088,0x8800cc008800cc0000000000000000,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x32a861aa63948d16aa0a799c668d835ad49418e628c8300820 16 0x4c5864580458874c868c074c8c58274c4d98048c068c8d980c5c0e580c58245c26582458254cc48c448c)⟩

def n23 : Node := ⟨0, 5, [0x440000004400000044000000440000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x15182aef65acb558d1418cb31c8638820f039c56b16010c4352128394c52106218820 16 0x868c074c8e5c268ca4586458065c874c458cc48c048c8d980c5c0e5c00590055274c0051004d068c0c582458265c64cc448c)⟩

def n24 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc800c800c000c000c800c800c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3aa871ce4319e2302a0003dc06b46c4ad49420e628c8310020 16 0x8e8c074c8c584c58a458068c64580458874c254c274c4c8c0c8c0e8ca54c0c5c0e580c58245c26582458)⟩

def n25 : Node := ⟨0, 4, [0x40004000c000c00040004000c000c0,0x880088008800880088008800880088,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3a68724e4421e24741ee6b4ec591440250001cc02948300820 16 0x868c074c8c584c58254cc48c448c048ca54c0c5c0e58274ca458068c645804580c58874c245c26582458)⟩

def n26 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc008800cc000000cc008800cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3c2a71d2631ca23041e001dc06b46c4ad49420e628c8310020 16 0x4d98074c8c58068c4c58274ca45864580458874c254ce48c648c248c268ca54c0c5c0e580c58245c26582458)⟩

def n27 : Node := ⟨0, 4, [0x44000000cc00000044000000cc0000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x34e864ce4949a29741ee6b4cc5a549020e0018a02100300820 16 0x868c274ca4586458254cc48c448c048ca54c245c26582458074c8c58068c4c580458874c0c5c0e580c58)⟩

def n28 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0088008800000000], (indexedHints 5 0xa50f01ce4319e23041e001dc06b46c5ad49420e628c8310020 16 0x68c074c8c584c58274ca45864580458874c448cc48c4d98848c868ca54c0c5c0e580c58245c26582458)⟩

def n29 : Node := ⟨0, 4, [0x44004400cc00cc0000000000000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x326861a663948d18412f719a660d632a549418e628c8310020 16 0x4c5864580458874c048ca54c0c5c0e58245c2658868c068c074c8c580c58274ca4582458254cc48c448c)⟩

def n30 : Node := ⟨0, 5, [0x880088000000000088008800000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x75124139b2135920518086f60d6a4a4e689460f711a4605615212839cc42906110400 16 0xd98074c8c580cd84c58a45824d864580458874c254c4d98a54c8d98e54c0c5c0e58245c265800750071274c068c006d00690c58006500612458448c)⟩

def n31 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc008800880000000000000000], (indexedHints 5 0x3c2871ce4319e23041e001dc06b46c4ad49420e628c8310020 16 0x868c074c8e5c4c58274ce4d864580458874c254cc48c448c048c068ce54c0c5c0e580c58245c26582458)⟩

def n32 : Node := ⟨0, 4, [0xcc00cc00880088,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 4 0x58e538d3cc5b818065a543438987656543431210 16 0x268ce4580458874c8e58868c068c274c0e5c0c58265c2458c48c448c254c)⟩

def n33 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc0088008800cc00cc00880088,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3aaea19d3348c28c04218c4233c4073400084003300b589454a0a7298a41886208020 16 0x81007d868c8d98074c8c58268c274ca4580e8c0458874c458cc48ca54c068c448ce54c0e5c0c58265c2458)⟩

def n34 : Node := ⟨0, 5, [0x8800880000000000880088,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x5907412b4212722091110a0f139c46818b02809290a41886241d07318a42906218820 16 0xd98074c8c580cd84c58a45824d864580458874c458cc48c048c8d98274c4d98068c0e5c0c58265c2458a54c448c)⟩

def n35 : Node := ⟨0, 5, [0x440044000000000044004400000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x14f728ed518cb4184f3084b20c62383de7438ad60d635052141d073148320c4110400 16 0x868c074c8c58268ca4580e8c0458874c254c048ca54c0c5c0e58245c26584d98274c8d98068c4cd80c5864d82458448c)⟩

def n36 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc800c800c800c800c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3d6871ce4319e23041e001dc06b46c4ad49420e628c8310020 16 0xf8c869c0f4c8c584c58274ca45864580458c5984d8cc48c448c048c068c87980c5c0e580c58245c26582458)⟩

def n37 : Node := ⟨0, 4, [0x4000400040004000c000c000c000c0,0x880088008800880088008800880088,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3a68724e4421e24741ee6b4ec591440250001cc02948300820 16 0x868c074c8c584c58254cc48c448c048ca54c0c5c0e58274ca458068c645804580c58874c245c26582458)⟩

def n38 : Node := ⟨0, 5, [0x880088008800880000000000000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x1d08394d7294f628ab4108f314a45302307bcee69585589424a50741cc53148218820 16 0x8c584c582558a458645804584d98c48c048c8d980c5c0e58245c2658274c878c068c874c0c58009500912458a54c448c)⟩

def n39 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc000000000088008800000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3be671ca2319e0303dc001da06306b52929420e628c8310020 16 0x868c074c8c58268c274ca4580e8c0458874c254cc48c048c068ca54c0c5c0e580c58245c26582458)⟩

def n40 : Node := ⟨0, 4, [0xcc00cc0000000000880088,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc00cc00cc0000000000000000], (indexedHints 4 0x5ed537c3bb5a0290656543431871656543432010 16 0x74c8e5ce4580458874cc48c868c274c0e5c0c58265c2458a54c068c048c)⟩

def n41 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000,0xcc00cc00cc00cc0088008800880088], (indexedHints 5 0x511329645444a218c4283c422b84008400434002b00b589494a087298a41886208020 16 0x4d9800a1009d868c074c8e5c4c58a55864580458874c448c274cc48c858c068ca54c0e5c0c58265c2458)⟩

def n42 : Node := ⟨0, 5, [0x88008800880088,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x18a530d9218cd11860f084ce0b5a362d0a324c820c831044139cc53148320c4110400 16 0x8c584c582558a45864580458874c254c4d98858ca54c274c068c878c0e5c0c58265c2458448c)⟩

def n43 : Node := ⟨0, 5, [0x440044004400440000000000000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x1916312b4210d320903108d21462483d00738c769184589424a0e6398a42906218820 16 0x868c074c8e5c4c5864580458874c254c048c0c5c0e58245c26584d98274c8d98068c8d580c58a5582458a54c448c)⟩

def n44 : Node := ⟨0, 4, [0xc000c000c000c000c000c000c000c0,0xc8008800c8008800c8008800c80088,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3a6472460421de4039a0630eb528800a50109cc12948310820 16 0x868c074c8e58268c254cc48c048ca54c0c58274c4d98068c0e8c06580e58874c24582658448c)⟩

def n45 : Node := ⟨0, 4, [0x80088000800880008008800080088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x33a461c603199e3039a0019805ac6a1250239cc510c8310020 16 0x868c074c8c584c58274ca45864580458874c254cc48c048c068ca54c0e580c58448c26582458)⟩

def n46 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc00c0000000cc00cc00c00000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3c2671ca038c467041e0738076b46c4ad49420e628c8310020 16 0x868c074c0c58274ce45824584458874c254cc48c448c048c068ca54c4c5c648c4c58645c4c8c6458)⟩

def n47 : Node := ⟨0, 4, [0xc00cc00000000000c00cc00000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2d2651a2438c4b06bdcd6156550d230a0e1094c508c8310820 16 0x74c8c58a4580458874c254cc48c448c0c5c0e58245c2658274c868c4c580c5864582458048c068ca54c)⟩

def n48 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc00c0000000c00000], (indexedHints 5 0x3be879cc7219e238400f01dc06b46c4ad49420e628c8310020 16 0x868c0c584d98268c2458274ce4588458874c254cc48c448c048c068ca54c8c5c8e588c58a45c4c8ca458)⟩

def n49 : Node := ⟨0, 4, [0xc00cc000c00cc0000000000000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x326861a663948d18412f719a660d632a549418e628c8310020 16 0x4c5864580458874c048ca54c0c5c0e58245c2658868c068c074c8c580c58274ca4582458254cc48c448c)⟩

def n50 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc0000000c0000000c0000000c00000,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x221d47390c6d1a4661885d1645693942307a1c86b58c02d404a507018a00106000820 16 0x868c074c06cc268c45984d98069c0e8cc598874c8f4c00c500c1274c00bd00b90c582458254cc48c048c068ca54c44cc648c449c4c8c00b500b1448c)⟩

def n51 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00c000cc00c00000000000000000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x7aa8a1aa631ca2302a0003dc06b46c5ad49320e628c8310020 16 0x8e9c4c58074c8c586458274ca45804588f4c048c068ca54c254ce4cc448c0c5c0e580c58245c26582458)⟩

def n52 : Node := ⟨0, 4, [0xcc00c000cc00c0,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x322261a20330cc57bd0e6998658d434a12831cc51906208020 16 0x4c586458048ca54c0c5c0e58245c26580e9c068c8c580c58074ca4582458274c4c9c448c)⟩

def n53 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00c000cc00c000cc00c000cc00c0,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x26394c711bd93648eb418d331c8608c0004bc0e00c0d331665292831ce628c8310020 16 0x868c00d100cd0e9c0d588c584c58874c274ca4586458c5988f4c254cc48c048c068ca54c4c9c448c0c5c0e580c58245c26582458)⟩

def n54 : Node := ⟨0, 5, [0xc0000000c0000000c0000000c0,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x14f82dee7458b5288f4108b314851041e0738ad031605092241d07314c52106208020 16 0x868c074c06cc268ca45864580458874c254cc48c048ca54c44cc648c245c26584d98274c0e9c068c0c58c59824584c9c448c)⟩

def n55 : Node := ⟨0, 5, [0xc0000000c0000000c0000000c0000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x151928f1718cb61d507450b32c871041e0738ad60d630292041d07314c520c4208020 16 0x868c0d588c584c584598069c0e8c0458c598254cc48c048ca54c0c5c0e58449c4c8c274c4d9826cc068c874c0c58245864cc448c)⟩

def n56 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c00000000000c000c000000000,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2619497172953628a15109349ccb28c2307a5c5715a20316052928394c52086200420 16 0x868c074c8c58268ca45864580458874c4d98274c0e9c4cd864d8254cc48c048c068ca54c0c5c0e580c58245c265824584c9c448c)⟩

def n57 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00c000c000cc00cc00c000c0,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x5e378ba36756a3a4c6a18d437486d8c1af7b9ac1ac6a02500300063800628c8300820 16 0x4d988e9c068c074c8c584c58274ce4d824580e9c64d8645844d8874c254cc48c0c9ca54c0c5c0e580c58449c4c8c448c)⟩

def n58 : Node := ⟨0, 4, [0x88008800c800c80088008800c800c8,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x33a461c603199e30b9a1099815ac6a0250039cc51906010820 16 0x868c074c8c58268c274ce4d80c8c0658874c254cc48c048c068ca54c44cc0c5824582658448c)⟩

def n59 : Node := ⟨0, 4, [0x880088000800080088008800080008,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x33a461c603199e3039a0019805ac6a1250239cc510c8310020 16 0x868c074c8c584c58274ca45864580458874c254cc48c048c068ca54c648c0c58448c26582458)⟩

def n60 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000c000c0], (indexedHints 5 0x3d26790c7219e238400f01dc01b46c4ad49420e628c8310020 16 0x274c868c4cd8268c245864d8e45884580f4c254cc48c448c048c068ca54c0c5c0e580c58a45c4c8ca458)⟩

def n61 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc000c000c0000000000000000], (indexedHints 5 0x3c2671ca0319e23041e001dc06b46c4ad49420e628c8310020 16 0x868c074c4c58274ca45864580458874c254cc48c448c048c068ca54c0c5c0e580c58245c26582458)⟩

def n62 : Node := ⟨0, 5, [0xc000c00000000000c000c0,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x191b31759294d82d517adaa62d0b304a20840cf715a50316052128398a42906310020 16 0x868c074c8c58268ce4d8069c64d844d8874c254cc48c048ca54c0c5c0e58449c4c8c00f500f1274c0e9c068c0c584cd8245800ed00e9448c)⟩

def n63 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000c00cc000000cc000c00cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3c2a71d2631ca23041e001dc06b46c4ad49420e628c8310020 16 0x8e9c074c8c58068c4c58274ca45844580458874c254cc48c448c248c268ca54c0c5c0e580c58245c26582458)⟩

def n64 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc0000000cc000000c0000000cc0000,0xc000c000c000c000c000c000c000c0,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3ce871ce4319e23041e001dc06b40c4ad49420e628c8310020 16 0x868c274ca4580e8c074c8c584c580458874c254cc48c448c048c068ca54c245c265824580c5c0e580c58)⟩

def n65 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc000c000c00000000], (indexedHints 5 0xa51b31ca231b60303dc0035805ac6a49ce941ce628c8310020 16 0x68c0e9c074c8c584c58274ca458868c8e8c0458874c4c9c848c448c654c0c5c0e580c58245c26582458)⟩

def n66 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xc000c000cc00cc0000000000000000,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x32a6622a4a89a06029e0738cd011805ad49418e61948310020 16 0x4c58868c074c8c5864580458874ca458048c068ca54c0c5c0e580c58254c274c448c245c26582458)⟩

def n67 : Node := ⟨0, 5, [0xc000c00000000000c000c00000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x551ba9359212b82091715aa2a50930ca218042f711a4609625212839cc42906208020 16 0x8e9c074c8c584c58a458069c0e9c0458874c254cc48c0c9ca54c0c5c0e58245c265801090105274c068c010100fd0c5864d82458448c4c9c)⟩

def n68 : Node := ⟨0, 4, [0xc000c000c000c000c000c000c000c0,0xc800c800c800c80088008800880088,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3a68724e4421e24741ee6b4ec591440250001cc02948300820 16 0x868c074c8c5c4c58254cc48c448c048ca54c0c5c0e58274ca458068c645804580c58874c245c26582458)⟩

def n69 : Node := ⟨0, 4, [0x80008000800080088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3c2871ce4319e23041e001dc06b46c4ad49420e628c8310020 16 0x868c074c8c584c58274ca45864580458874c254cc48c448c048c068ca54c0c5c0e580c58245c26582458)⟩

def n70 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c00000000000000000,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2a3951b113195730e361aaa3a50d39460a829e6799c3035805ad49418e628c8300820 16 0x868c074c4c58a45864580458874c4d98274c8d988d58a558254cc48c048c068ca54c0c5c0e580c58245c2658245801150111448c)⟩

def n71 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000c0000000c00000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3d6871ce4319e2383dce69d875ac6a01920420e628c8300820 16 0x78c868c074c8c584c584598a558a458069c0e8c0458874cc48c048c068ca54c0c5c0e580c58449c4c8c448c)⟩

def n72 : Node := ⟨0, 4, [0xcc000000cc000000c0000000c0,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x5ca6b1ca231ae036bdcd6316a48d0301c80018a020c0300820 16 0x8e9c074ca4584458054ce48c448c048c068ca54c045c06588c584c580e9c874c04580e580c5c0c58)⟩

def n73 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000,0xcc00cc00cc00cc00c000c000c000c0], (indexedHints 5 0x52864a4c69c8d110a0243c423384d6b16a499261204800420014a039cc52086200420 16 0x274c878c8e9c0121011d8c584c5824584d98a558a4580e9c874c048c068ca54c0c5c0e580c584c9c448c)⟩

def n74 : Node := ⟨0, 5, [0xc000c000c000c0,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x14f329247210b1241e7314c520c83039a0630ab511240042041cc53148320c4208020 16 0x868c074c4c582558a558254cc48c048ca54c0c5c0e584d98274c0e9c068c0c58874c24584c9c448c)⟩

def n75 : Node := ⟨0, 5, [0xc000c000c000c0000000000000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x18f4310b3210d224602119e273885004206b4c16116450922420e6398a42906208020 16 0x8e9c8c584c5825584d9864580458048c0c5c0e58245c2658274c878c068c874c0c58a5582458a54c448c)⟩

def n76 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc00cc000000000000], (indexedHints 5 0x3d6871ce4319e23041e001dc06b46c4ad49420e628c8310020 16 0x26cc868c4cd88c584c5864d8a4580e8c0458874c64ccc48c448c048c068c654c0c5c0e580c58245c26582458)⟩

def n77 : Node := ⟨0, 4, [0xcc00cc00cc0000000000000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x326861a663948d18412f719a660d632a549418e628c8310020 16 0x4c5864580458874c048ca54c0c5c0e58245c2658868c068c074c8c580c58274ca4582458254cc48c448c)⟩

def n78 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc00000000000000cc000000000000,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x265a4973829537b4ab2a266504a20026007bcae035a01b16352928394c51908310020 16 0x868c074c8c584c580135013126cc4cd8274ca4580e8c0458874c64d8254cc48c048c068ca54c0c5c0e580c5864cc448c245c26582458)⟩

def n79 : Node := ⟨0, 4, [0x880088008800000088008800880000,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x742ae1d2631ca23041e0039a06306b3a927420e628c8310020 16 0x4d980d588c580cd84c58274ca45826cc64580458c598254cc48c048c448ca54c0c5c648c0c58245c26582458)⟩

def n80 : Node := ⟨0, 4, [0x440044004400000044004400440000,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x33e661ca2319a100bdc1099a16042b3a927418e62948308820 16 0x848c054c8c5c4c58274ca4586458045c854cc48c254ca54c448c048c0c5844cc0c5c26582458245c)⟩

def n81 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c0000000c000c000c00000,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3be8794df289e1003dc001da06300b1a923420e61948310020 16 0x868c074c4cd806cc4c58274ca45864580458874c254cc48c048c068ca54c44cc648c448c245c26582458)⟩

def n82 : Node := ⟨0, 4, [0xc000c000c0000000c000c000c0000,0x880088008800880088008800880088,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x89e911ce431c60363dcc6b18b50d23020e0018a020c0300820 16 0x869c05588458069c4c58254cc48c049c448ca54c045c0658a458274c645826cc874c04582658245c2458)⟩

def n83 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00000000000000000000], (indexedHints 5 0x3c2671ca0319e23041e001dc06b46c4ad49420e628c8310020 16 0x4d98074c4c58274ca45864580458c598254cc48c448c048c068ca54c0c5c0e580c58245c26582458)⟩

def n84 : Node := ⟨0, 4, [0xcc00cc00cc0000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000], (indexedHints 5 0x49e7322644890868042f0b9a16116452923420e62148308820 16 0x4c58645844d824cca54c44cc648c245c2658068c26cc0c584cd8074ca4582458274cc48c448c254c)⟩

def n85 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc000000cc00cc00cc0000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x4f53cbe777e315bceb6b3eb404e408801003dc06800c1ad4348c6838c661948310020 16 0x151014d068c4d980c584cd84c58274ca4580149014526cc645844d8c598254cc48c0141013d24cca54c44cc648c448c245c26582458)⟩

def n86 : Node := ⟨0, 5, [0xcc00000000000000cc0000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x15162d0e8a56851a2631964388c7003dc06b4a10316050d2341d07314841886208020 16 0x868c06cc4cd8a4580e8c44d8c598254cc48c048c44cc648c245c2658274c4d9826cc068c0c58245864d8a54c448c)⟩

def n87 : Node := ⟨0, 5, [0xcc00000000000000cc00000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x50e8a131725a8411ea215262948910c1e17042d611645092241d07318a41886208020 16 0x74c8c5806cca45826cc64580458874c254cc48c24cca54c0c5c0e58245c26584d98274c068c4cd80c58c5982458448c64cc)⟩

def n88 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc00cc000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3d6871ce4319e23041e001dc06b46c4ad49420e628c8310020 16 0x274c868c4d588c584c586558a4d864580458a598654cc48c448c048c068c8d980c5c0e580c58245c26582458)⟩

def n89 : Node := ⟨0, 4, [0xcc0000000000cc00cc00000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2d2651a2438c4b06bdcd6156550d230a0e1094c508c8310820 16 0x74c8c58a4580458874c254cc48c448c0c5c0e58245c2658274c868c4c580c5864582458048c068ca54c)⟩

def n90 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc00000000000000000000,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x22f6416b42a26594a28821e502d60021c06b4ac02d60191434a504394c51908310020 16 0x78c868c4d988c584c58274c01650161874c64580458c598a558c48c048c068c0c5c0e580c58a54c448c245c26582458)⟩

def n91 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c0000000c00000,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x3be879ce5289e0703dc001da06300b1a923420e61948310020 16 0x868c074c8c5806cc268c274ca45864580458874c254cc48c048c068ca54c44cc648c448c245c26582458)⟩

def n92 : Node := ⟨0, 4, [0xc000c000c000c000c0000000c0000,0x880088008800880088008800880088,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x61e6c192431b223741ee6b58b50d23020e0018a020c0300820 16 0x8e8c8c584458254ce4cc448c048c068ca54c045c0658a458274c645826cc874c04582658245c2458)⟩

def n93 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000,0xcc00cc00cc00cc00cc000000cc0000], (indexedHints 5 0x55c68c4c6750d39b95289a268000f039a0019805800a190831a50339cc51908310020 16 0x4d98878c0c588c5826cc0171016d274ca45864588558874c254ce4cc048c068ca54c64cc448c245c26582458)⟩

def n94 : Node := ⟨0, 5, [0xcc000000cc0000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x16722c5b0314c518843195e370c6d029805acaa0042048d0339cc5314841886208020 16 0x78c868c074c4d9864588558874cc48c048ca54c245c2658274c26cc068c0c582458a55864cc448c)⟩

def n95 : Node := ⟨0, 5, [0xcc000000cc0000000000000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x19073590421aa41228211a6294883046007bcce69184589424a0e6398a41886208020 16 0x74c4c58a45864580458254ce4cc048ca54c0c5c0e58245c26584d98274c878c068c874c0c58c5982458c58c448c)⟩

def n96 : Node := ⟨0, 4, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc000000cc000000cc0000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x352662424421a26041e0738cd011804ad49418e62948310020 16 0x74c8c58868c4c58274ca4580458874c6458254cc4cc448c0c5c0e580c58048c068ca54c245c26582458)⟩

def n97 : Node := ⟨0, 4, [0xcc000000cc000000cc0000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x34e864ce4949a29741ee6b4cc5a549020e0018a02100300820 16 0x868c274ca4586458254cc48c448c048ca54c245c26582458074c8c58068c4c580458874c0c5c0e580c58)⟩

def n98 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc000000000000000000000000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2579c2ee91daa31a6831ce4302e200260003de07386d331665292831ce628c8310020 16 0x868c4d98878c074c8c584c5801850181a4586458c5980458874c254c274c048c068ca54cc58c448c0c5c0e580c58245c26582458)⟩

def n99 : Node := ⟨0, 4, [0x880088008800880088008800000000,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0xa4e521a6231c1e3039a00316052869120e23184510c8310020 16 0xd98878c868c8c580cd84c582558a45824d864580458874c254cc48c048ca54c648c0c58448c4c8c2458)⟩

def n100 : Node := ⟨0, 4, [0x440044004400440044004400000000,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x2b2051bdc3195a303160015404a46811cc23144510c8310020 16 0x868c054c8e58248c254ce4d80c8c0458874cc48ca54c048c44cc0c58448c449c2458)⟩

def n101 : Node := ⟨0, 5, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000,0xcc00cc00cc00cc00cc00cc00000000], (indexedHints 5 0x56b4a4e511c2031ad631c203035a003dc0035a06306b51ce93990731ce628c8310020 16 0x274c068c4d98878c868c4cd8a558e4d864d80458874c0191018dc48c448ca54c0c5c0e580c58245c26582458)⟩

def n102 : Node := ⟨0, 5, [0xcc00cc00000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x526724a24214a411e0210c627bc8e0b4e100420611645092241cc6290a41886208020 16 0x78c878c074c8c58a4580458874c254c0c5c0e58245c26584d98274c068c4cd80c5864d82458448ca54c)⟩

def n103 : Node := ⟨0, 5, [0xcc00cc0000000000000000,0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 5 0x5266214a421a4410e2211a027bc85005c06b4c16116450922420e6290a41886208020 16 0x78c4d984c58e4d864580458c48c048c0c5c0e58245c2658274c878c068c874c0c58a5582458a54c448c)⟩

def n104 : Node := ⟨0, 6, [0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000], (indexedHints 7 0x9258d969118f1e8f18dc58858f168628f0a848cdc1808cf3f7c28d8a7a29c8a78e8b1676e9cb86e28b0a6c00d806accf1e68ccdb26200f0060016005eb4b165cb562b5400b00529052750011a74c0050a4a911a34404f01424cda03e4cf1d3804d81344cb183204a182e04b162a4ca132404691203850a1e3868c160450a12042080e140000c142030404000 16 0x19d01990195878c868c0189017d0179074c01758c580169015d015901554cd826cc4c580139012d01290125a558a4580119010d00f900e564d80e9c645800e100dd00d9045800d500c9c598874c00ad00a9254c00a5274cc48c00994d98008d0089048c0085068c00798d98a54c005d0c5c0049003564cc0e5c0e5800310c58002d245c002900254c9c265c26580009448c2458)⟩

def fastViews : QFast.Table View := ⟨3, fun i => (if i < 1 then some v0 else (if i < 2 then some v1 else some v2))⟩

def fastNodes : QFast.Table Node := ⟨105, fun i => (if i < 52 then (if i < 26 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then some n0 else (if i < 2 then some n1 else some n2)) else (if i < 4 then some n3 else (if i < 5 then some n4 else some n5))) else (if i < 9 then (if i < 7 then some n6 else (if i < 8 then some n7 else some n8)) else (if i < 11 then (if i < 10 then some n9 else some n10) else (if i < 12 then some n11 else some n12)))) else (if i < 19 then (if i < 16 then (if i < 14 then some n13 else (if i < 15 then some n14 else some n15)) else (if i < 17 then some n16 else (if i < 18 then some n17 else some n18))) else (if i < 22 then (if i < 20 then some n19 else (if i < 21 then some n20 else some n21)) else (if i < 24 then (if i < 23 then some n22 else some n23) else (if i < 25 then some n24 else some n25))))) else (if i < 39 then (if i < 32 then (if i < 29 then (if i < 27 then some n26 else (if i < 28 then some n27 else some n28)) else (if i < 30 then some n29 else (if i < 31 then some n30 else some n31))) else (if i < 35 then (if i < 33 then some n32 else (if i < 34 then some n33 else some n34)) else (if i < 37 then (if i < 36 then some n35 else some n36) else (if i < 38 then some n37 else some n38)))) else (if i < 45 then (if i < 42 then (if i < 40 then some n39 else (if i < 41 then some n40 else some n41)) else (if i < 43 then some n42 else (if i < 44 then some n43 else some n44))) else (if i < 48 then (if i < 46 then some n45 else (if i < 47 then some n46 else some n47)) else (if i < 50 then (if i < 49 then some n48 else some n49) else (if i < 51 then some n50 else some n51)))))) else (if i < 78 then (if i < 65 then (if i < 58 then (if i < 55 then (if i < 53 then some n52 else (if i < 54 then some n53 else some n54)) else (if i < 56 then some n55 else (if i < 57 then some n56 else some n57))) else (if i < 61 then (if i < 59 then some n58 else (if i < 60 then some n59 else some n60)) else (if i < 63 then (if i < 62 then some n61 else some n62) else (if i < 64 then some n63 else some n64)))) else (if i < 71 then (if i < 68 then (if i < 66 then some n65 else (if i < 67 then some n66 else some n67)) else (if i < 69 then some n68 else (if i < 70 then some n69 else some n70))) else (if i < 74 then (if i < 72 then some n71 else (if i < 73 then some n72 else some n73)) else (if i < 76 then (if i < 75 then some n74 else some n75) else (if i < 77 then some n76 else some n77))))) else (if i < 91 then (if i < 84 then (if i < 81 then (if i < 79 then some n78 else (if i < 80 then some n79 else some n80)) else (if i < 82 then some n81 else (if i < 83 then some n82 else some n83))) else (if i < 87 then (if i < 85 then some n84 else (if i < 86 then some n85 else some n86)) else (if i < 89 then (if i < 88 then some n87 else some n88) else (if i < 90 then some n89 else some n90)))) else (if i < 98 then (if i < 94 then (if i < 92 then some n91 else (if i < 93 then some n92 else some n93)) else (if i < 96 then (if i < 95 then some n94 else some n95) else (if i < 97 then some n96 else some n97))) else (if i < 101 then (if i < 99 then some n98 else (if i < 100 then some n99 else some n100)) else (if i < 103 then (if i < 102 then some n101 else some n102) else (if i < 104 then some n103 else some n104)))))))⟩

set_option maxRecDepth 100000 in
theorem viewsOK_0_3 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 0 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_0_3 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_3_6 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 3 3 = true := by decide +kernel

theorem nodesOK_0_6 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 3 3 nodesOK_0_3 nodesOK_3_6

set_option maxRecDepth 100000 in
theorem nodesOK_6_9 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 6 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_9_13 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 9 4 = true := by decide +kernel

theorem nodesOK_6_13 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 6 7 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 6 3 4 nodesOK_6_9 nodesOK_9_13

theorem nodesOK_0_13 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 13 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 6 7 nodesOK_0_6 nodesOK_6_13

set_option maxRecDepth 100000 in
theorem nodesOK_13_16 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 13 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_16_19 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 16 3 = true := by decide +kernel

theorem nodesOK_13_19 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 13 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 13 3 3 nodesOK_13_16 nodesOK_16_19

set_option maxRecDepth 100000 in
theorem nodesOK_19_22 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 19 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_22_26 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 22 4 = true := by decide +kernel

theorem nodesOK_19_26 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 19 7 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 19 3 4 nodesOK_19_22 nodesOK_22_26

theorem nodesOK_13_26 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 13 13 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 13 6 7 nodesOK_13_19 nodesOK_19_26

theorem nodesOK_0_26 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 26 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 13 13 nodesOK_0_13 nodesOK_13_26

set_option maxRecDepth 100000 in
theorem nodesOK_26_29 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 26 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_29_32 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 29 3 = true := by decide +kernel

theorem nodesOK_26_32 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 26 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 26 3 3 nodesOK_26_29 nodesOK_29_32

set_option maxRecDepth 100000 in
theorem nodesOK_32_35 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 32 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_35_39 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 35 4 = true := by decide +kernel

theorem nodesOK_32_39 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 32 7 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 32 3 4 nodesOK_32_35 nodesOK_35_39

theorem nodesOK_26_39 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 26 13 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 26 6 7 nodesOK_26_32 nodesOK_32_39

set_option maxRecDepth 100000 in
theorem nodesOK_39_42 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 39 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_42_45 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 42 3 = true := by decide +kernel

theorem nodesOK_39_45 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 39 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 39 3 3 nodesOK_39_42 nodesOK_42_45

set_option maxRecDepth 100000 in
theorem nodesOK_45_48 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 45 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_48_52 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 48 4 = true := by decide +kernel

theorem nodesOK_45_52 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 45 7 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 45 3 4 nodesOK_45_48 nodesOK_48_52

theorem nodesOK_39_52 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 39 13 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 39 6 7 nodesOK_39_45 nodesOK_45_52

theorem nodesOK_26_52 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 26 26 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 26 13 13 nodesOK_26_39 nodesOK_39_52

theorem nodesOK_0_52 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 52 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 26 26 nodesOK_0_26 nodesOK_26_52

set_option maxRecDepth 100000 in
theorem nodesOK_52_55 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 52 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_55_58 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 55 3 = true := by decide +kernel

theorem nodesOK_52_58 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 52 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 52 3 3 nodesOK_52_55 nodesOK_55_58

set_option maxRecDepth 100000 in
theorem nodesOK_58_61 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 58 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_61_65 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 61 4 = true := by decide +kernel

theorem nodesOK_58_65 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 58 7 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 58 3 4 nodesOK_58_61 nodesOK_61_65

theorem nodesOK_52_65 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 52 13 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 52 6 7 nodesOK_52_58 nodesOK_58_65

set_option maxRecDepth 100000 in
theorem nodesOK_65_68 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 65 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_68_71 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 68 3 = true := by decide +kernel

theorem nodesOK_65_71 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 65 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 65 3 3 nodesOK_65_68 nodesOK_68_71

set_option maxRecDepth 100000 in
theorem nodesOK_71_74 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 71 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_74_78 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 74 4 = true := by decide +kernel

theorem nodesOK_71_78 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 71 7 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 71 3 4 nodesOK_71_74 nodesOK_74_78

theorem nodesOK_65_78 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 65 13 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 65 6 7 nodesOK_65_71 nodesOK_71_78

theorem nodesOK_52_78 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 52 26 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 52 13 13 nodesOK_52_65 nodesOK_65_78

set_option maxRecDepth 100000 in
theorem nodesOK_78_81 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 78 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_81_84 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 81 3 = true := by decide +kernel

theorem nodesOK_78_84 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 78 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 78 3 3 nodesOK_78_81 nodesOK_81_84

set_option maxRecDepth 100000 in
theorem nodesOK_84_87 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 84 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_87_91 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 87 4 = true := by decide +kernel

theorem nodesOK_84_91 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 84 7 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 84 3 4 nodesOK_84_87 nodesOK_87_91

theorem nodesOK_78_91 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 78 13 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 78 6 7 nodesOK_78_84 nodesOK_84_91

set_option maxRecDepth 100000 in
theorem nodesOK_91_94 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 91 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_94_98 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 94 4 = true := by decide +kernel

theorem nodesOK_91_98 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 91 7 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 91 3 4 nodesOK_91_94 nodesOK_94_98

set_option maxRecDepth 100000 in
theorem nodesOK_98_101 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 98 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_101_105 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 101 4 = true := by decide +kernel

theorem nodesOK_98_105 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 98 7 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 98 3 4 nodesOK_98_101 nodesOK_101_105

theorem nodesOK_91_105 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 91 14 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 91 7 7 nodesOK_91_98 nodesOK_98_105

theorem nodesOK_78_105 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 78 27 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 78 13 14 nodesOK_78_91 nodesOK_91_105

theorem nodesOK_52_105 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 52 53 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 52 26 27 nodesOK_52_78 nodesOK_78_105

theorem nodesOK_0_105 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 105 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 52 53 nodesOK_0_52 nodesOK_52_105

theorem rootNegative : ¬ CoreSigned.build signedOps (0xeac8eac8eac8aa00eac8aa88eac0aa00 : Word) 8 Direct64.cols.toFinset := by
  exact QFast.certified_view fastViews fastNodes viewsOK_0_3 nodesOK_0_105 (i := 2) (v := v2) rfl
end SignedProjection
end PEqualNP.Outside.L_meta_114377_aux

theorem PEqualNP.Outside.L_meta_114377 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit (312082572387519117410281392998510012928) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit (312082572387519117410281392998510012928) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_114377_aux.LowerSymSix.finish PEqualNP.Outside.L_meta_114377_aux.SignedProjection.rootNegative
