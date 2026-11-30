import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83609.From_L_meta_16897_aux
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

def F (x : Fin 6 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 3) || (x 1 && x 5) || (x 2 && x 3) || (x 2 && x 4)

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
    polarity ((c)[i.val]) c ∈ signedOps (polarity (a[i.val]) a) (polarity (b[i.val]) b) := by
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

abbrev Word := BitVec 64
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
        if kept.length ≤ k then some (ordered (z :: kept)) else none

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
    have hp' := ordered_perm (z :: kept)
    have mem : ordered (z :: kept) ∈ children n ws := by
      apply List.mem_flatMap.mpr
      refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
      simpa only [hzws,ite_false] using
        (List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ n by omega]⟩ :
          ordered (z::kept) ∈ ((keepChoices a b r).filterMap fun kept =>
            if kept.length ≤ n then some (ordered (z :: kept)) else none))
    exact children_ _ mem ((perm_set hp').symm ▸ hraw)
  rcases hm with direct|swap
  · exact go hp direct hs hz
  · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)
end SignedProjection

namespace SignedProjection
abbrev V64 := BitVec 64

def bitAt (w : V64) (n : Nat) := w.getLsbD n
def mismatch (g : V64) (ws : List V64) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V64} {ws : List V64} {p q : Nat} (pp : p < 64) (qq : q < 64)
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
abbrev View := Word × Fin 64 × Word × List Word × Nat × (Nat → Nat)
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
  | 0 => mismatch g ws (val % 64) ((val/64)%64)
  | 1 => match (get nodes val) with
    | some a => (nv a == vID) && (nk a == k) && (ns a == ws)
    | none => false
  | 2 =>
    let j := val % 1024
    if j < vID then
      match (get views j) with
      | some v => quickCut v g k ws (val/1024)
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
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.2 ▸ closed _ a ha ok.1.1 ok.1.2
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
  ⟨[⟨.or,[0,1]⟩, ⟨.or,[4,5]⟩, ⟨.and,[2,7]⟩, ⟨.and,[6,4]⟩, ⟨.or,[0,8]⟩, ⟨.and,[1,7]⟩, ⟨.or,[3,11]⟩, ⟨.and,[10,12]⟩, ⟨.or,[9,13]⟩],14⟩

theorem size : witness.size = 9 := rfl

theorem monotone : Monotone2 witness := by
  simp [Monotone2,witness]

set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    Nat.testBit (4277074632 * 2 ^ 32 + 4277053952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end LowerSymSix

namespace Direct64
open PEqualNP.CircuitLowerBounds SignedProjection
abbrev W := BitVec 64
abbrev basicOps (a b : W) := signedOps a b
abbrev goal : W := ~~~0xfeeefac8feeeaa00
open CoreSigned (build)
def tableB (x : Fin 6 → Bool) :=
  Nat.testBit (4277074632 * 2 ^ 32 + 4277053952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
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
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 64)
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

private def bit (k : Fin 64) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 64) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 64) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#64)[k.val] = false; simp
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

def cols : List W := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

theorem sample64 : ∀ k : Fin 64, tableB (fun i => (cols.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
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

theorem low (reject : ¬ build basicOps (0xfeeefac8feeeaa00 : W) 7 cols.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = tableB x) : 7 < binaryCost gs := by
  by_contra! low
  have width : cols.length = 6 := rfl
  have init : ∀ u ∈ cols, holds cols.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 64) :
      (gs.foldl step (cols.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (cols.getD i.val 0)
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
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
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
    (reject : ¬ CoreSigned.build SignedProjection.signedOps (0xfeeefac8feeeaa00 : BitVec 64) 7 Direct64.cols.toFinset) :
∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4277074632 * 2 ^ 32 + 4277053952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4277074632 * 2 ^ 32 + 4277053952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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

def ew0 : Word := 0x10101010

def ew1 : Word := 0x12001200

def ew2 : Word := 0x12120000

def ew3 : Word := 0x20202020

def ew4 : Word := 0x22222222

def ew5 : Word := 0x30003000

def ew6 : Word := 0x30300000

def ew7 : Word := 0x30303030

def ew8 : Word := 0x33003300

def ew9 : Word := 0x33330000

def ew10 : Word := 0x48484848

def ew11 : Word := 0x50505050

def ew12 : Word := 0x5a005a00

def ew13 : Word := 0x5a5a0000

def ew14 : Word := 0xaaaaaaaa

def ew15 : Word := 0xcccccccc

def ew16 : Word := 0xf0f0f0f0

def ew17 : Word := 0xff00ff00

def ew18 : Word := 0xffff0000

def ew19 : Word := 0xa000a0000

def ew20 : Word := 0xc000c0000

def ew21 : Word := 0xf00000000

def ew22 : Word := 0xaa00aa0000

def ew23 : Word := 0xcc00cc0000

def ew24 : Word := 0xf000f00000

def ew25 : Word := 0xff00000000

def ew26 : Word := 0x102000000000

def ew27 : Word := 0x140000000000

def ew28 : Word := 0x282800000000

def ew29 : Word := 0x282800002828

def ew30 : Word := 0x303000000000

def ew31 : Word := 0x303000003030

def ew32 : Word := 0x3c0000000000

def ew33 : Word := 0x3c0000003c00

def ew34 : Word := 0x3c3c00000000

def ew35 : Word := 0xaaaaaaaa0000

def ew36 : Word := 0xcccccccc0000

def ew37 : Word := 0xf0f0f0f00000

def ew38 : Word := 0xff00ff000000

def ew39 : Word := 0xffff00000000

def ew40 : Word := 0xa000a00000000

def ew41 : Word := 0xa000a000a000a

def ew42 : Word := 0xc000c00000000

def ew43 : Word := 0xc000c000c000c

def ew44 : Word := 0xf000000000000

def ew45 : Word := 0xf0000000f0000

def ew46 : Word := 0xf000f00000000

def ew47 : Word := 0x10000010000000

def ew48 : Word := 0x10004000000000

def ew49 : Word := 0x40004040004000

def ew50 : Word := 0x44004444004400

def ew51 : Word := 0x50000050000000

def ew52 : Word := 0x50005000000000

def ew53 : Word := 0x50005050005000

def ew54 : Word := 0x55000055000000

def ew55 : Word := 0x55005500000000

def ew56 : Word := 0xaa00aa00aa00aa

def ew57 : Word := 0xcc00cc00cc00cc

def ew58 : Word := 0xf000f000f000f0

def ew59 : Word := 0xff000000ff0000

def ew60 : Word := 0xff00ff00000000

def ew61 : Word := 0xa0a0a0a0a0a0a0a

def ew62 : Word := 0xc0c0c0c0c0c0c0c

def ew63 : Word := 0xf000f000f000f00

def ew64 : Word := 0xf0f00000f0f0000

def ew65 : Word := 0xf0f0f0f00000000

def ew66 : Word := 0x2222222222222222

def ew67 : Word := 0x3030303030303030

def ew68 : Word := 0x3300330033003300

def ew69 : Word := 0x3333000033330000

def ew70 : Word := 0x3333333300000000

def ew71 : Word := 0x4848484848484848

def ew72 : Word := 0x5050505050505050

def ew73 : Word := 0x5a005a005a005a00

def ew74 : Word := 0x5a5a00005a5a0000

def ew75 : Word := 0x5a5a5a5a00000000

def ew76 : Word := 0xaaaaaaaaaaaaaaaa

def ew77 : Word := 0xcccccccccccccccc

def ew78 : Word := 0xf0f0f0f0f0f0f0f0

def ew79 : Word := 0xff00ff00ff00ff00

def ew80 : Word := 0xffff0000ffff0000

def ew81 : Word := 0xffffaaaaffffaaaa

def ew82 : Word := 0xffffffff00000000

def labelsBlock0 : Array Nat := #[
  0x904,
  0x1104,
  0x1140,
  0x1240,
  0x900,
  0x230c,
  0x1100,
  0x920,
  0x1c60,
  0x1200,
  0x2388,
  0x103a,
  0x1c30,
  0x2384,
  0x2688,
  0xb0c
]

def labelsBlock1 : Array Nat := #[
  0x2c30,
  0x1042,
  0x1c50,
  0x2638,
  0x1a28,
  0xb28,
  0x1a60,
  0x1046,
  0x2308,
  0x930,
  0xd14,
  0x1184,
  0x2618,
  0xd30,
  0x2304,
  0x2690
]

def labelsBlock2 : Array Nat := #[
  0x1514,
  0x3184,
  0x2394,
  0x104a,
  0x1cd0,
  0x3288,
  0x2c90,
  0x1208,
  0x258c,
  0x1c38,
  0x1150,
  0xb08,
  0x1a20,
  0x2608,
  0x1c00,
  0x2300
]

def labelsBlock3 : Array Nat := #[
  0x1550,
  0x1288,
  0x31c0,
  0x2a8c,
  0xd10,
  0x32c0,
  0x2380,
  0x2ca8,
  0x2630,
  0x1c20,
  0x1650,
  0x25b0,
  0x1510,
  0x1c10,
  0x3180,
  0x3280
]

def labelsBlock4 : Array Nat := #[
  0x2628,
  0x2600,
  0x2ab0,
  0x26d0,
  0x1016,
  0x101e,
  0x1250,
  0x1640,
  0x90c,
  0xb04,
  0x914,
  0xd04,
  0x1114,
  0x1504,
  0x2904,
  0x3104
]

def labelsBlock5 : Array Nat := #[
  0x102e,
  0x2984,
  0x1022,
  0x1c40,
  0x1032,
  0x2c00,
  0x910,
  0x1110,
  0x1180,
  0x1280,
  0xb30,
  0xd28,
  0xb14,
  0xd0c,
  0x2314,
  0x2c28
]

def labelsBlock6 : Array Nat := #[
  0x1a88,
  0x3228,
  0x1540,
  0x1940,
  0x120c,
  0x110c,
  0x1304,
  0x928,
  0xb20,
  0x104e,
  0xd20,
  0x21,
  0x1036,
  0x1228,
  0x103e,
  0x1
]

def labelsBlock7 : Array Nat := #[
  0x5,
  0x9,
  0xd,
  0x11,
  0x2c88,
  0x1002,
  0x15,
  0x1006,
  0x100e,
  0x100a,
  0x1012,
  0x2c08,
  0x19,
  0x101a,
  0x2620,
  0x1d
]

def labelsBlock8 : Array Nat := #[
  0x102a,
  0x2c20,
  0x1026,
  0x25
]

def labelsGet (i : Nat) : Nat :=
  if i < 64 then
    if i < 32 then
      if i < 16 then
        labelsBlock0.getD (i-0) 3
      else
        labelsBlock1.getD (i-16) 3
    else
      if i < 48 then
        labelsBlock2.getD (i-32) 3
      else
        labelsBlock3.getD (i-48) 3
  else
    if i < 96 then
      if i < 80 then
        labelsBlock4.getD (i-64) 3
      else
        labelsBlock5.getD (i-80) 3
    else
      if i < 112 then
        labelsBlock6.getD (i-96) 3
      else
        if i < 128 then
          labelsBlock7.getD (i-112) 3
        else
          labelsBlock8.getD (i-128) 3

def decodeHints (enc i : Nat) := labelsGet ((enc >>> (i * 8)) % 256)

def localHints (stride dict enc i : Nat) : Nat :=
  let q := (enc >>> (stride*i)) % (2^stride)
  labelsGet ((dict >>> (8*q)) % 256)

def viewsBlock0 : Array View := #[
  ⟨0x142800000000,⟨35,by decide⟩,0x42000000000,[ew26,ew27],2,decodeHints 0x6f283328⟩,
  ⟨0x10004010004000,⟨14,by decide⟩,0x4010000000,[ew47,ew48],2,decodeHints 0x70291329⟩,
  ⟨0x12121212,⟨1,by decide⟩,0x12020200,[ew0,ew1,ew2],3,decodeHints 0x7119000001010000⟩,
  ⟨0x30303030,⟨4,by decide⟩,0x30202000,[ew3,ew5,ew6],3,decodeHints 0x721d1a34203c3d34⟩,
  ⟨0xf000f0000,⟨16,by decide⟩,0x8000e0000,[ew19,ew20,ew21],3,decodeHints 0x730203021b020302⟩,
  ⟨0x3c3c00000000,⟨34,by decide⟩,0x380800000000,[ew28,ew30,ew32],2,decodeHints 0x750a220a260a740a⟩,
  ⟨0xf000f00000000,⟨32,by decide⟩,0xe000800000000,[ew40,ew42,ew44],3,decodeHints 0x760a0d36213e3f36⟩,
  ⟨0x50005050005000,⟨12,by decide⟩,0x40004050000000,[ew49,ew51,ew52],2,decodeHints 0x771f0c0c13380c0c⟩,
  ⟨0x33333333,⟨0,by decide⟩,0x32222200,[ew4,ew7,ew8,ew9],4,decodeHints 0x78070807000400040106010600042e04⟩,
  ⟨0x5a5a5a5a,⟨1,by decide⟩,0x5a4a0a00,[ew10,ew11,ew12,ew13],4,localHints 3 0x793a190100 0x8d2000249000⟩,
  ⟨0xff00ff0000,⟨16,by decide⟩,0xc800ee0000,[ew22,ew23,ew24,ew25],4,localHints 3 0x7a0e1b0302 0x808608408408⟩,
  ⟨0x3c3c00003c3c,⟨2,by decide⟩,0x380800002800,[ew29,ew31,ew33,ew34],4,decodeHints 0x7c1522150f2b0f2b051805180f2b7b2b⟩,
  ⟨0xf000f000f000f,⟨0,by decide⟩,0xe0008000e0000,[ew41,ew43,ew45,ew46],4,decodeHints 0x7d0203020106090605181e2f01060906⟩,
  ⟨0x55005555005500,⟨8,by decide⟩,0x44004054000000,[ew50,ew53,ew54,ew55],4,decodeHints 0x7f160816142c392c1338407e142c392c⟩,
  ⟨0xffffffff,⟨0,by decide⟩,0xfeeeaa00,[ew14,ew15,ew16,ew17,ew18],5,localHints 4 0x520803070106002e0904 0x96768676303030305414541430102010⟩,
  ⟨0xffffffff0000,⟨16,by decide⟩,0xfac8feee0000,[ew35,ew36,ew37,ew38,ew39],5,localHints 3 0x801b0812530302 0xc08808608408a08808608408⟩
]

def viewsBlock1 : Array View := #[
  ⟨0xff00ff00ff00ff,⟨0,by decide⟩,0xee00c800ee0000,[ew56,ew57,ew58,ew59,ew60],5,localHints 4 0x540e0302051e2d18412f010906 0xc9a9b9a9201020108573654320102010⟩,
  ⟨0xf0f0f0f0f0f0f0f,⟨0,by decide⟩,0xe0e0a080e0e0a00,[ew61,ew62,ew63,ew64,ew65],5,localHints 4 0x54030705181e2f0106000904 0xb9a92020431320108765202043132010⟩,
  ⟨0x3333333333333333,⟨0,by decide⟩,0x3222320032222200,[ew66,ew67,ew68,ew69,ew70],5,localHints 4 0x5208108107550106002e04 0xa6962020434320108676205043432010⟩,
  ⟨0x5a5a5a5a5a5a5a5a,⟨1,by decide⟩,0x5a4a5a485a4a0a00,[ew71,ew72,ew73,ew74,ew75],5,localHints 3 0x823a19051e0100 0xd6400024900069a000249000⟩,
  ⟨0xffffffffffffffff,⟨0,by decide⟩,0xfeeefac8feeeaa00,[ew76,ew77,ew78,ew79,ew80,ew82],7,localHints 5 0x83080307051e2d182f55410106002e0904 0x835cd7b5cd18060180602902429024180201002062568524c818060380c029024290241802010020⟩
]

def viewsGet (i : Nat) : Option View :=
  if i < 16 then
    viewsBlock0[(i-0)]?
  else
    viewsBlock1[(i-16)]?

def nodesBlock0 : Array Node := #[
  ⟨0,2,[ew26,ew27],localHints 2 0x423b3328 0x235e84⟩,
  ⟨1,2,[ew47,ew48],localHints 2 0x43241329 0x235e84⟩,
  ⟨2,3,[ew0,ew1,ew2],localHints 3 0xc57011912562a00 0x1c3b5fe289e1b4fd2d2cc023440⟩,
  ⟨3,3,[ew3,ew5,ew6],localHints 4 0x3d3c200c341d1a1230 0x258168155262367057066353024314322010⟩,
  ⟨4,3,[ew19,ew20,ew21],localHints 3 0x591b58310a0d0302 0x30ad94e7118391ea2008325a408⟩,
  ⟨6,3,[ew40,ew42,ew44],localHints 4 0x3f3e2125360a0d3532 0x258168155262367057066353024314322010⟩,
  ⟨11,4,[ew29,ew31,ew33,ew34],localHints 5 0x5f5e445d1a5c1805102b0f260a5b1d225a3715 0x429075acea5216882a435ac6a8c16b1b9e14202e68d0802d86530cb58140321203a408418e600c040948310020⟩,
  ⟨13,4,[ew50,ew53,ew54,ew55],localHints 4 0x6125604045393813242c140c1f0e0816 0x575e8fe7d58518c2bc2881b124a15a144255089379388070356046055344020311322010⟩,
  ⟨20,6,[ew76,ew77,ew78,ew79,ew80,ew81,ew82],decodeHints 0x51c051c014f1b012701004e100026000026000112002d2d1c050e08080e4d014c014b004a001e1e05101f03031f660165014900480003474603051c051c07070102640063000202622a0202030d02⟩,
  ⟨20,7,[ew76,ew77,ew78,ew79,ew80,ew82],localHints 6 0x4f216e1b4e51146d2d4d204c4b1a4a1e100949160f48473a0e46180a050b1c6c066b01502704001112026a1d6919170868150d67230307 0x6546546756b6675d336546946509906716b26719a66506903d0c103ce5143cec2f3d051064762e65e6ae65e61864769a21eb2d207514207b2b21e5143dea6a3c74103c7a683de4106416a76449a764469a6419a60844a50815250814920845143c18a43e34103e38a13c141020178121f1e021f79d2011c164069c65b61c65b69a6406184c05165cd49654d5144c04923cd4113c03913c04103cd38d20020020b1cc20b2892001c0080100085046085103080040⟩
]

def nodesGet (i : Nat) : Option Node :=
  nodesBlock0[(i-0)]?

def fastViews : QFast.Table View := ⟨21,viewsGet⟩

def fastNodes : QFast.Table Node := ⟨10,nodesGet⟩

end SignedProjection

namespace SignedProjection

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_0 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 0 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_16 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 16 5 = true := by decide +kernel

theorem joinRoots_0_0 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 0 21 = true :=
  @QFast.merge_blocks (QFast.checkRootAt fastViews fastNodes) 0 16 5 blockRoots_0 blockRoots_16

theorem certifiedRoots : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 0 21 = true := joinRoots_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 10 = true := by decide +kernel

theorem certifiedNodes : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 10 = true := blockNodes_0

end SignedProjection

namespace SignedProjection
def bMatches (z : Option View) : Bool :=
  match z with
  | none => false
  | some v => vg v == (0xfeeefac8feeeaa00 : Word) && vk v == 7 && (vs v).toFinset == Direct64.cols.toFinset

theorem rootNegative : ¬ CoreSigned.build signedOps (0xfeeefac8feeeaa00 : BitVec 64) 7 Direct64.cols.toFinset := by
  have shape : bMatches (QFast.get fastViews 20) = true := by decide +kernel
  cases ev : QFast.get fastViews 20 with
  | none => simp [ev, bMatches] at shape
  | some v =>
    have valid := QFast.certified_view fastViews fastNodes certifiedRoots certifiedNodes ev
    simp only [ev,bMatches,Bool.and_eq_true,beq_iff_eq] at shape
    change ¬ CoreSigned.build signedOps (vg v) (vk v) (vs v).toFinset at valid
    rwa [shape.1.1,shape.1.2,shape.2] at valid
end SignedProjection
end PEqualNP.Outside.L_meta_83609.From_L_meta_16897_aux

namespace PEqualNP.Outside.L_meta_83609.From_L_meta_16897

open PEqualNP.Outside.L_meta_83609.From_L_meta_16897_aux in
theorem sourceResult : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4277074632 * 2 ^ 32 + 4277053952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4277074632 * 2 ^ 32 + 4277053952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  LowerSymSix.finish SignedProjection.rootNegative

end PEqualNP.Outside.L_meta_83609.From_L_meta_16897

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_83609.Transport

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem len_wires (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    change (wiresFrom gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

theorem read_snoc_ne {α : Type} (L : List α) (a d : α) (j : Nat) (h : j ≠ L.length) :
    (L ++ [a]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem read_snoc_eq {α : Type} (L : List α) (a d : α) :
    (L ++ [a]).getD L.length d = a := by simp

theorem read_input {n j : Nat} (values : Fin n → Bool) (h : j < n) :
    (List.ofFn values).getD j false = values ⟨j,h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

def ld_dualGate (W : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      if g.inputs.all (fun i => decide (i < W)) then ⟨GateOp.or, g.inputs⟩
      else ⟨GateOp.and, []⟩
  | GateOp.or => ⟨GateOp.and, g.inputs.filter (fun i => decide (i < W))⟩
  | GateOp.not =>
      match g.inputs with
      | [] => ⟨GateOp.or, []⟩
      | i :: _ => if i < W then ⟨GateOp.not, [i]⟩ else ⟨GateOp.or, []⟩
  | _ => g

def ld_dualFrom : ℕ → List Gate → List Gate
  | _, [] => []
  | W, g :: gs => ld_dualGate W g :: ld_dualFrom (W + 1) gs

def ld_dual (n : ℕ) (gs : List Gate) : List Gate := ld_dualFrom n gs

theorem ld_length_dualFrom : ∀ (gs : List Gate) (W : ℕ), (ld_dualFrom W gs).length = gs.length
  | [], _ => rfl
  | _ :: gs, W => by simp [ld_dualFrom, ld_length_dualFrom gs (W + 1)]

theorem ld_dualGate_ok (W : ℕ) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ((ld_dualGate W g).op = GateOp.and ∨ (ld_dualGate W g).op = GateOp.or) ∧
      (ld_dualGate W g).inputs.length ≤ 2 := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hl⟩ := hg
  simp only at hop hl
  rcases hop with rfl | rfl
  · simp only [ld_dualGate]
    split_ifs <;> simp [hl]
  · simp only [ld_dualGate]
    exact ⟨by simp, le_trans (List.length_filter_le _ _) hl⟩

theorem ld_dualFrom_ok : ∀ (gs : List Gate) (W : ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    ∀ g ∈ ld_dualFrom W gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
  | [], _, _ => by simp [ld_dualFrom]
  | g :: gs, W, h => by
    intro g' hg'
    simp only [ld_dualFrom, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact ld_dualGate_ok W g (h g (by simp))
    · exact ld_dualFrom_ok gs (W + 1) (fun g'' hg'' => h g'' (by simp [hg''])) g' hg'

theorem ld_and_present (W : ℕ) (w v : List Bool)
    (hv : ∀ i < W, v.getD i false = !w.getD i false) :
    ∀ ins : List ℕ, ins.all (fun i => decide (i < W)) = true →
      (ins.map fun i => v.getD i false).any id = !(ins.map fun i => w.getD i false).all id
  | [], _ => rfl
  | i :: ins, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ld_and_present W w v hv ins h.2
    simp only [List.map_cons, List.any_cons, List.all_cons, id] at ih ⊢
    rw [hv i h.1, ih]
    cases w.getD i false <;> simp

theorem ld_and_missing (W : ℕ) (w : List Bool) (hw : w.length = W) :
    ∀ ins : List ℕ, ins.all (fun i => decide (i < W)) = false →
      (ins.map fun i => w.getD i false).all id = false
  | [], h => by simp at h
  | i :: ins, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
    simp only [List.map_cons, List.all_cons, id, Bool.and_eq_false_iff]
    rcases h with h | h
    · left; rw [List.getD_eq_default _ _ (by omega)]
    · right; exact ld_and_missing W w hw ins h

theorem ld_or_dual (W : ℕ) (w v : List Bool) (hw : w.length = W)
    (hv : ∀ i < W, v.getD i false = !w.getD i false) :
    ∀ ins : List ℕ,
      ((ins.filter fun i => decide (i < W)).map fun i => v.getD i false).all id
        = !(ins.map fun i => w.getD i false).any id
  | [] => rfl
  | i :: ins => by
    have ih := ld_or_dual W w v hw hv ins
    by_cases hi : i < W
    · simp only [List.filter_cons, hi, decide_true, if_true, List.map_cons, List.all_cons,
        List.any_cons, id] at ih ⊢
      rw [hv i hi, ih]
      cases w.getD i false <;> simp
    · simp only [List.filter_cons, hi, decide_false, Bool.false_eq_true, if_false,
        List.map_cons, List.any_cons, id] at ih ⊢
      rw [ih, List.getD_eq_default _ _ (by omega)]
      simp

theorem ld_dualGate_eval (W : ℕ) (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (w v : List Bool) (hw : w.length = W)
    (hv : ∀ i < W, v.getD i false = !w.getD i false) :
    (ld_dualGate W g).op.eval ((ld_dualGate W g).inputs.map fun i => v.getD i false)
      = !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  obtain ⟨op, ins⟩ := g
  simp only at hop
  rcases hop with rfl | rfl | rfl
  · simp only [ld_dualGate]
    by_cases ha : ins.all (fun i => decide (i < W)) = true
    · rw [if_pos ha]
      exact ld_and_present W w v hv ins ha
    · rw [if_neg ha]
      have ha' : ins.all (fun i => decide (i < W)) = false := by simpa using ha
      simp only [GateOp.eval]
      rw [ld_and_missing W w hw ins ha']
      rfl
  · simp only [ld_dualGate, GateOp.eval]
    exact ld_or_dual W w v hw hv ins

  · cases ins with
    | nil => rfl
    | cons i rest =>
      by_cases hi : i < W
      · simpa [ld_dualGate, hi, GateOp.eval] using hv i hi
      · have miss : w.getD i false = false := List.getD_eq_default _ _ (by omega)
        simpa [ld_dualGate, hi, GateOp.eval] using miss

theorem ld_wires_dual : ∀ (gs : List Gate) (W : ℕ) (w v : List Bool),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    w.length = W → v.length = W → (∀ i < W, v.getD i false = !w.getD i false) →
    ∀ i < W + gs.length,
      (wiresFrom (ld_dualFrom W gs) v).getD i false = !(wiresFrom gs w).getD i false
  | [], W, w, v, _, _, _, hv => by
    intro i hi
    simpa [ld_dualFrom, wiresFrom] using hv i (by simpa using hi)
  | g :: gs, W, w, v, hop, hw, hvl, hv => by
    intro i hi
    have e1 : wiresFrom (ld_dualFrom W (g :: gs)) v
        = wiresFrom (ld_dualFrom (W + 1) gs)
            (v ++ [(ld_dualGate W g).op.eval
              ((ld_dualGate W g).inputs.map fun i => v.getD i false)]) := rfl
    have e2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [e1, e2]
    refine ld_wires_dual gs (W + 1) _ _ (fun g' hg' => hop g' (by simp [hg']))
      (by simp [hw]) (by simp [hvl]) ?_ i (by simp at hi; omega)
    intro j hj
    rw [ld_dualGate_eval W g (hop g (by simp)) w v hw hv]
    by_cases hjW : j < W
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact hv j hjW
    · have hj' : j = W := by omega
      subst hj'
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      simp [hw, hvl]

def legal (negations : Bool) (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ (negations = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2

theorem fan_legal (C : Circuit) : FanInTwo C ↔ ∀ g ∈ C.gates, legal true g := by
  simp [FanInTwo, legal]

theorem mono_legal (C : Circuit) : Monotone2 C ↔ ∀ g ∈ C.gates, legal false g := by
  simp [Monotone2, legal]

theorem dualGate_legal (allow : Bool) (W : Nat) (g : Gate) (h : legal allow g) :
    legal allow (ld_dualGate W g) := by
  rcases g with ⟨op, ins⟩
  obtain ⟨hop, hlen⟩ := h
  change op = .and ∨ op = .or ∨ (allow = true ∧ op = .not) at hop
  rcases hop with rfl | rfl | ⟨ha,rfl⟩
  · simp only [ld_dualGate]; split_ifs <;> simp [legal, hlen]
  · exact ⟨Or.inl rfl, (List.length_filter_le _ _).trans hlen⟩
  · cases ins with
    | nil => simp [legal, ld_dualGate]
    | cons i is =>
      by_cases hi : i < W <;> simp [legal, ld_dualGate, ha, hi]

theorem dualFrom_legal (allow : Bool) (gs : List Gate) (W : Nat)
    (h : ∀ g ∈ gs, legal allow g) : ∀ g ∈ ld_dualFrom W gs, legal allow g := by
  induction gs generalizing W with
  | nil => simp [ld_dualFrom]
  | cons g rest ih =>
    intro h' hg'
    simp only [ld_dualFrom, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact dualGate_legal allow W g (h g List.mem_cons_self)
    · exact ih (W+1) (fun u hu => h u (List.mem_cons_of_mem _ hu)) h' hg'

def flip (n : Nat) (C : Circuit) : Circuit := ⟨ld_dualFrom n C.gates, C.output⟩

theorem flip_size (n : Nat) (C : Circuit) : (flip n C).size = C.size := by
  exact ld_length_dualFrom C.gates n

theorem flip_eval {n : Nat} {C : Circuit} {allow : Bool} (h : ∀ g ∈ C.gates, legal allow g)
    (output : C.output < n + C.size) (x : Fin n → Bool) :
    (flip n C).eval (List.ofFn x) = !(C.eval (List.ofFn fun i => !x i)) := by
  apply ld_wires_dual C.gates n _ _ (fun g hg =>
    (h g hg).1.imp_right (fun k => k.imp_right And.right)) (by simp) (by simp) ?_ C.output output
  intro j hj
  rw [read_input _ hj, read_input _ hj, Bool.not_not]

def newIndex {n : Nat} (p : Fin n ≃ Fin n) (w : Nat) : Nat :=
  if h : w < n then (p ⟨w,h⟩).val else w

theorem newIndex_below {n W w : Nat} (p : Fin n ≃ Fin n) (hn : n ≤ W) (hw : w < W) :
    newIndex p w < W := by
  unfold newIndex
  split
  · exact lt_of_lt_of_le (Fin.isLt _) hn
  · exact hw

def renameGate {n : Nat} (p : Fin n ≃ Fin n) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (newIndex p)⟩

def rename {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) : Circuit :=
  ⟨C.gates.map (renameGate p), newIndex p C.output⟩

theorem rename_size {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) :
    (rename p C).size = C.size := by simp [rename, Circuit.size]

theorem rename_legal {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (b : Bool)
    (h : ∀ g ∈ C.gates, legal b g) : ∀ g ∈ (rename p C).gates, legal b g := by
  intro u hu
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  simpa [legal, renameGate] using h g hg

theorem rename_wires {n : Nat} (p : Fin n ≃ Fin n) (gs : List Gate)
    (u v : List Bool) (hlen : u.length = v.length) (hmin : n ≤ u.length)
    (hread : ∀ w, v.getD (newIndex p w) false = u.getD w false) :
    ∀ w, (wiresFrom (gs.map (renameGate p)) v).getD (newIndex p w) false =
      (wiresFrom gs u).getD w false := by
  induction gs generalizing u v with
  | nil => exact hread
  | cons g gs ih =>
    let e := g.op.eval (g.inputs.map fun w => u.getD w false)
    let e' := (renameGate p g).op.eval ((renameGate p g).inputs.map fun w => v.getD w false)
    have same : e' = e := by
      simp only [e, e', renameGate, List.map_map, Function.comp_def, hread]
    change ∀ w, (wiresFrom (gs.map (renameGate p)) (v ++ [e'])).getD (newIndex p w) false =
      (wiresFrom gs (u ++ [e])).getD w false
    rw [same]
    apply ih (u ++ [e]) (v ++ [e]) (by simp [hlen]) (by simp; omega)
    intro w
    by_cases on : w = u.length
    · subst w
      have fix : newIndex p u.length = v.length := by
        rw [newIndex, dif_neg (by omega), hlen]
      rw [fix, read_snoc_eq, read_snoc_eq]
    · have off : newIndex p w ≠ v.length := by
        by_cases hr : w < u.length
        · have := newIndex_below p hmin hr
          omega
        · have high : n ≤ w := by omega
          simp only [newIndex, show ¬w < n by omega, dite_false, ← hlen]
          exact on
      rw [read_snoc_ne _ _ _ _ off, read_snoc_ne _ _ _ _ on, hread]

theorem rename_eval {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (x : Fin n → Bool) :
    (rename p C).eval (List.ofFn x) = C.eval (List.ofFn fun i => x (p i)) := by
  apply rename_wires p C.gates _ _ (by simp) (by simp) ?_ C.output
  intro w
  by_cases good : w < n
  · have hh : newIndex p w = (p ⟨w,good⟩).val := by simp [newIndex, good]
    rw [hh, read_input _ (Fin.isLt (p ⟨w,good⟩)), read_input _ good]
  · have hh : newIndex p w = w := by simp [newIndex, good]
    rw [hh, List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem transferRename {n : Nat} (p : Fin n ≃ Fin n) (f g : (Fin n → Bool) → Bool)
    (rule : ∀ x, f x = g (fun i => x (p i)))
    (base : ∀ s : Nat, HasCircuitSize n g s → ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = g x)
    (s : Nat) (h : HasCircuitSize n f s) : ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, fan, small, value⟩ := h
  have translated : HasCircuitSize n g s := by
    refine ⟨rename p.symm C, (fan_legal _).mpr (rename_legal p.symm C true ((fan_legal C).mp fan)), ?_, ?_⟩
    · simpa only [rename_size] using small
    · intro x
      rw [rename_eval, value, rule]
      simp
  obtain ⟨D, mono, smallD, valueD⟩ := base s translated
  refine ⟨rename p D, (mono_legal _).mpr (rename_legal p D false ((mono_legal D).mp mono)), ?_, ?_⟩
  · simpa only [rename_size] using smallD
  · intro x
    rw [rename_eval, valueD, rule]

theorem valid_output {n : Nat} {C : Circuit} (x : Fin n → Bool)
    (yes : C.eval (List.ofFn x) = true) : C.output < n + C.size := by
  by_contra! h
  change (wiresFrom C.gates (List.ofFn x)).getD C.output false = true at yes
  have hlength : (wiresFrom C.gates (List.ofFn x)).length ≤ C.output := by
    rw [len_wires]
    simpa [Circuit.size] using h
  rw [List.getD_eq_default _ _ hlength] at yes
  contradiction

def moveDual {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) : Circuit := rename p (flip n C)

theorem move_size {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) :
    (moveDual p C).size = C.size := by rw [moveDual, rename_size, flip_size]

theorem move_legal {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (allow : Bool)
    (h : ∀ g ∈ C.gates, legal allow g) : ∀ g ∈ (moveDual p C).gates, legal allow g :=
  rename_legal p _ allow (dualFrom_legal allow C.gates n h)

theorem move_eval {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (allow : Bool)
    (h : ∀ g ∈ C.gates, legal allow g) (bound : C.output < n + C.size) (x : Fin n → Bool) :
    (moveDual p C).eval (List.ofFn x) = !C.eval (List.ofFn fun i => !x (p i)) := by
  rw [moveDual, rename_eval, flip_eval h bound]

theorem transfer {n : Nat} (p : Fin n ≃ Fin n) (f g : (Fin n → Bool) → Bool)
    (rule : ∀ x, f x = !(g fun i => !x (p i)))
    (hasF : f (fun _ => true) = true) (hasG : g (fun _ => true) = true)
    (base : ∀ (s : Nat), HasCircuitSize n g s → ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = g x)
    (s : Nat) (h : HasCircuitSize n f s) : ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, fan, small, value⟩ := h
  have original := valid_output (fun _ => true) ((value _).trans hasF)
  have translated : HasCircuitSize n g s := by
    refine ⟨moveDual p.symm C, (fan_legal _).mpr (move_legal p.symm C true ((fan_legal C).mp fan)), ?_, ?_⟩
    · simpa only [move_size] using small
    · intro x
      rw [move_eval p.symm C true ((fan_legal C).mp fan) original]
      rw [value, rule]
      simp
  obtain ⟨D, mono, smallD, valueD⟩ := base s translated
  have output := valid_output (fun _ => true) ((valueD _).trans hasG)
  refine ⟨moveDual p D, (mono_legal _).mpr (move_legal p D false ((mono_legal D).mp mono)), ?_, ?_⟩
  · simpa only [move_size] using smallD
  · intro x
    rw [move_eval p D false ((mono_legal D).mp mono) output, valueD, rule]

end PEqualNP.Outside.L_meta_83609.Transport

namespace PEqualNP.Outside.L_meta_83609.TableRelation

def targetTable : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (3939035336 * 2 ^ 32 + 3934838784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sourceTable : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4277074632 * 2 ^ 32 + 4277053952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def inputOrder : Fin 6 → Fin 6 := ![0, 3, 4, 2, 1, 5]

theorem inputOrder_bijective : Function.Bijective inputOrder := by
  constructor
  · change ∀ a b : Fin 6, inputOrder a = inputOrder b → a = b
    decide +kernel
  · change ∀ b : Fin 6, ∃ a : Fin 6, inputOrder a = b
    decide +kernel

noncomputable def inputPerm : Fin 6 ≃ Fin 6 := Equiv.ofBijective inputOrder inputOrder_bijective

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem table_relation : ∀ x, targetTable x = !(sourceTable fun i => !x (inputPerm i)) := by
  change ∀ x, targetTable x = !(sourceTable fun i => !x (inputOrder i))
  decide +kernel

end PEqualNP.Outside.L_meta_83609.TableRelation

open PEqualNP.Outside.L_meta_83609.TableRelation in
theorem PEqualNP.Outside.L_meta_83609 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939035336 * 2 ^ 32 + 3934838784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939035336 * 2 ^ 32 + 3934838784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  exact PEqualNP.Outside.L_meta_83609.Transport.transfer inputPerm targetTable sourceTable table_relation (by decide) (by decide) PEqualNP.Outside.L_meta_83609.From_L_meta_16897.sourceResult s h
