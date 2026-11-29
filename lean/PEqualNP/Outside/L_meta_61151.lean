import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61151

namespace Meta61151FiberStates

theorem private_seen {α : Type*} [DecidableEq α] (F S : Finset α) (r : α)
    (hc : F.card≤1) (hr : r∈F) : (S∩F).Nonempty ↔ r∈S := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨hs,hf⟩ := Finset.mem_inter.mp hu
    have he : u=r := Finset.card_le_one.mp hc u hf r hr
    simpa only [he] using hs
  · intro hs
    exact ⟨r,Finset.mem_inter.mpr ⟨hs,hr⟩⟩

theorem pair_exactly_one {α : Type*} [DecidableEq α] (S : Finset α) (a b : α)
    (hab : a≠b) : (S∩{a,b}).card=1 ↔ decide (a∈S)=!(decide (b∈S)) := by
  rw [Finset.inter_comm]
  by_cases ha : a∈S <;> by_cases hb : b∈S <;>
    simp [Finset.insert_inter,Finset.singleton_inter,ha,hb,hab]

theorem singleton_exactly_one {α : Type*} [DecidableEq α] (S : Finset α) (a : α) :
    (S∩{a}).card=1 ↔ a∈S := by
  rw [Finset.inter_comm]
  by_cases ha : a∈S <;> simp [Finset.singleton_inter,ha]

theorem empty_infeasible {α : Type*} [DecidableEq α] (S : Finset α) :
    ¬(S∩∅).card=1 := by simp

end Meta61151FiberStates

namespace Meta61151Parity

def Solves {α : Type*} (R : α → α → Prop) (x : α → Bool) : Prop :=
  ∀ u v, R u v → x u = !(x v)

def delta (a b : Bool) : Bool := Bool.xor a b

theorem delta_edge (a b : Bool) : delta (!a) (!b)=delta a b := by
  cases a <;> cases b <;> rfl

theorem delta_eq_iff (a b c : Bool) : delta a b=c ↔ b=Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem component_delta {α : Type*} (R : α → α → Prop) (x y : α → Bool)
    (hx : Solves R x) (hy : Solves R y) {u v : α} (h : Relation.EqvGen R u v) :
    delta (x u) (y u)=delta (x v) (y v) := by
  induction h with
  | rel a b hab => rw [hx a b hab,hy a b hab]; exact delta_edge _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem component_orientation {α : Type*} (R : α → α → Prop) (x y : α → Bool)
    (hx : Solves R x) (hy : Solves R y) (root : α) :
    ∃ e : Bool, ∀ v, Relation.EqvGen R root v → y v=Bool.xor (x v) e := by
  refine ⟨delta (x root) (y root),?_⟩
  intro v hv
  exact (delta_eq_iff _ _ _).mp (component_delta R x y hx hy hv).symm

theorem flip_preserves {α : Type*} (R : α → α → Prop) (x : α → Bool)
    (hx : Solves R x) (orientation : α → Bool)
    (constant : ∀ u v, R u v → orientation u=orientation v) :
    Solves R (fun v => Bool.xor (x v) (orientation v)) := by
  intro u v huv
  dsimp only
  rw [hx u v huv,constant u v huv]
  cases x v <;> cases orientation v <;> rfl

end Meta61151Parity

namespace Meta61151Binary

def Edge {α β : Type*} [DecidableEq α] (F : β → Finset α) (u v : α) : Prop :=
  u ≠ v ∧ ∃ k, F k = {u,v}

def Pins {α β : Type*} [DecidableEq α] (F : β → Finset α) (S : Finset α) : Prop :=
  ∀ k u, F k = {u} → u ∈ S

theorem exactly_one_iff {α β : Type*} [DecidableEq α] (F : β → Finset α)
    (degree : ∀ k, (F k).card ≤ 2) (S : Finset α) :
    (∀ k, (S ∩ F k).card = 1) ↔
      (∀ k, (F k).Nonempty) ∧ Pins F S ∧
        Meta61151Parity.Solves (Edge F) (fun u => decide (u ∈ S)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have hi : (S ∩ F k).Nonempty := Finset.card_pos.mp (by rw [h k]; decide)
      obtain ⟨u,hu⟩ := hi
      exact ⟨u,(Finset.mem_inter.mp hu).2⟩
    · intro k u hu
      have hk := h k
      rw [hu] at hk
      exact (Meta61151FiberStates.singleton_exactly_one S u).mp hk
    · intro u v huv
      obtain ⟨hne,k,hk⟩ := huv
      have hp := h k
      rw [hk] at hp
      exact (Meta61151FiberStates.pair_exactly_one S u v hne).mp hp
  · rintro ⟨hne,hpins,hedge⟩ k
    have hlo := Finset.card_pos.mpr (hne k)
    have hhi := degree k
    have cases : (F k).card = 1 ∨ (F k).card = 2 := by omega
    rcases cases with h1 | h2
    · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h1
      rw [hu]
      exact (Meta61151FiberStates.singleton_exactly_one S u).mpr (hpins k u hu)
    · obtain ⟨u,v,hne,huv⟩ := Finset.card_eq_two.mp h2
      rw [huv]
      exact (Meta61151FiberStates.pair_exactly_one S u v hne).mpr
        (hedge u v ⟨hne,k,huv⟩)

theorem all_solutions_component_orientation {α β : Type*} [DecidableEq α]
    (F : β → Finset α) (degree : ∀ k, (F k).card ≤ 2)
    (S T : Finset α) (hS : ∀ k, (S ∩ F k).card = 1)
    (hT : ∀ k, (T ∩ F k).card = 1) (root : α) :
    ∃ e : Bool, ∀ v, Relation.EqvGen (Edge F) root v →
      decide (v ∈ T) = Bool.xor (decide (v ∈ S)) e := by
  exact Meta61151Parity.component_orientation (Edge F) _ _
    ((exactly_one_iff F degree S).mp hS).2.2
    ((exactly_one_iff F degree T).mp hT).2.2 root

end Meta61151Binary

namespace Meta61151Orientation

def selected {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (e : α → Bool) : Finset α :=
  Finset.univ.filter (fun u => Bool.xor (decide (u ∈ S)) (e u) = true)

theorem selected_bit {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (e : α → Bool) (u : α) :
    decide (u ∈ selected S e) = Bool.xor (decide (u ∈ S)) (e u) := by
  by_cases hu : u ∈ S <;> cases he : e u <;> simp [selected,hu,he]

theorem flip_solution {α β : Type*} [Fintype α] [DecidableEq α]
    (F : β → Finset α) (degree : ∀ k, (F k).card ≤ 2)
    (S : Finset α) (hS : ∀ k, (S ∩ F k).card = 1)
    (e : α → Bool)
    (constant : ∀ u v, Meta61151Binary.Edge F u v → e u = e v)
    (pinned : ∀ k u, F k = {u} → e u = false) :
    ∀ k, (selected S e ∩ F k).card = 1 := by
  obtain ⟨hne,hpins,hsolve⟩ := (Meta61151Binary.exactly_one_iff F degree S).mp hS
  apply (Meta61151Binary.exactly_one_iff F degree (selected S e)).mpr
  refine ⟨hne,?_,?_⟩
  · intro k u hu
    simp [selected, pinned k u hu, hpins k u hu]
  · have h := Meta61151Parity.flip_preserves (Meta61151Binary.Edge F)
      (fun u => decide (u ∈ S)) hsolve e constant
    intro u v huv
    simpa only [selected_bit] using h u v huv

theorem pinned_orientation_zero {α β : Type*} [DecidableEq α]
    (F : β → Finset α) (S T : Finset α)
    (hS : ∀ k, (S ∩ F k).card = 1) (hT : ∀ k, (T ∩ F k).card = 1)
    (k : β) (u : α) (hu : F k = {u}) (e : Bool)
    (he : decide (u ∈ T) = Bool.xor (decide (u ∈ S)) e) : e = false := by
  have hs := hS k
  have ht := hT k
  rw [hu] at hs ht
  have hs' := (Meta61151FiberStates.singleton_exactly_one S u).mp hs
  have ht' := (Meta61151FiberStates.singleton_exactly_one T u).mp ht
  cases e <;> simp_all

end Meta61151Orientation

namespace Meta61151Choices

theorem feasible_iff {κ : Type*} (P : κ → Bool → Prop) :
    (∃ e : κ → Bool, ∀ c, P c (e c)) ↔ ∀ c, ∃ b, P c b := by
  constructor
  · rintro ⟨e,he⟩ c
    exact ⟨e c,he c⟩
  · intro h
    classical
    exact ⟨fun c => Classical.choose (h c),fun c => Classical.choose_spec (h c)⟩

theorem state_iff {κ : Type*} (P : κ → Bool → Prop) (c : κ) (b : Bool) :
    (∃ e : κ → Bool, (∀ d, P d (e d)) ∧ e c=b) ↔
      P c b ∧ ∀ d, d≠c → ∃ v, P d v := by
  classical
  constructor
  · rintro ⟨e,he,hc⟩
    refine ⟨?_,fun d _ => ⟨e d,he d⟩⟩
    simpa only [hc] using he c
  · rintro ⟨hc,ho⟩
    let e : κ → Bool := fun d => if hd : d=c then b else Classical.choose (ho d hd)
    refine ⟨e,?_,by simp [e]⟩
    intro d
    by_cases hd : d=c
    · subst d; simpa [e] using hc
    · simpa [e,hd] using Classical.choose_spec (ho d hd)

theorem predicate_feasible {κ : Type*} (tests : κ → Bool → Bool) :
    (∃ e : κ → Bool, ∀ c, tests c (e c)=true) ↔
      ∀ c, (tests c false || tests c true)=true := by
  rw [feasible_iff (fun c b => tests c b=true)]
  apply forall_congr'
  intro c
  simp only [Bool.exists_bool, Bool.or_eq_true]

theorem predicate_state {κ : Type*} (tests : κ → Bool → Bool) (c : κ) (b : Bool) :
    (∃ e : κ → Bool, (∀ d, tests d (e d)=true) ∧ e c=b) ↔
      tests c b=true ∧ ∀ d, d≠c → (tests d false || tests d true)=true := by
  rw [state_iff (fun d v => tests d v=true) c b]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro d
  apply imp_congr_right
  intro _
  simp only [Bool.exists_bool, Bool.or_eq_true]

end Meta61151Choices

namespace Meta61151Circuit
open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_append (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by
  simp [run, List.foldl_append]

theorem run_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t,ht,hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    change run gs (w ++ [_]) = _
    rw [ht]; simp

theorem run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  obtain ⟨t,ht,hl⟩ := run_prefix gs w
  rw [ht]; simp [hl]

theorem run_old (gs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t,ht,_⟩ := run_prefix gs w
  rw [ht, List.getD_append _ _ _ _ hi]

def GateOK (n : Nat) (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i < n

inductive Valid : Nat → List Gate → Prop
  | nil (n) : Valid n []
  | cons {n g gs} : GateOK n g → Valid (n+1) gs → Valid n (g::gs)

theorem valid_append {n : Nat} {gs hs : List Gate}
    (hg : Valid n gs) (hh : Valid (n+gs.length) hs) : Valid n (gs++hs) := by
  induction hg with
  | nil n => simpa using hh
  | @cons n g gs h hd ih =>
    apply Valid.cons h
    apply ih
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

def andChain (n acc : Nat) : List Nat → List Gate
  | [] => []
  | r::rs => ⟨.and,[acc,r]⟩ :: andChain (n+1) n rs

def chainOut (n acc : Nat) : List Nat → Nat
  | [] => acc
  | _::rs => chainOut (n+1) n rs

theorem chain_length (rs : List Nat) (n acc : Nat) :
    (andChain n acc rs).length = rs.length := by
  induction rs generalizing n acc with
  | nil => rfl
  | cons r rs ih => simp [andChain, ih]

theorem chain_valid (rs : List Nat) (n acc : Nat) (ha : acc<n)
    (hr : ∀ r ∈ rs, r<n) : Valid n (andChain n acc rs) := by
  induction rs generalizing n acc with
  | nil => exact .nil n
  | cons r rs ih =>
    apply Valid.cons
    · have h := hr r (by simp)
      simp [GateOK, ha, h]
    · apply ih (n+1) n (by omega)
      intro r' h'
      have := hr r' (by simp [h'])
      omega

theorem chain_bound (rs : List Nat) (n acc : Nat) (ha : acc<n) :
    chainOut n acc rs < n + (andChain n acc rs).length := by
  rw [chain_length]
  induction rs generalizing n acc with
  | nil => simpa [chainOut] using ha
  | cons r rs ih =>
    have := ih (n+1) n (by omega)
    simpa [chainOut, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem all_congr_mem {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ i ∈ l, p i=q i) : l.all p=l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (by simp),ih (fun i hi => h i (by simp [hi]))]

theorem chain_eval (rs : List Nat) (n acc : Nat) (w : List Bool)
    (hw : w.length=n) (ha : acc<n) (hr : ∀ r ∈ rs, r<n) :
    (run (andChain n acc rs) w).getD (chainOut n acc rs) false =
      (w.getD acc false && rs.all (fun r => w.getD r false)) := by
  induction rs generalizing n acc w with
  | nil => simp [andChain,chainOut,run]
  | cons r rs ih =>
    let z := w ++ [w.getD acc false && w.getD r false]
    have hz : z.length=n+1 := by simp [z,hw]
    have hold (i : Nat) (hi : i<n) : z.getD i false=w.getD i false := by
      exact List.getD_append _ _ _ _ (by omega)
    have hnew : z.getD n false=(w.getD acc false && w.getD r false) := by
      simp [z,←hw]
    have hrs : ∀ i ∈ rs, i<n := fun i hi => hr i (by simp [hi])
    have hi := ih (n+1) n z hz (by omega) (fun i hi => by have := hrs i hi; omega)
    have hall : rs.all (fun i => z.getD i false)=rs.all (fun i => w.getD i false) := by
      apply all_congr_mem
      intro i hi
      exact hold i (hrs i hi)
    have hstep : run (andChain n acc (r::rs)) w = run (andChain (n+1) n rs) z := by
      simp [andChain,run,GateOp.eval,z]
    rw [hstep]
    change (run (andChain (n+1) n rs) z).getD (chainOut (n+1) n rs) false = _
    rw [hi,hnew,hall]
    simp [Bool.and_assoc]

end Meta61151Circuit

namespace Meta61151Circuit

theorem chain_split (pre post : List Nat) (n acc : Nat) :
    andChain n acc (pre++post) = andChain n acc pre ++
      andChain (n+pre.length) (chainOut n acc pre) post := by
  induction pre generalizing n acc with
  | nil => simp [andChain,chainOut]
  | cons a pre ih =>
    simp [andChain,chainOut,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem chain_prefix_eval (pre post : List Nat) (n acc : Nat) (w : List Bool)
    (hw : w.length=n) (ha : acc<n) (hr : ∀ r ∈ pre++post, r<n) :
    (run (andChain n acc (pre++post)) w).getD (chainOut n acc pre) false =
      (w.getD acc false && pre.all (fun r => w.getD r false)) := by
  rw [chain_split,run_append,run_old]
  · exact chain_eval pre n acc w hw ha (fun r h => hr r (by simp [h]))
  · rw [run_length,hw]
    exact chain_bound pre n acc ha

theorem chain_take_eval (rs : List Nat) (k n acc : Nat) (w : List Bool)
    (hw : w.length=n) (ha : acc<n) (hr : ∀ r ∈ rs, r<n) :
    (run (andChain n acc rs) w).getD (chainOut n acc (rs.take k)) false =
      (w.getD acc false && (rs.take k).all (fun r => w.getD r false)) := by
  have h := chain_prefix_eval (rs.take k) (rs.drop k) n acc w hw ha
    (by simpa using hr)
  simpa using h

theorem take_out_bound (rs : List Nat) (k n acc : Nat) (ha : acc<n) :
    chainOut n acc (rs.take k) < n+(andChain n acc rs).length := by
  have h := chain_bound (rs.take k) n acc ha
  rw [chain_length] at h ⊢
  simp only [List.length_take] at h
  omega

theorem reversed_prefix_eval (rs : List Nat) (k n acc : Nat) (w : List Bool)
    (hw : w.length=n) (ha : acc<n) (hr : ∀ r ∈ rs, r<n) :
    (run (andChain n acc rs.reverse) w).getD
      (chainOut n acc (rs.reverse.take k)) false =
        (w.getD acc false && (rs.drop (rs.length-k)).all (fun r => w.getD r false)) := by
  rw [chain_take_eval rs.reverse k n acc w hw ha (by simpa using hr)]
  congr 1
  have hrev := List.reverse_take (l := rs.reverse) (i := k)
  have hall := congrArg (fun xs : List Nat => xs.all (fun r => w.getD r false)) hrev
  simpa using hall

end Meta61151Circuit

namespace Meta61151Circuit
open PEqualNP.CircuitLowerBounds

def andBatch (ps : List (Nat × Nat)) : List Gate :=
  ps.map (fun p => ⟨.and,[p.1,p.2]⟩)

theorem batch_length (ps : List (Nat × Nat)) : (andBatch ps).length=ps.length := by
  simp [andBatch]

theorem batch_valid (ps : List (Nat × Nat)) (n : Nat)
    (hb : ∀ p ∈ ps, p.1<n ∧ p.2<n) : Valid n (andBatch ps) := by
  induction ps generalizing n with
  | nil => exact .nil n
  | cons p ps ih =>
    apply Valid.cons
    · have hp := hb p (by simp)
      simp [GateOK,hp.1,hp.2]
    · apply ih
      intro q hq
      have := hb q (by simp [hq])
      constructor <;> omega

theorem batch_run (ps : List (Nat × Nat)) (w : List Bool)
    (hb : ∀ p ∈ ps, p.1<w.length ∧ p.2<w.length) :
    run (andBatch ps) w =
      w ++ ps.map (fun p => w.getD p.1 false && w.getD p.2 false) := by
  induction ps generalizing w with
  | nil => simp [andBatch,run]
  | cons p ps ih =>
    let z := w ++ [w.getD p.1 false && w.getD p.2 false]
    have hold (i : Nat) (hi : i<w.length) : z.getD i false=w.getD i false :=
      List.getD_append _ _ _ _ hi
    have ht : ∀ q ∈ ps, q.1<w.length ∧ q.2<w.length :=
      fun q hq => hb q (by simp [hq])
    have hz : ∀ q ∈ ps, q.1<z.length ∧ q.2<z.length := by
      intro q hq
      have := ht q hq
      simp only [z,List.length_append,List.length_singleton]
      constructor <;> omega
    have he : ps.map (fun q => z.getD q.1 false && z.getD q.2 false) =
        ps.map (fun q => w.getD q.1 false && w.getD q.2 false) := by
      apply List.map_congr_left
      intro q hq
      rw [hold q.1 (ht q hq).1,hold q.2 (ht q hq).2]
    have hstep : run (andBatch (p::ps)) w = run (andBatch ps) z := by
      simp [andBatch,run,GateOp.eval,z]
    rw [hstep]
    rw [ih z hz,he]
    simp [z]

theorem batch_eval (ps : List (Nat × Nat)) (w : List Bool)
    (hb : ∀ p ∈ ps, p.1<w.length ∧ p.2<w.length) (i : Fin ps.length) :
    (run (andBatch ps) w).getD (w.length+i.val) false =
      (w.getD ps[i].1 false && w.getD ps[i].2 false) := by
  rw [batch_run ps w hb]
  simp [List.getD,List.getElem?_append_right (by omega : w.length ≤ w.length+i.val),i.isLt]

end Meta61151Circuit

namespace Meta61151Circuit
open PEqualNP.CircuitLowerBounds

def exclusionPairs (rs : List Nat) (n t : Nat) : List (Nat × Nat) :=
  List.ofFn (fun i : Fin rs.length =>
    (chainOut n t (rs.take i.val),
     chainOut (n+rs.length) t (rs.reverse.take (rs.length-(i.val+1)))))

def exclusions (rs : List Nat) (n t : Nat) : List Gate :=
  andChain n t rs ++ andChain (n+rs.length) t rs.reverse ++
    andBatch (exclusionPairs rs n t)

theorem exclusions_length (rs : List Nat) (n t : Nat) :
    (exclusions rs n t).length=3*rs.length := by
  simp [exclusions,chain_length,batch_length,exclusionPairs]
  omega

theorem exclusion_pairs_bound (rs : List Nat) (n t : Nat) (ht : t<n) :
    ∀ p ∈ exclusionPairs rs n t, p.1<n+2*rs.length ∧ p.2<n+2*rs.length := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  have hp := take_out_bound rs i.val n t ht
  have hs := take_out_bound rs.reverse (rs.length-(i.val+1)) (n+rs.length) t (by omega)
  simp only [chain_length,List.length_reverse] at hp hs
  constructor <;> dsimp <;> omega

theorem exclusions_valid (rs : List Nat) (n t : Nat) (ht : t<n)
    (hr : ∀ r ∈ rs, r<n) : Valid n (exclusions rs n t) := by
  apply valid_append
  · apply valid_append
    · exact chain_valid rs n t ht hr
    · rw [chain_length]
      apply chain_valid rs.reverse (n+rs.length) t (by omega)
      intro r h
      have := hr r (by simpa using h)
      omega
  · simp only [List.length_append,chain_length,List.length_reverse]
    have h := batch_valid (exclusionPairs rs n t) (n+2*rs.length)
      (exclusion_pairs_bound rs n t ht)
    convert h using 1 <;> omega

theorem exclusions_eval (rs : List Nat) (n t : Nat) (w : List Bool)
    (hw : w.length=n) (ht : t<n) (htrue : w.getD t false=true)
    (hr : ∀ r ∈ rs, r<n) (i : Fin rs.length) :
    (run (exclusions rs n t) w).getD (n+2*rs.length+i.val) false =
      ((rs.take i.val).all (fun r => w.getD r false) &&
       (rs.drop (i.val+1)).all (fun r => w.getD r false)) := by
  let w1 := run (andChain n t rs) w
  let w2 := run (andChain (n+rs.length) t rs.reverse) w1
  have hw1 : w1.length=n+rs.length := by simp [w1,run_length,chain_length,hw]
  have hw2 : w2.length=n+2*rs.length := by simp [w2,run_length,chain_length,hw1]; omega
  have old1 (r : Nat) (h : r<n) : w1.getD r false=w.getD r false :=
    run_old _ w r (by omega)
  have hpre := take_out_bound rs i.val n t ht
  have hp : w2.getD (chainOut n t (rs.take i.val)) false =
      (rs.take i.val).all (fun r => w.getD r false) := by
    rw [show w2=run (andChain (n+rs.length) t rs.reverse) w1 from rfl,
      run_old _ _ _ (by simpa [w1,run_length,hw] using hpre)]
    exact (chain_take_eval rs i.val n t w hw ht hr).trans (by rw [htrue,Bool.true_and])
  have hs : w2.getD (chainOut (n+rs.length) t
      (rs.reverse.take (rs.length-(i.val+1)))) false =
        (rs.drop (i.val+1)).all (fun r => w.getD r false) := by
    have h := reversed_prefix_eval rs (rs.length-(i.val+1)) (n+rs.length) t w1 hw1
      (by omega) (fun r h => by have := hr r h; omega)
    have hsub : rs.length-(rs.length-(i.val+1))=i.val+1 := by have := i.isLt; omega
    rw [hsub,old1 t ht,htrue,Bool.true_and] at h
    apply h.trans
    apply all_congr_mem
    intro r h
    exact old1 r (hr r (List.mem_of_mem_drop h))
  have hb : ∀ p ∈ exclusionPairs rs n t, p.1<w2.length ∧ p.2<w2.length := by
    rw [hw2]
    exact exclusion_pairs_bound rs n t ht
  have h := batch_eval (exclusionPairs rs n t) w2 hb
    ⟨i.val,by simpa [exclusionPairs] using i.isLt⟩
  simp only [Fin.getElem_fin,exclusionPairs,List.getElem_ofFn] at h
  rw [hw2,hp,hs] at h
  simpa only [exclusions,run_append,exclusionPairs,w2,w1] using h

theorem exclusion_output_bound (rs : List Nat) (n t : Nat) (i : Fin rs.length) :
    n+2*rs.length+i.val < n+(exclusions rs n t).length := by
  rw [exclusions_length]
  have := i.isLt
  omega

end Meta61151Circuit

namespace Meta61151Circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem valid_monotone {n : Nat} {gs : List Gate} (hv : Valid n gs) (out : Nat) :
    Monotone2 ⟨gs,out⟩ := by
  intro g hg
  induction hv with
  | nil => simp at hg
  | @cons n a gs ha hv ih =>
    rcases List.mem_cons.mp hg with rfl | htail
    · exact ⟨by simpa using ha.1,ha.2.1⟩
    · exact ih htail

theorem valid_backward {n : Nat} {gs : List Gate} (hv : Valid n gs) (out : Nat) :
    NestedCover.ReadsBack n ⟨gs,out⟩ := by
  intro j hj i hi
  induction hv generalizing j with
  | nil => simp at hj
  | @cons n a gs ha hv ih =>
    cases j with
    | zero =>
      have h : i∈a.inputs := by simpa [NestedCover.gateAt,List.getD] using hi
      simpa using ha.2.2 i h
    | succ j =>
      have h : i∈(gs.getD j ⟨.or,[]⟩).inputs := by
        simpa [NestedCover.gateAt,List.getD] using hi
      have hbound := ih j (by simpa using hj) (by simpa [NestedCover.gateAt] using h)
      omega

theorem exclusions_official (rs : List Nat) (n t out : Nat) (ht : t<n)
    (hr : ∀ r ∈ rs, r<n) :
    Monotone2 ⟨exclusions rs n t,out⟩ ∧
      NestedCover.ReadsBack n ⟨exclusions rs n t,out⟩ := by
  exact ⟨valid_monotone (exclusions_valid rs n t ht hr) out,
    valid_backward (exclusions_valid rs n t ht hr) out⟩

end Meta61151Circuit

namespace Meta61151Or
open PEqualNP.CircuitLowerBounds Meta61151Circuit

def orBatch (ps : List (Nat × Nat)) : List Gate :=
  ps.map (fun p => ⟨.or,[p.1,p.2]⟩)

theorem batch_length (ps : List (Nat × Nat)) : (orBatch ps).length=ps.length := by
  simp [orBatch]

theorem batch_valid (ps : List (Nat × Nat)) (n : Nat)
    (hb : ∀ p ∈ ps, p.1<n ∧ p.2<n) : Valid n (orBatch ps) := by
  induction ps generalizing n with
  | nil => exact .nil n
  | cons p ps ih =>
    apply Valid.cons
    · have hp := hb p (by simp)
      simp [GateOK,hp.1,hp.2]
    · apply ih
      intro q hq
      have := hb q (by simp [hq])
      constructor <;> omega

theorem batch_run (ps : List (Nat × Nat)) (w : List Bool)
    (hb : ∀ p ∈ ps, p.1<w.length ∧ p.2<w.length) :
    run (orBatch ps) w =
      w ++ ps.map (fun p => w.getD p.1 false || w.getD p.2 false) := by
  induction ps generalizing w with
  | nil => simp [orBatch,run]
  | cons p ps ih =>
    let z := w ++ [w.getD p.1 false || w.getD p.2 false]
    have hold (i : Nat) (hi : i<w.length) : z.getD i false=w.getD i false :=
      List.getD_append _ _ _ _ hi
    have ht : ∀ q ∈ ps, q.1<w.length ∧ q.2<w.length :=
      fun q hq => hb q (by simp [hq])
    have hz : ∀ q ∈ ps, q.1<z.length ∧ q.2<z.length := by
      intro q hq
      have := ht q hq
      simp only [z,List.length_append,List.length_singleton]
      constructor <;> omega
    have he : ps.map (fun q => z.getD q.1 false || z.getD q.2 false) =
        ps.map (fun q => w.getD q.1 false || w.getD q.2 false) := by
      apply List.map_congr_left
      intro q hq
      rw [hold q.1 (ht q hq).1,hold q.2 (ht q hq).2]
    have hstep : run (orBatch (p::ps)) w = run (orBatch ps) z := by
      simp [orBatch,run,GateOp.eval,z]
    rw [hstep]
    rw [ih z hz,he]
    simp [z]

theorem batch_eval (ps : List (Nat × Nat)) (w : List Bool)
    (hb : ∀ p ∈ ps, p.1<w.length ∧ p.2<w.length) (i : Fin ps.length) :
    (run (orBatch ps) w).getD (w.length+i.val) false =
      (w.getD ps[i].1 false || w.getD ps[i].2 false) := by
  rw [batch_run ps w hb]
  simp [List.getD,List.getElem?_append_right (by omega : w.length ≤ w.length+i.val),i.isLt]


theorem any_congr_mem {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ i ∈ l, p i=q i) : l.any p=l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (by simp),ih (fun i hi => h i (by simp [hi]))]

def orChain (n acc : Nat) : List Nat → List Gate
  | [] => []
  | r::rs => ⟨.or,[acc,r]⟩ :: orChain (n+1) n rs

def chainOut (n acc : Nat) : List Nat → Nat
  | [] => acc
  | _::rs => chainOut (n+1) n rs

theorem chain_length (rs : List Nat) (n acc : Nat) :
    (orChain n acc rs).length = rs.length := by
  induction rs generalizing n acc with
  | nil => rfl
  | cons r rs ih => simp [orChain, ih]

theorem chain_valid (rs : List Nat) (n acc : Nat) (ha : acc<n)
    (hr : ∀ r ∈ rs, r<n) : Valid n (orChain n acc rs) := by
  induction rs generalizing n acc with
  | nil => exact .nil n
  | cons r rs ih =>
    apply Valid.cons
    · have h := hr r (by simp)
      simp [GateOK, ha, h]
    · apply ih (n+1) n (by omega)
      intro r' h'
      have := hr r' (by simp [h'])
      omega

theorem chain_bound (rs : List Nat) (n acc : Nat) (ha : acc<n) :
    chainOut n acc rs < n + (orChain n acc rs).length := by
  rw [chain_length]
  induction rs generalizing n acc with
  | nil => simpa [chainOut] using ha
  | cons r rs ih =>
    have := ih (n+1) n (by omega)
    simpa [chainOut, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem chain_eval (rs : List Nat) (n acc : Nat) (w : List Bool)
    (hw : w.length=n) (ha : acc<n) (hr : ∀ r ∈ rs, r<n) :
    (run (orChain n acc rs) w).getD (chainOut n acc rs) false =
      (w.getD acc false || rs.any (fun r => w.getD r false)) := by
  induction rs generalizing n acc w with
  | nil => simp [orChain,chainOut,run]
  | cons r rs ih =>
    let z := w ++ [w.getD acc false || w.getD r false]
    have hz : z.length=n+1 := by simp [z,hw]
    have hold (i : Nat) (hi : i<n) : z.getD i false=w.getD i false := by
      exact List.getD_append _ _ _ _ (by omega)
    have hnew : z.getD n false=(w.getD acc false || w.getD r false) := by
      simp [z,←hw]
    have hrs : ∀ i ∈ rs, i<n := fun i hi => hr i (by simp [hi])
    have hi := ih (n+1) n z hz (by omega) (fun i hi => by have := hrs i hi; omega)
    have hall : rs.any (fun i => z.getD i false)=rs.any (fun i => w.getD i false) := by
      apply any_congr_mem
      intro i hi
      exact hold i (hrs i hi)
    have hstep : run (orChain n acc (r::rs)) w = run (orChain (n+1) n rs) z := by
      simp [orChain,run,GateOp.eval,z]
    rw [hstep]
    change (run (orChain (n+1) n rs) z).getD (chainOut (n+1) n rs) false = _
    rw [hi,hnew,hall]
    simp [Bool.or_assoc]

end Meta61151Or

namespace Meta61151Permissions
open scoped BigOperators

def group {α κ : Type*} [Fintype α] [DecidableEq κ]
    (component : α → κ) (c : κ) : Finset α :=
  Finset.univ.filter (fun u => component u=c)

theorem total_group_card {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (component : α → κ) : ∑ c, (group component c).card = Fintype.card α := by
  simpa [group] using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset α) (Finset.univ : Finset κ) component

noncomputable def inputs {α κ : Type*} [Fintype α] [DecidableEq κ]
    (component : α → κ) (base : α → Bool) (wire : α → Bool → Nat)
    (c : κ) (b : Bool) : List Nat :=
  (group component c).toList.map (fun u => wire u (Bool.xor (base u) b))

theorem inputs_length {α κ : Type*} [Fintype α] [DecidableEq κ]
    (component : α → κ) (base : α → Bool) (wire : α → Bool → Nat) (c : κ) (b : Bool) :
    (inputs component base wire c b).length=(group component c).card := by
  simp [inputs]

theorem total_two_tests {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (component : α → κ) (base : α → Bool) (wire : α → Bool → Nat) :
    (∑ c, ∑ b : Bool, (inputs component base wire c b).length) = 2*Fintype.card α := by
  simp only [inputs_length,Fintype.sum_bool,Finset.sum_add_distrib,total_group_card]
  omega

theorem inputs_bounded {α κ : Type*} [Fintype α] [DecidableEq κ]
    (component : α → κ) (base : α → Bool) (wire : α → Bool → Nat) (c : κ) (b : Bool)
    (n : Nat) (h : ∀ u b, wire u b<n) : ∀ i ∈ inputs component base wire c b, i<n := by
  intro i hi
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
  exact h u _

theorem test_semantics {α κ : Type*} [Fintype α] [DecidableEq κ]
    (component : α → κ) (base : α → Bool) (wire : α → Bool → Nat)
    (c : κ) (b : Bool) (w : List Bool) :
    (inputs component base wire c b).all (fun i => w.getD i false)=true ↔
      ∀ u, component u=c → w.getD (wire u (Bool.xor (base u) b)) false=true := by
  simp [inputs,group,List.all_eq_true]

theorem all_component_tests {α κ : Type*} [Fintype α] [DecidableEq κ]
    (component : α → κ) (base : α → Bool) (wire : α → Bool → Nat)
    (e : κ → Bool) (w : List Bool) :
    (∀ c, (inputs component base wire c (e c)).all (fun i => w.getD i false)=true) ↔
      ∀ u, w.getD (wire u (Bool.xor (base u) (e (component u)))) false=true := by
  simp only [test_semantics]
  constructor
  · intro h u; exact h (component u) u rfl
  · intro h c u hu
    simpa only [hu] using h u

end Meta61151Permissions

namespace Meta61151Circuit
open PEqualNP.CircuitLowerBounds

def familyCost (xs : List (List Nat)) : Nat := (xs.map List.length).sum

def andFamily (n t : Nat) : List (List Nat) → List Gate
  | [] => []
  | x::xs => andChain n t x ++ andFamily (n+x.length) t xs

theorem family_length (xs : List (List Nat)) (n t : Nat) :
    (andFamily n t xs).length=familyCost xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [andFamily,familyCost,chain_length,ih]

theorem family_valid (xs : List (List Nat)) (n t : Nat) (ht : t<n)
    (hb : ∀ x ∈ xs, ∀ r ∈ x, r<n) : Valid n (andFamily n t xs) := by
  induction xs generalizing n with
  | nil => exact .nil n
  | cons x xs ih =>
    apply valid_append (chain_valid x n t ht (hb x (by simp)))
    rw [chain_length]
    apply ih (n+x.length) (by omega)
    intro y hy r hr
    have := hb y (by simp [hy]) r hr
    omega

theorem family_split (pre post : List (List Nat)) (n t : Nat) :
    andFamily n t (pre++post)=andFamily n t pre ++ andFamily (n+familyCost pre) t post := by
  induction pre generalizing n with
  | nil => simp [andFamily,familyCost]
  | cons x pre ih => simp [andFamily,familyCost,ih,List.append_assoc,Nat.add_assoc]

theorem family_item_eval (pre post : List (List Nat)) (xs : List Nat) (n t : Nat)
    (w : List Bool) (hw : w.length=n) (ht : t<n)
    (hb : ∀ r ∈ xs, r<n) :
    (run (andFamily n t (pre++xs::post)) w).getD
      (chainOut (n+familyCost pre) t xs) false =
        (w.getD t false && xs.all (fun r => w.getD r false)) := by
  let w1 := run (andFamily n t pre) w
  have hw1 : w1.length=n+familyCost pre := by simp [w1,run_length,family_length,hw]
  have hold (r : Nat) (hr : r<n) : w1.getD r false=w.getD r false :=
    run_old _ w r (by omega)
  have he := chain_eval xs (n+familyCost pre) t w1 hw1 (by omega)
    (fun r hr => by have := hb r hr; omega)
  have hall : xs.all (fun r => w1.getD r false)=xs.all (fun r => w.getD r false) :=
    all_congr_mem xs _ _ (fun r hr => hold r (hb r hr))
  rw [hold t ht,hall] at he
  rw [family_split]
  simp only [andFamily,run_append]
  rw [run_old]
  · exact he
  · rw [run_length,run_length,family_length,hw]
    exact chain_bound xs (n+familyCost pre) t (by omega)

end Meta61151Circuit

namespace Meta61151Circuit

theorem and_indexed_eval {k : Nat} (p : Fin k → Nat × Nat) (w : List Bool)
    (hb : ∀ i, (p i).1<w.length ∧ (p i).2<w.length) (i : Fin k) :
    (run (andBatch (List.ofFn p)) w).getD (w.length+i.val) false =
      (w.getD (p i).1 false && w.getD (p i).2 false) := by
  have h := batch_eval (List.ofFn p) w (by simpa using hb) ⟨i.val,by simp⟩
  simpa only [Fin.getElem_fin,List.getElem_ofFn] using h

theorem or_indexed_eval {k : Nat} (p : Fin k → Nat × Nat) (w : List Bool)
    (hb : ∀ i, (p i).1<w.length ∧ (p i).2<w.length) (i : Fin k) :
    (run (Meta61151Or.orBatch (List.ofFn p)) w).getD (w.length+i.val) false =
      (w.getD (p i).1 false || w.getD (p i).2 false) := by
  have h := Meta61151Or.batch_eval (List.ofFn p) w (by simpa using hb) ⟨i.val,by simp⟩
  simpa only [Fin.getElem_fin,List.getElem_ofFn] using h

theorem take_drop_all_iff (l : List Nat) (p : Nat → Bool) (i : Fin l.length) :
    ((l.take i.val).all p && (l.drop (i.val+1)).all p)=true ↔
      ∀ j : Fin l.length, j≠i → p l[j]=true := by
  rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨hpre,hpost⟩ j hji
    by_cases hlt : j.val < i.val
    · apply hpre
      apply List.mem_take_iff_getElem.mpr
      exact ⟨j.val,by have := j.isLt; omega,rfl⟩
    · have hne : j.val≠i.val := fun h => hji (Fin.ext h)
      apply hpost
      apply List.mem_drop_iff_getElem.mpr
      refine ⟨j.val-(i.val+1),by have := j.isLt; omega,?_⟩
      have he : i.val+1+(j.val-(i.val+1))=j.val := by omega
      simp only [he,Fin.getElem_fin]
  · intro h
    constructor
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp ha
      exact h ⟨j,by omega⟩ (by intro he; have := congrArg Fin.val he; simp at this; omega)
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp ha
      exact h ⟨i.val+1+j,by omega⟩ (by intro he; have := congrArg Fin.val he; simp at this; omega)

end Meta61151Circuit

namespace Meta61151States
open PEqualNP.CircuitLowerBounds Meta61151Circuit

def feasibilityInputs (k n : Nat) : List Nat := List.ofFn (fun i : Fin k => n+i.val)
def feasibilityGates {k : Nat} (p : Fin k → Bool → Nat) : List Gate :=
  Meta61151Or.orBatch (List.ofFn (fun i => (p i false,p i true)))
def baseGates {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat) : List Gate :=
  feasibilityGates p ++ exclusions (feasibilityInputs k n) (n+k) t
def statePairs {k : Nat} (p : Fin k → Bool → Nat) (n : Nat) (b : Bool) : List (Nat × Nat) :=
  List.ofFn (fun i => (p i b,n+3*k+i.val))
def gates {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat) : List Gate :=
  baseGates p n t ++ andBatch (statePairs p n false) ++ andBatch (statePairs p n true)

theorem feasibility_length {k : Nat} (p : Fin k → Bool → Nat) :
    (feasibilityGates p).length=k := by simp [feasibilityGates,Meta61151Or.batch_length]
theorem base_length {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat) :
    (baseGates p n t).length=4*k := by
  simp [baseGates,feasibility_length,exclusions_length,feasibilityInputs]
  omega
theorem gates_length {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat) :
    (gates p n t).length=6*k := by
  simp [gates,base_length,batch_length,statePairs]
  omega

theorem base_valid {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat)
    (ht : t<n) (hp : ∀ i b, p i b<n) : Valid n (baseGates p n t) := by
  apply valid_append
  · apply Meta61151Or.batch_valid
    simpa using (show ∀ i, p i false<n ∧ p i true<n from fun i => ⟨hp i false,hp i true⟩)
  · rw [feasibility_length]
    apply exclusions_valid _ _ _ (by omega)
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have := i.isLt
    omega

theorem pairs_bound {k : Nat} (p : Fin k → Bool → Nat) (n : Nat) (b : Bool)
    (hp : ∀ i b, p i b<n) : ∀ v ∈ statePairs p n b, v.1<n+4*k ∧ v.2<n+4*k := by
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  have := hp i b
  have := i.isLt
  constructor <;> dsimp <;> omega

theorem gates_valid {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat)
    (ht : t<n) (hp : ∀ i b, p i b<n) : Valid n (gates p n t) := by
  apply valid_append
  · apply valid_append (base_valid p n t ht hp)
    rw [base_length]
    exact batch_valid _ _ (pairs_bound p n false hp)
  · simp only [List.length_append,base_length,batch_length,statePairs,List.length_ofFn]
    apply batch_valid
    intro v hv
    have h := pairs_bound p n true hp v hv
    constructor <;> omega

theorem state_output_bound {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat)
    (i : Fin k) (b : Bool) :
    n+(if b then 5 else 4)*k+i.val < n+(gates p n t).length := by
  rw [gates_length]
  have := i.isLt
  cases b <;> simp <;> omega

theorem feasibility_eval {k : Nat} (p : Fin k → Bool → Nat) (n : Nat) (w : List Bool)
    (hw : w.length=n) (hp : ∀ i b, p i b<n) (i : Fin k) :
    (run (feasibilityGates p) w).getD (n+i.val) false =
      (w.getD (p i false) false || w.getD (p i true) false) := by
  have h := or_indexed_eval (fun i => (p i false,p i true)) w
    (fun i => by rw [hw]; exact ⟨hp i false,hp i true⟩) i
  simpa only [hw,feasibilityGates] using h

theorem base_exclusion {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat) (w : List Bool)
    (hw : w.length=n) (ht : t<n) (htrue : w.getD t false=true)
    (hp : ∀ i b, p i b<n) (i : Fin k) :
    (run (baseGates p n t) w).getD (n+3*k+i.val) false=true ↔
      ∀ j : Fin k, j≠i → (w.getD (p j false) false || w.getD (p j true) false)=true := by
  let w1 := run (feasibilityGates p) w
  have hw1 : w1.length=n+k := by simp [w1,run_length,feasibility_length,hw]
  have htrue1 : w1.getD t false=true := (run_old _ _ _ (by omega)).trans htrue
  have hb : ∀ r ∈ feasibilityInputs k n, r<n+k := by
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have := j.isLt
    omega
  let idx : Fin (feasibilityInputs k n).length := ⟨i.val,by simp [feasibilityInputs]⟩
  have he := exclusions_eval (feasibilityInputs k n) (n+k) t w1 hw1 (by omega) htrue1 hb idx
  have hlength : (feasibilityInputs k n).length=k := by simp [feasibilityInputs]
  have hoff : n+k+2*(feasibilityInputs k n).length+idx.val=n+3*k+i.val := by
    simp only [hlength,idx]; omega
  rw [hoff] at he
  simp only [baseGates,run_append]
  change (run (exclusions (feasibilityInputs k n) (n+k) t) w1).getD (n+3*k+i.val) false=true ↔ _
  rw [he,take_drop_all_iff]
  constructor
  · intro h j hji
    have hh := h ⟨j.val,by simp [feasibilityInputs]⟩ (by
      intro he
      apply hji
      apply Fin.ext
      simpa only [idx] using congrArg (fun x : Fin (feasibilityInputs k n).length => x.val) he)
    simpa only [Fin.getElem_fin,feasibilityInputs,List.getElem_ofFn,feasibility_eval p n w hw hp,w1] using hh
  · intro h j hji
    have hh := h ⟨j.val,by simpa [feasibilityInputs] using j.isLt⟩
      (by
        intro he
        apply hji
        apply Fin.ext
        simpa only [idx] using congrArg (fun x : Fin k => x.val) he)
    have hj : (feasibilityInputs k n)[j] = n+j.val := by
      change (List.ofFn (fun a : Fin k => n+a.val)).get
        ⟨j.val,by simpa [feasibilityInputs] using j.isLt⟩ = n+j.val
      simp [List.get_ofFn]
    rw [hj]
    exact (feasibility_eval p n w hw hp ⟨j.val,by simpa [feasibilityInputs] using j.isLt⟩).trans hh

end Meta61151States

namespace Meta61151States
open PEqualNP.CircuitLowerBounds Meta61151Circuit

theorem state_value {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat) (w : List Bool)
    (hw : w.length=n) (hp : ∀ i b, p i b<n) (i : Fin k) (b : Bool) :
    (run (gates p n t) w).getD (n+(if b then 5 else 4)*k+i.val) false =
      (w.getD (p i b) false && (run (baseGates p n t) w).getD (n+3*k+i.val) false) := by
  let wb := run (baseGates p n t) w
  let wf := run (andBatch (statePairs p n false)) wb
  have hwb : wb.length=n+4*k := by simp [wb,run_length,base_length,hw]
  have hwf : wf.length=n+5*k := by
    simp [wf,run_length,hwb,batch_length,statePairs]; omega
  have hp0 (j : Fin k) (e : Bool) : p j e<wb.length := by
    rw [hwb]; have := hp j e; omega
  have hx0 (j : Fin k) : n+3*k+j.val<wb.length := by rw [hwb]; have := j.isLt; omega
  have oldb (j : Fin k) (e : Bool) : wb.getD (p j e) false=w.getD (p j e) false :=
    run_old _ _ _ (by rw [hw]; exact hp j e)
  have oldf (r : Nat) (hr : r<wb.length) : wf.getD r false=wb.getD r false :=
    run_old _ _ _ hr
  have hout : run (gates p n t) w=run (andBatch (statePairs p n true)) wf := by
    simp only [gates,run_append,wf,wb]
  rw [hout]
  cases b with
  | false =>
    change (run (andBatch (statePairs p n true)) wf).getD (n+4*k+i.val) false = _
    rw [run_old _ _ _ (by rw [hwf]; have := i.isLt; omega)]
    have h := and_indexed_eval (fun j : Fin k => (p j false,n+3*k+j.val)) wb
      (fun j => ⟨hp0 j false,hx0 j⟩) i
    rw [hwb,oldb i false] at h
    exact h
  | true =>
    change (run (andBatch (statePairs p n true)) wf).getD (n+5*k+i.val) false = _
    have h := and_indexed_eval (fun j : Fin k => (p j true,n+3*k+j.val)) wf
      (fun j => by
        have h1 := hp0 j true
        have h2 := hx0 j
        rw [hwf]; rw [hwb] at h1 h2
        constructor <;> omega) i
    rw [hwf,oldf _ (hp0 i true),oldf _ (hx0 i),oldb i true] at h
    exact h

theorem state_attainable {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat) (w : List Bool)
    (hw : w.length=n) (ht : t<n) (htrue : w.getD t false=true)
    (hp : ∀ i b, p i b<n) (i : Fin k) (b : Bool) :
    (run (gates p n t) w).getD (n+(if b then 5 else 4)*k+i.val) false=true ↔
      ∃ e : Fin k → Bool, (∀ j, w.getD (p j (e j)) false=true) ∧ e i=b := by
  rw [state_value p n t w hw hp i b,Bool.and_eq_true,base_exclusion p n t w hw ht htrue hp i]
  exact (Meta61151Choices.predicate_state (fun j e => w.getD (p j e) false) i b).symm

end Meta61151States

namespace Meta61151States
open PEqualNP.CircuitLowerBounds Meta61151Circuit

def globalOut (k n t : Nat) : Nat := chainOut (n+k) t (feasibilityInputs k n)

theorem global_bound {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat) (ht : t<n) :
    globalOut k n t < n+(gates p n t).length := by
  have h := chain_bound (feasibilityInputs k n) (n+k) t (by omega)
  simp only [chain_length,feasibilityInputs,List.length_ofFn] at h
  rw [gates_length]
  dsimp [globalOut,feasibilityInputs]
  omega

theorem global_feasible {k : Nat} (p : Fin k → Bool → Nat) (n t : Nat) (w : List Bool)
    (hw : w.length=n) (ht : t<n) (htrue : w.getD t false=true)
    (hp : ∀ i b, p i b<n) :
    (run (gates p n t) w).getD (globalOut k n t) false=true ↔
      ∃ e : Fin k → Bool, ∀ j, w.getD (p j (e j)) false=true := by
  let rs := feasibilityInputs k n
  let front := feasibilityGates p ++ andChain (n+k) t rs
  let tail := andChain (n+k+rs.length) t rs.reverse ++
    andBatch (exclusionPairs rs (n+k) t) ++ andBatch (statePairs p n false) ++
    andBatch (statePairs p n true)
  have hsplit : gates p n t=front++tail := by
    simp only [gates,baseGates,exclusions,front,tail,rs,List.append_assoc]
  have hbound : globalOut k n t<(run front w).length := by
    have h := chain_bound rs (n+k) t (by omega)
    simpa only [globalOut,front,run_length,List.length_append,feasibility_length,hw,rs,Nat.add_assoc] using h
  rw [hsplit,run_append,run_old _ _ _ hbound]
  let w1 := run (feasibilityGates p) w
  have hw1 : w1.length=n+k := by simp [w1,run_length,feasibility_length,hw]
  have htrue1 : w1.getD t false=true := (run_old _ _ _ (by omega)).trans htrue
  have hb : ∀ r∈rs, r<n+k := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have := i.isLt
    omega
  have hc := chain_eval rs (n+k) t w1 hw1 (by omega) hb
  rw [htrue1,Bool.true_and] at hc
  have he : (run front w).getD (globalOut k n t) false=rs.all (fun r => w1.getD r false) := by
    simpa only [front,run_append,globalOut,rs,w1] using hc
  rw [he,Meta61151Choices.predicate_feasible (fun j b => w.getD (p j b) false)]
  simp only [rs,feasibilityInputs,List.all_eq_true,List.forall_mem_ofFn_iff]
  apply forall_congr'
  intro j
  rw [show w1.getD (n+j.val) false=(w.getD (p j false) false || w.getD (p j true) false)
    from feasibility_eval p n w hw hp j]

end Meta61151States

namespace Meta61151Components

abbrev Component {α : Type*} (R : α → α → Prop) := Quotient (Relation.EqvGen.setoid R)
def component {α : Type*} (R : α → α → Prop) (u : α) : Component R := Quotient.mk _ u

theorem component_surjective {α : Type*} (R : α → α → Prop) :
    Function.Surjective (component R) := by
  intro c
  exact ⟨c.out,Quotient.out_eq c⟩

noncomputable instance componentFintype {α : Type*} [Fintype α] (R : α → α → Prop) :
    Fintype (Component R) := by
  classical
  exact Fintype.ofSurjective (component R) (component_surjective R)

theorem component_card {α : Type*} [Fintype α] (R : α → α → Prop) :
    Fintype.card (Component R) ≤ Fintype.card α :=
  Fintype.card_le_of_surjective (component R) (component_surjective R)

theorem component_edge {α : Type*} (R : α → α → Prop) {u v : α} (h : R u v) :
    component R u=component R v := Quotient.sound (Relation.EqvGen.rel u v h)

theorem all_solutions {α : Type*} (R : α → α → Prop) (x y : α → Bool)
    (hx : Meta61151Parity.Solves R x) (hy : Meta61151Parity.Solves R y) :
    ∃ e : Component R → Bool, ∀ u, y u=Bool.xor (x u) (e (component R u)) := by
  let e : Component R → Bool := fun c => Meta61151Parity.delta (x c.out) (y c.out)
  refine ⟨e,?_⟩
  intro u
  have hrel : Relation.EqvGen R (component R u).out u :=
    Quotient.exact (Quotient.out_eq (component R u))
  have hd := Meta61151Parity.component_delta R x y hx hy hrel
  exact (Meta61151Parity.delta_eq_iff _ _ _).mp hd.symm

def pinned {α β : Type*} [DecidableEq α] (F : β → Finset α)
    (c : Component (Meta61151Binary.Edge F)) : Prop :=
  ∃ k u, F k={u} ∧ component (Meta61151Binary.Edge F) u=c

theorem exact_cover_representation {α β : Type*} [DecidableEq α]
    (F : β → Finset α) (degree : ∀ k, (F k).card≤2)
    (S T : Finset α) (hS : ∀ k, (S∩F k).card=1) (hT : ∀ k, (T∩F k).card=1) :
    ∃ e : Component (Meta61151Binary.Edge F) → Bool,
      (∀ c, pinned F c → e c=false) ∧
      ∀ u, decide (u∈T)=Bool.xor (decide (u∈S)) (e (component (Meta61151Binary.Edge F) u)) := by
  obtain ⟨e,he⟩ := all_solutions (Meta61151Binary.Edge F)
    (fun u => decide (u∈S)) (fun u => decide (u∈T))
    ((Meta61151Binary.exactly_one_iff F degree S).mp hS).2.2
    ((Meta61151Binary.exactly_one_iff F degree T).mp hT).2.2
  refine ⟨e,?_,he⟩
  intro c hc
  obtain ⟨k,u,hu,hc⟩ := hc
  have h := Meta61151Orientation.pinned_orientation_zero F S T hS hT k u hu _ (he u)
  simpa only [hc] using h

theorem exact_cover_reconstruction {α β : Type*} [Fintype α] [DecidableEq α]
    (F : β → Finset α) (degree : ∀ k, (F k).card≤2)
    (S : Finset α) (hS : ∀ k, (S∩F k).card=1)
    (e : Component (Meta61151Binary.Edge F) → Bool) (he : ∀ c, pinned F c → e c=false) :
    ∀ k, (Meta61151Orientation.selected S (fun u => e (component (Meta61151Binary.Edge F) u)) ∩ F k).card=1 := by
  apply Meta61151Orientation.flip_solution F degree S hS
  · intro u v huv
    exact congrArg e (component_edge _ huv)
  · intro k u hu
    exact he _ ⟨k,u,hu,rfl⟩

end Meta61151Components

namespace Meta61151Circuit

def familyOut (xs : List (List Nat)) (n t : Nat) (i : Fin xs.length) : Nat :=
  chainOut (n+familyCost (xs.take i.val)) t xs[i.val]

theorem item_split (xs : List (List Nat)) (i : Fin xs.length) :
    xs.take i.val ++ xs[i.val] :: xs.drop (i.val+1)=xs := by
  rw [List.getElem_cons_drop,List.take_append_drop]

theorem family_out_bound (xs : List (List Nat)) (n t : Nat) (ht : t<n) (i : Fin xs.length) :
    familyOut xs n t i < n+(andFamily n t xs).length := by
  have h := chain_bound xs[i.val] (n+familyCost (xs.take i.val)) t (by omega)
  rw [chain_length] at h
  have hc : familyCost (xs.take i.val)+xs[i.val].length+familyCost (xs.drop (i.val+1))=familyCost xs := by
    have hh := congrArg familyCost (item_split xs i)
    simpa only [familyCost,List.map_append,List.map_cons,List.sum_append,List.sum_cons,Nat.add_assoc] using hh
  rw [family_length]
  dsimp only [familyOut]
  omega

theorem family_out_eval (xs : List (List Nat)) (n t : Nat) (w : List Bool)
    (hw : w.length=n) (ht : t<n) (hb : ∀ x∈xs, ∀ r∈x, r<n) (i : Fin xs.length) :
    (run (andFamily n t xs) w).getD (familyOut xs n t i) false =
      (w.getD t false && xs[i.val].all (fun r => w.getD r false)) := by
  have h := family_item_eval (xs.take i.val) (xs.drop (i.val+1)) xs[i.val] n t w hw ht
    (hb xs[i.val] (List.getElem_mem i.isLt))
  rw [item_split xs i] at h
  exact h

def testLists {k : Nat} (L : Fin k → Bool → List Nat) : List (List Nat) :=
  List.ofFn (fun i => L i false) ++ List.ofFn (fun i => L i true)

def testSlot {k : Nat} (L : Fin k → Bool → List Nat) (i : Fin k) (b : Bool) :
    Fin (testLists L).length :=
  ⟨(if b then k else 0)+i.val,by
    simp only [testLists,List.length_append,List.length_ofFn]
    have := i.isLt
    cases b <;> simp <;> omega⟩

theorem test_lookup {k : Nat} (L : Fin k → Bool → List Nat) (i : Fin k) (b : Bool) :
    (testLists L)[(testSlot L i b).val] = L i b := by
  cases b <;> simp [testLists,testSlot,List.getElem_append,i.isLt]

theorem test_cost {k : Nat} (L : Fin k → Bool → List Nat) :
    familyCost (testLists L)=∑ i, ((L i false).length+(L i true).length) := by
  simp [familyCost,testLists,List.map_ofFn,List.sum_ofFn,Finset.sum_add_distrib]

end Meta61151Circuit

namespace Meta61151Compile
open PEqualNP.CircuitLowerBounds Meta61151Circuit

def cost {k : Nat} (L : Fin k → Bool → List Nat) := familyCost (testLists L)
def testGates {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) := andFamily n t (testLists L)
def testWire {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) (i : Fin k) (b : Bool) :=
  familyOut (testLists L) n t (testSlot L i b)
def gates {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) : List Gate :=
  testGates L n t ++ Meta61151States.gates (testWire L n t) (n+cost L) t

theorem prefix_length {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) :
    (testGates L n t).length=cost L := family_length _ _ _
theorem gates_length {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) :
    (gates L n t).length=cost L+6*k := by
  simp [gates,prefix_length,Meta61151States.gates_length]
theorem test_bound {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) (ht : t<n)
    (i : Fin k) (b : Bool) : testWire L n t i b<n+cost L := by
  simpa only [family_length,testWire,cost] using family_out_bound (testLists L) n t ht (testSlot L i b)

theorem list_bounds {k : Nat} (L : Fin k → Bool → List Nat) (n : Nat)
    (hL : ∀ i b, ∀ r∈L i b, r<n) : ∀ xs∈testLists L, ∀ r∈xs, r<n := by
  intro xs hx
  rcases List.mem_append.mp hx with hf | ht
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact hL i false
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hL i true

theorem gates_valid {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) (ht : t<n)
    (hL : ∀ i b, ∀ r∈L i b, r<n) : Valid n (gates L n t) := by
  apply valid_append (family_valid _ n t ht (list_bounds L n hL))
  rw [family_length]
  exact Meta61151States.gates_valid _ (n+cost L) t (by omega) (test_bound L n t ht)

theorem test_eval {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) (w : List Bool)
    (hw : w.length=n) (ht : t<n) (htrue : w.getD t false=true)
    (hL : ∀ i b, ∀ r∈L i b, r<n) (i : Fin k) (b : Bool) :
    (run (testGates L n t) w).getD (testWire L n t i b) false=(L i b).all (fun r => w.getD r false) := by
  have h := family_out_eval (testLists L) n t w hw ht (list_bounds L n hL) (testSlot L i b)
  rw [test_lookup,htrue,Bool.true_and] at h
  exact h

theorem global_eval {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) (w : List Bool)
    (hw : w.length=n) (ht : t<n) (htrue : w.getD t false=true)
    (hL : ∀ i b, ∀ r∈L i b, r<n) :
    (run (gates L n t) w).getD (Meta61151States.globalOut k (n+cost L) t) false=true ↔
      ∃ e : Fin k → Bool, ∀ j, (L j (e j)).all (fun r => w.getD r false)=true := by
  let w1 := run (testGates L n t) w
  have hw1 : w1.length=n+cost L := by simp [w1,run_length,prefix_length,hw]
  have ht1 : w1.getD t false=true := (run_old _ _ _ (by omega)).trans htrue
  have h := Meta61151States.global_feasible (testWire L n t) (n+cost L) t w1 hw1
    (by omega) ht1 (test_bound L n t ht)
  simp only [gates,run_append]
  rw [h]
  simp only [w1,test_eval L n t w hw ht htrue hL]

theorem state_eval {k : Nat} (L : Fin k → Bool → List Nat) (n t : Nat) (w : List Bool)
    (hw : w.length=n) (ht : t<n) (htrue : w.getD t false=true)
    (hL : ∀ i b, ∀ r∈L i b, r<n) (i : Fin k) (b : Bool) :
    (run (gates L n t) w).getD (n+cost L+(if b then 5 else 4)*k+i.val) false=true ↔
      ∃ e : Fin k → Bool, (∀ j, (L j (e j)).all (fun r => w.getD r false)=true) ∧ e i=b := by
  let w1 := run (testGates L n t) w
  have hw1 : w1.length=n+cost L := by simp [w1,run_length,prefix_length,hw]
  have ht1 : w1.getD t false=true := (run_old _ _ _ (by omega)).trans htrue
  have h := Meta61151States.state_attainable (testWire L n t) (n+cost L) t w1 hw1
    (by omega) ht1 (test_bound L n t ht) i b
  simp only [gates,run_append]
  rw [h]
  simp only [w1,test_eval L n t w hw ht htrue hL]

end Meta61151Compile

namespace Meta61151PinnedTests
open Meta61151Circuit Meta61151Permissions
open scoped BigOperators

noncomputable def lists {α : Type*} [Fintype α] {k : Nat}
    (component : α → Fin k) (base : α → Bool) (wire : α → Bool → Nat)
    (allowed : Fin k → Bool → Bool) (f t : Nat) (c : Fin k) (b : Bool) : List Nat :=
  (if allowed c b then t else f) :: inputs component base wire c b

theorem bounded {α : Type*} [Fintype α] {k : Nat}
    (component : α → Fin k) (base : α → Bool) (wire : α → Bool → Nat)
    (allowed : Fin k → Bool → Bool) (f t n : Nat) (hf : f<n) (ht : t<n)
    (hw : ∀ u b, wire u b<n) : ∀ c b, ∀ r∈lists component base wire allowed f t c b, r<n := by
  intro c b r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · split <;> assumption
  · exact inputs_bounded component base wire c b n hw r hr

theorem semantics {α : Type*} [Fintype α] {k : Nat}
    (component : α → Fin k) (base : α → Bool) (wire : α → Bool → Nat)
    (allowed : Fin k → Bool → Bool) (f t : Nat) (w : List Bool)
    (hf : w.getD f false=false) (ht : w.getD t false=true) (c : Fin k) (b : Bool) :
    (lists component base wire allowed f t c b).all (fun r => w.getD r false)=true ↔
      allowed c b=true ∧ ∀ u, component u=c → w.getD (wire u (Bool.xor (base u) b)) false=true := by
  have hg : w.getD (if allowed c b then t else f) false=allowed c b := by
    cases h : allowed c b
    · simpa only [h,Bool.false_eq_true,ite_false] using hf
    · simpa only [h,ite_true] using ht
  change (w.getD (if allowed c b then t else f) false &&
    (inputs component base wire c b).all (fun r => w.getD r false))=true ↔ _
  rw [hg,Bool.and_eq_true,test_semantics]

theorem cost_eq {α : Type*} [Fintype α] {k : Nat}
    (component : α → Fin k) (base : α → Bool) (wire : α → Bool → Nat)
    (allowed : Fin k → Bool → Bool) (f t : Nat) :
    Meta61151Compile.cost (lists component base wire allowed f t)=2*Fintype.card α+2*k := by
  rw [Meta61151Compile.cost,test_cost]
  simp only [lists,List.length_cons,inputs_length,Finset.sum_add_distrib]
  simp only [total_group_card,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

theorem gates_length {α : Type*} [Fintype α] {k : Nat}
    (component : α → Fin k) (base : α → Bool) (wire : α → Bool → Nat)
    (allowed : Fin k → Bool → Bool) (f t n : Nat) :
    (Meta61151Compile.gates (lists component base wire allowed f t) n t).length=
      2*Fintype.card α+8*k := by
  rw [Meta61151Compile.gates_length,cost_eq]
  omega

end Meta61151PinnedTests

namespace Meta61151ResidualChoices

theorem split_card {α : Type*} [DecidableEq α] (S F T B : Finset α) (hbranch : S∩T=B) :
    (S∩F).card=(B∩F).card+(S∩(F\T)).card := by
  have hleft : (S∩F)∩T=B∩F := by rw [←hbranch]; ext x; simp [and_comm,and_left_comm]
  have hright : (S∩F)\T=S∩(F\T) := by ext x; simp [and_assoc]
  have h := Finset.card_inter_add_card_sdiff (S∩F) T
  rw [hleft,hright] at h
  exact h.symm

theorem zero_iff {α : Type*} [DecidableEq α] (S R : Finset α) :
    (S∩R).card=0 ↔ ∀ r∈R, r∉S := by
  rw [Finset.card_eq_zero]
  constructor
  · intro h r hr hs
    have hm : r∈S∩R := Finset.mem_inter.mpr ⟨hs,hr⟩
    rw [h] at hm
    exact Finset.notMem_empty r hm
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hs,hR⟩ := Finset.mem_inter.mp hr
    exact h r hR hs

theorem branch_exact_one {α : Type*} [DecidableEq α] (S F T B : Finset α)
    (hbranch : S∩T=B) :
    (S∩F).card=1 ↔
      ((B∩F).card=0 ∧ (S∩(F\T)).card=1) ∨
      ((B∩F).card=1 ∧ ∀ r∈F\T, r∉S) := by
  rw [←zero_iff S (F\T)]
  have h := split_card S F T B hbranch
  omega

theorem remaining_degree {α : Type*} [DecidableEq α] (F T : Finset α)
    (hdegree : F.card≤3) (hhit : F.card=3 → (F∩T).Nonempty) : (F\T).card≤2 := by
  have h := Finset.card_sdiff_add_card_inter F T
  by_cases hc : F.card=3
  · have hp := Finset.card_pos.mpr (hhit hc)
    omega
  · omega

theorem no_branch_with_two {α : Type*} [DecidableEq α] (S F T B : Finset α)
    (hbranch : S∩T=B) (hbad : 2≤(B∩F).card) : (S∩F).card≠1 := by
  have h := split_card S F T B hbranch
  omega

end Meta61151ResidualChoices

namespace Meta61151Signed
open Meta61151Components

def Adj {α : Type*} (R : α → α → Bool → Prop) (u v : α) : Prop := ∃ s, R u v s
def Solves {α : Type*} (R : α → α → Bool → Prop) (x : α → Bool) : Prop :=
  ∀ u v s, R u v s → x u=Bool.xor (x v) s

theorem same_shift_delta (a b s : Bool) :
    Meta61151Parity.delta (Bool.xor a s) (Bool.xor b s)=Meta61151Parity.delta a b := by
  cases a <;> cases b <;> cases s <;> rfl

theorem component_delta {α : Type*} (R : α → α → Bool → Prop) (x y : α → Bool)
    (hx : Solves R x) (hy : Solves R y) {u v : α} (h : Relation.EqvGen (Adj R) u v) :
    Meta61151Parity.delta (x u) (y u)=Meta61151Parity.delta (x v) (y v) := by
  induction h with
  | rel a b hab =>
    obtain ⟨s,hs⟩ := hab
    rw [hx a b s hs,hy a b s hs]
    exact same_shift_delta _ _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem all_solutions {α : Type*} (R : α → α → Bool → Prop) (x y : α → Bool)
    (hx : Solves R x) (hy : Solves R y) :
    ∃ e : Component (Adj R) → Bool,
      ∀ u, y u=Bool.xor (x u) (e (component (Adj R) u)) := by
  let e : Component (Adj R) → Bool := fun c => Meta61151Parity.delta (x c.out) (y c.out)
  refine ⟨e,?_⟩
  intro u
  have hrel : Relation.EqvGen (Adj R) (component (Adj R) u).out u :=
    Quotient.exact (Quotient.out_eq (component (Adj R) u))
  have hd := component_delta R x y hx hy hrel
  exact (Meta61151Parity.delta_eq_iff _ _ _).mp hd.symm

theorem flip_preserves {α : Type*} (R : α → α → Bool → Prop) (x : α → Bool)
    (hx : Solves R x) (e : Component (Adj R) → Bool) :
    Solves R (fun u => Bool.xor (x u) (e (component (Adj R) u))) := by
  intro u v s h
  dsimp only
  rw [hx u v s h,component_edge (Adj R) ⟨s,h⟩]
  cases x v <;> cases s <;> cases e (component (Adj R) v) <;> rfl

theorem equal_forces_zero (a b : Bool) (h : Bool.xor a b=a) : b=false := by
  cases a <;> cases b <;> simp_all

theorem pinned_representation {α : Type*} (R : α → α → Bool → Prop) (x y : α → Bool)
    (P : Set α) (hx : Solves R x) (hy : Solves R y) (hp : ∀ u∈P, y u=x u) :
    ∃ e : Component (Adj R) → Bool,
      (∀ u∈P, e (component (Adj R) u)=false) ∧
      ∀ u, y u=Bool.xor (x u) (e (component (Adj R) u)) := by
  obtain ⟨e,he⟩ := all_solutions R x y hx hy
  refine ⟨e,?_,he⟩
  intro u hu
  apply equal_forces_zero (x u)
  exact (he u).symm.trans (hp u hu)

theorem pinned_reconstruction {α : Type*} (R : α → α → Bool → Prop) (x : α → Bool)
    (P : Set α) (hx : Solves R x) (e : Component (Adj R) → Bool)
    (hp : ∀ u∈P, e (component (Adj R) u)=false) :
    Solves R (fun u => Bool.xor (x u) (e (component (Adj R) u))) ∧
      ∀ u∈P, Bool.xor (x u) (e (component (Adj R) u))=x u := by
  refine ⟨flip_preserves R x hx e,?_⟩
  intro u hu
  rw [hp u hu]
  simp

theorem encoded_pair (a b u v : Bool) :
    Bool.xor a u=!(Bool.xor b v) ↔ u=Bool.xor v (!(Bool.xor a b)) := by
  cases a <;> cases b <;> cases u <;> cases v <;> decide

theorem encoded_fixed (a u b : Bool) : Bool.xor a u=b ↔ u=Bool.xor a b := by
  cases a <;> cases u <;> cases b <;> decide

end Meta61151Signed

namespace Meta61151SignedIndexed
open Meta61151Components

noncomputable def count {α : Type*} [Fintype α] (R : α → α → Bool → Prop) : Nat :=
  Fintype.card (Component (Meta61151Signed.Adj R))

noncomputable def index {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (u : α) : Fin (count R) :=
  (Fintype.equivFin (Component (Meta61151Signed.Adj R))) (component (Meta61151Signed.Adj R) u)

theorem count_le {α : Type*} [Fintype α] (R : α → α → Bool → Prop) :
    count R≤Fintype.card α := component_card _

noncomputable def allowed {α : Type*} [Fintype α] (R : α → α → Bool → Prop)
    (P : Set α) (c : Fin (count R)) (b : Bool) : Bool := by
  classical
  exact decide (∀ u∈P, index R u=c → b=false)

theorem allowed_all {α : Type*} [Fintype α] (R : α → α → Bool → Prop)
    (P : Set α) (e : Fin (count R) → Bool) :
    (∀ c, allowed R P c (e c)=true) ↔ ∀ u∈P, e (index R u)=false := by
  classical
  simp only [allowed,decide_eq_true_eq]
  constructor
  · intro h u hu; exact h (index R u) u hu rfl
  · intro h c u hu he
    rw [←he]
    exact h u hu

theorem representation {α : Type*} [Fintype α] (R : α → α → Bool → Prop)
    (P : Set α) (x y : α → Bool) (hx : Meta61151Signed.Solves R x)
    (hy : Meta61151Signed.Solves R y) (hpin : ∀ u∈P, y u=x u) :
    ∃ e : Fin (count R) → Bool, (∀ c, allowed R P c (e c)=true) ∧
      ∀ u, y u=Bool.xor (x u) (e (index R u)) := by
  obtain ⟨e,he,hval⟩ := Meta61151Signed.pinned_representation R x y P hx hy hpin
  let eqv := Fintype.equivFin (Component (Meta61151Signed.Adj R))
  refine ⟨fun c => e (eqv.symm c),?_,?_⟩
  · apply (allowed_all R P _).mpr
    intro u hu
    simpa [index,eqv] using he u hu
  · intro u
    simpa [index,eqv] using hval u

theorem reconstruction {α : Type*} [Fintype α] (R : α → α → Bool → Prop)
    (P : Set α) (x : α → Bool) (hx : Meta61151Signed.Solves R x)
    (e : Fin (count R) → Bool) (he : ∀ c, allowed R P c (e c)=true) :
    Meta61151Signed.Solves R (fun u => Bool.xor (x u) (e (index R u))) ∧
      ∀ u∈P, Bool.xor (x u) (e (index R u))=x u := by
  have hp := (allowed_all R P e).mp he
  exact Meta61151Signed.pinned_reconstruction R x P hx
    (fun c => e ((Fintype.equivFin (Component (Meta61151Signed.Adj R))) c)) hp

def Good {α : Type*} (R : α → α → Bool → Prop) (P : Set α) (x : α → Bool)
    (w : α → Bool → Bool) (y : α → Bool) : Prop :=
  Meta61151Signed.Solves R y ∧ (∀ u∈P, y u=x u) ∧ ∀ u, w u (y u)=true

theorem feasible_iff {α : Type*} [Fintype α] (R : α → α → Bool → Prop)
    (P : Set α) (x : α → Bool) (hx : Meta61151Signed.Solves R x) (w : α → Bool → Bool) :
    (∃ e : Fin (count R) → Bool, (∀ c, allowed R P c (e c)=true) ∧
      ∀ u, w u (Bool.xor (x u) (e (index R u)))=true) ↔ ∃ y, Good R P x w y := by
  constructor
  · rintro ⟨e,he,hw⟩
    obtain ⟨hs,hp⟩ := reconstruction R P x hx e he
    exact ⟨_,hs,hp,hw⟩
  · rintro ⟨y,hs,hp,hw⟩
    obtain ⟨e,he,hval⟩ := representation R P x y hx hs hp
    refine ⟨e,he,?_⟩
    intro u
    simpa only [hval u] using hw u

theorem state_iff {α : Type*} [Fintype α] (R : α → α → Bool → Prop)
    (P : Set α) (x : α → Bool) (hx : Meta61151Signed.Solves R x) (w : α → Bool → Bool)
    (u : α) (b : Bool) :
    (∃ e : Fin (count R) → Bool, ((∀ c, allowed R P c (e c)=true) ∧
      ∀ v, w v (Bool.xor (x v) (e (index R v)))=true) ∧ e (index R u)=Bool.xor (x u) b) ↔
      ∃ y, Good R P x w y ∧ y u=b := by
  constructor
  · rintro ⟨e,⟨he,hw⟩,hb⟩
    obtain ⟨hs,hp⟩ := reconstruction R P x hx e he
    refine ⟨_,⟨hs,hp,hw⟩,?_⟩
    exact (Meta61151Signed.encoded_fixed _ _ _).mpr hb
  · rintro ⟨y,⟨hs,hp,hw⟩,hb⟩
    obtain ⟨e,he,hval⟩ := representation R P x y hx hs hp
    refine ⟨e,⟨he,fun v => by simpa only [hval v] using hw v⟩,?_⟩
    exact (Meta61151Signed.encoded_fixed _ _ _).mp ((hval u).symm.trans hb)

end Meta61151SignedIndexed

namespace Meta61151BranchFiber

def Fixed {α : Type*} [DecidableEq α] (F T B : Finset α) (r : α) : Prop :=
  ((B∩F).card=1 ∧ r∈F\T) ∨ ((B∩F).card=0 ∧ F\T={r})

def Edge {α : Type*} [DecidableEq α] (F T B : Finset α) (u v : α) : Prop :=
  (B∩F).card=0 ∧ u≠v ∧ F\T={u,v}

theorem normalize {α : Type*} [DecidableEq α] (F T B S₀ S : Finset α)
    (hbase : S₀∩T=B) (hgood : (S₀∩F).card=1) (hbranch : S∩T=B)
    (hdegree : (F\T).card≤2) :
    (S∩F).card=1 ↔
      (∀ r, Fixed F T B r → decide (r∈S)=decide (r∈S₀)) ∧
      Meta61151Parity.Solves (Edge F T B) (fun r => decide (r∈S)) := by
  have hc0 := Meta61151ResidualChoices.split_card S₀ F T B hbase
  have hc := Meta61151ResidualChoices.split_card S F T B hbranch
  have hb : (B∩F).card≤1 := by omega
  constructor
  · intro hs
    constructor
    · intro r hr
      rcases hr with ⟨h1,hr⟩ | ⟨h0,hr⟩
      · have hz : (S∩(F\T)).card=0 := by omega
        have hz0 : (S₀∩(F\T)).card=0 := by omega
        have hn := (Meta61151ResidualChoices.zero_iff S (F\T)).mp hz r hr
        have hn0 := (Meta61151ResidualChoices.zero_iff S₀ (F\T)).mp hz0 r hr
        simp [hn,hn0]
      · have hR : (S∩(F\T)).card=1 := by omega
        have hR0 : (S₀∩(F\T)).card=1 := by omega
        rw [hr] at hR hR0
        have hm := (Meta61151FiberStates.singleton_exactly_one S r).mp hR
        have hm0 := (Meta61151FiberStates.singleton_exactly_one S₀ r).mp hR0
        simp [hm,hm0]
    · intro u v huv
      obtain ⟨h0,hne,hR⟩ := huv
      have hres : (S∩(F\T)).card=1 := by omega
      rw [hR] at hres
      exact (Meta61151FiberStates.pair_exactly_one S u v hne).mp hres
  · rintro ⟨hfixed,hedge⟩
    by_cases h0 : (B∩F).card=0
    · have hr0 : (S₀∩(F\T)).card=1 := by omega
      have hchar := (Meta61151Binary.exactly_one_iff (fun _ : Unit => F\T)
        (fun _ => hdegree) S₀).mp (fun _ => hr0)
      have hr : (S∩(F\T)).card=1 := by
        apply ((Meta61151Binary.exactly_one_iff (fun _ : Unit => F\T)
          (fun _ => hdegree) S).mpr ?_) ()
        refine ⟨hchar.1,?_,?_⟩
        · intro _ r hr
          have hm0 := hchar.2.1 () r hr
          have he := hfixed r (Or.inr ⟨h0,hr⟩)
          simpa [hm0] using he
        · intro u v huv
          obtain ⟨hne,_,hpair⟩ := huv
          exact hedge u v ⟨h0,hne,hpair⟩
      omega
    · have h1 : (B∩F).card=1 := by omega
      have hz0 : (S₀∩(F\T)).card=0 := by omega
      have hz : (S∩(F\T)).card=0 := by
        apply (Meta61151ResidualChoices.zero_iff S (F\T)).mpr
        intro r hr
        have hn0 := (Meta61151ResidualChoices.zero_iff S₀ (F\T)).mp hz0 r hr
        have he := hfixed r (Or.inl ⟨h1,hr⟩)
        simpa [hn0] using he
      omega

theorem fixed_touches {α : Type*} [DecidableEq α] (F T B : Finset α) (r : α)
    (h : Fixed F T B r) : r∈F := by
  rcases h with ⟨_,hr⟩ | ⟨_,hr⟩
  · exact (Finset.mem_sdiff.mp hr).1
  · have hm : r∈F\T := by rw [hr]; simp
    exact (Finset.mem_sdiff.mp hm).1

theorem edge_touches {α : Type*} [DecidableEq α] (F T B : Finset α) (u v : α)
    (h : Edge F T B u v) : u∈F ∧ v∈F := by
  obtain ⟨_,_,hr⟩ := h
  have hu : u∈F\T := by rw [hr]; simp
  have hv : v∈F\T := by rw [hr]; simp
  exact ⟨(Finset.mem_sdiff.mp hu).1,(Finset.mem_sdiff.mp hv).1⟩

end Meta61151BranchFiber

namespace Meta61151Branch

def Pins {α β : Type*} [DecidableEq α] (F : β → Finset α) (T B : Finset α) (r : α) : Prop :=
  r∈T ∨ ∃ k, Meta61151BranchFiber.Fixed (F k) T B r
def Edges {α β : Type*} [DecidableEq α] (F : β → Finset α) (T B : Finset α) (u v : α) : Prop :=
  ∃ k, Meta61151BranchFiber.Edge (F k) T B u v
def Holds {α β : Type*} [DecidableEq α] (F : β → Finset α) (T B S : Finset α) : Prop :=
  S∩T=B ∧ ∀ k, (S∩F k).card=1

theorem marked_iff {α : Type*} [DecidableEq α] (S S₀ T : Finset α) :
    S∩T=S₀∩T ↔ ∀ r∈T, decide (r∈S)=decide (r∈S₀) := by
  constructor
  · intro h r hr
    have hh : r∈S ↔ r∈S₀ := by simpa [hr] using Finset.ext_iff.mp h r
    by_cases hs : r∈S <;> by_cases hs0 : r∈S₀ <;> simp_all
  · intro h
    ext r
    by_cases hr : r∈T
    · have hh := h r hr
      by_cases hs : r∈S <;> by_cases hs0 : r∈S₀ <;> simp_all
    · simp [hr]

theorem normalize {α β : Type*} [DecidableEq α] (F : β → Finset α)
    (T B S₀ S : Finset α) (hbase : Holds F T B S₀) (hdegree : ∀ k, (F k\T).card≤2) :
    Holds F T B S ↔
      (∀ r, Pins F T B r → decide (r∈S)=decide (r∈S₀)) ∧
      Meta61151Parity.Solves (Edges F T B) (fun r => decide (r∈S)) := by
  constructor
  · rintro ⟨hbranch,hgood⟩
    have hmarked := (marked_iff S S₀ T).mp (hbranch.trans hbase.1.symm)
    have hf (k : β) := (Meta61151BranchFiber.normalize (F k) T B S₀ S
      hbase.1 (hbase.2 k) hbranch (hdegree k)).mp (hgood k)
    constructor
    · intro r hr
      rcases hr with hr | ⟨k,hk⟩
      · exact hmarked r hr
      · exact (hf k).1 r hk
    · intro u v huv
      obtain ⟨k,hk⟩ := huv
      exact (hf k).2 u v hk
  · rintro ⟨hpin,hedge⟩
    have hbranch : S∩T=B := ((marked_iff S S₀ T).mpr (fun r hr => hpin r (Or.inl hr))).trans hbase.1
    refine ⟨hbranch,?_⟩
    intro k
    apply (Meta61151BranchFiber.normalize (F k) T B S₀ S
      hbase.1 (hbase.2 k) hbranch (hdegree k)).mpr
    exact ⟨fun r hr => hpin r (Or.inr ⟨k,hr⟩),fun u v huv => hedge u v ⟨k,huv⟩⟩

theorem pins_local {α β : Type*} [DecidableEq α] (F : β → Finset α) (T B : Finset α)
    (r : α) (h : Pins F T B r) : r∈T ∨ ∃ k, r∈F k := by
  rcases h with h | ⟨k,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨k,Meta61151BranchFiber.fixed_touches _ _ _ _ h⟩

theorem edges_local {α β : Type*} [DecidableEq α] (F : β → Finset α) (T B : Finset α)
    (u v : α) (h : Edges F T B u v) : ∃ k, u∈F k ∧ v∈F k := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,Meta61151BranchFiber.edge_touches _ _ _ _ _ h⟩

end Meta61151Branch

namespace Meta61151Transport

def Mapped {α κ : Type*} (R : α → α → Prop) (component : α → κ) (base : α → Bool)
    (c d : κ) (s : Bool) : Prop :=
  ∃ u v, R u v ∧ component u=c ∧ component v=d ∧ s=!(Bool.xor (base u) (base v))

def Pins {α κ : Type*} (P : Set α) (component : α → κ) (c : κ) : Prop :=
  ∃ u∈P, component u=c

theorem mapped_solves_iff {α κ : Type*} (R : α → α → Prop) (component : α → κ)
    (base : α → Bool) (e : κ → Bool) :
    Meta61151Signed.Solves (Mapped R component base) e ↔
      Meta61151Parity.Solves R (fun u => Bool.xor (base u) (e (component u))) := by
  constructor
  · intro h u v huv
    exact (Meta61151Signed.encoded_pair (base u) (base v) (e (component u)) (e (component v))).mpr
      (h (component u) (component v) (!(Bool.xor (base u) (base v))) ⟨u,v,huv,rfl,rfl,rfl⟩)
  · intro h c d s hs
    obtain ⟨u,v,hu,hc,hd,hs⟩ := hs
    subst c; subst d; subst s
    exact (Meta61151Signed.encoded_pair (base u) (base v) (e (component u)) (e (component v))).mp
      (h u v hu)

theorem xor_cancel (a u v : Bool) : Bool.xor a u=Bool.xor a v ↔ u=v := by
  cases a <;> cases u <;> cases v <;> decide

theorem mapped_pins_iff {α κ : Type*} (P : Set α) (component : α → κ)
    (base : α → Bool) (e e₀ : κ → Bool) :
    (∀ c, Pins P component c → e c=e₀ c) ↔
      ∀ u∈P, Bool.xor (base u) (e (component u))=Bool.xor (base u) (e₀ (component u)) := by
  constructor
  · intro h u hu
    rw [h (component u) ⟨u,hu,rfl⟩]
  · intro h c hc
    obtain ⟨u,hu,rfl⟩ := hc
    exact (xor_cancel _ _ _).mp (h u hu)

theorem branch_orientation_iff {α β κ : Type*} [DecidableEq α]
    (F : β → Finset α) (T B S₀ S : Finset α)
    (hbase : Meta61151Branch.Holds F T B S₀) (hdegree : ∀ j, (F j\T).card≤2)
    (component : α → κ) (base : α → Bool) (e e₀ : κ → Bool)
    (hS : ∀ u, decide (u∈S)=Bool.xor (base u) (e (component u)))
    (hS₀ : ∀ u, decide (u∈S₀)=Bool.xor (base u) (e₀ (component u))) :
    Meta61151Branch.Holds F T B S ↔
      (∀ c, Pins {u | Meta61151Branch.Pins F T B u} component c → e c=e₀ c) ∧
      Meta61151Signed.Solves (Mapped (Meta61151Branch.Edges F T B) component base) e := by
  rw [Meta61151Branch.normalize F T B S₀ S hbase hdegree]
  rw [mapped_pins_iff,mapped_solves_iff]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp,hr⟩
    constructor
    · intro u hu
      simpa only [hS u,hS₀ u] using hp u hu
    · intro u v huv
      simpa only [hS u,hS v] using hr u v huv
  · rintro ⟨hp,hr⟩
    constructor
    · intro u hu
      simpa only [hS u,hS₀ u] using hp u hu
    · intro u v huv
      simpa only [hS u,hS v] using hr u v huv

end Meta61151Transport

namespace Meta61151Restriction

theorem solves_iff {α : Type*} (R : α → α → Bool → Prop) (A : Set α)
    (hsupport : ∀ u v s, R u v s → u∈A ∧ v∈A) (x : α → Bool) :
    Meta61151Signed.Solves R x ↔
      Meta61151Signed.Solves (fun u v : A => R u.val v.val) (fun u : A => x u.val) := by
  constructor
  · intro h u v s hs
    exact h u.val v.val s hs
  · intro h u v s hs
    have ha := hsupport u v s hs
    exact h ⟨u,ha.1⟩ ⟨v,ha.2⟩ s hs

theorem pins_iff {α : Type*} (P A : Set α) (hsupport : P⊆A) (x y : α → Bool) :
    (∀ u∈P, x u=y u) ↔ ∀ u : A, u.val∈P → x u.val=y u.val := by
  constructor
  · intro h u hu; exact h u.val hu
  · intro h u hu; exact h ⟨u,hsupport hu⟩ hu

noncomputable def extend {α : Type*} (A : Set α) (inside : A → Bool) (outside : α → Bool) : α → Bool := by
  classical
  exact fun u => if hu : u∈A then inside ⟨u,hu⟩ else outside u

theorem extend_inside {α : Type*} (A : Set α) (inside : A → Bool) (outside : α → Bool) (u : A) :
    extend A inside outside u.val=inside u := by
  classical
  simp [extend,u.property]

theorem extend_outside {α : Type*} (A : Set α) (inside : A → Bool) (outside : α → Bool)
    (u : α) (hu : u∉A) : extend A inside outside u=outside u := by
  classical
  simp [extend,hu]

theorem mapped_support {α κ : Type*} (R : α → α → Prop) (component : α → κ)
    (base : α → Bool) (A : Set κ) (h : ∀ u v, R u v → component u∈A ∧ component v∈A) :
    ∀ c d s, Meta61151Transport.Mapped R component base c d s → c∈A ∧ d∈A := by
  rintro c d s ⟨u,v,hu,rfl,rfl,_⟩
  exact h u v hu

theorem pins_support {α κ : Type*} (P : Set α) (component : α → κ) (A : Set κ)
    (h : ∀ u∈P, component u∈A) : {c | Meta61151Transport.Pins P component c} ⊆ A := by
  rintro c ⟨u,hu,rfl⟩
  exact h u hu

end Meta61151Restriction

namespace Meta61151SignedNetwork
open PEqualNP.CircuitLowerBounds Meta61151Circuit Meta61151SignedIndexed

noncomputable def lists {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (wire : α → Bool → Nat) (f t : Nat) :=
  Meta61151PinnedTests.lists (index R) x wire (allowed R P) f t

noncomputable def gates {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (wire : α → Bool → Nat) (f t n : Nat) :=
  Meta61151Compile.gates (lists R P x wire f t) n t

theorem size_bound {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (wire : α → Bool → Nat) (f t n : Nat) :
    (gates R P x wire f t n).length≤10*Fintype.card α := by
  have h := Meta61151PinnedTests.gates_length (index R) x wire (allowed R P) f t n
  change (gates R P x wire f t n).length=2*Fintype.card α+8*count R at h
  have := count_le R
  omega

theorem valid {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (wire : α → Bool → Nat) (f t n : Nat) (hf : f<n) (ht : t<n)
    (hwire : ∀ u b, wire u b<n) : Valid n (gates R P x wire f t n) :=
  Meta61151Compile.gates_valid _ n t ht
    (Meta61151PinnedTests.bounded (index R) x wire (allowed R P) f t n hf ht hwire)

theorem all_tests_iff {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (wire : α → Bool → Nat) (f t : Nat) (w : List Bool)
    (hf : w.getD f false=false) (ht : w.getD t false=true) (e : Fin (count R) → Bool) :
    (∀ c, (lists R P x wire f t c (e c)).all (fun r => w.getD r false)=true) ↔
      (∀ c, allowed R P c (e c)=true) ∧
      ∀ u, w.getD (wire u (Bool.xor (x u) (e (index R u)))) false=true := by
  simp only [lists,Meta61151PinnedTests.semantics _ _ _ _ _ _ w hf ht]
  constructor
  · intro h
    exact ⟨fun c => (h c).1,fun u => (h (index R u)).2 u rfl⟩
  · rintro ⟨ha,hv⟩ c
    refine ⟨ha c,?_⟩
    intro u hu
    simpa only [hu] using hv u

noncomputable def output {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (wire : α → Bool → Nat) (f t n : Nat) :=
  Meta61151States.globalOut (count R) (n+Meta61151Compile.cost (lists R P x wire f t)) t

noncomputable def state {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (wire : α → Bool → Nat) (f t n : Nat) (u : α) (b : Bool) :=
  n+Meta61151Compile.cost (lists R P x wire f t)+
    (if Bool.xor (x u) b then 5 else 4)*count R+(index R u).val

theorem global_eval {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (hx : Meta61151Signed.Solves R x) (wire : α → Bool → Nat)
    (f t n : Nat) (hfb : f<n) (htb : t<n) (hwire : ∀ u b, wire u b<n)
    (w : List Bool) (hw : w.length=n) (hf : w.getD f false=false) (ht : w.getD t false=true) :
    (run (gates R P x wire f t n) w).getD (output R P x wire f t n) false=true ↔
      ∃ y, Good R P x (fun u b => w.getD (wire u b) false) y := by
  have hc := Meta61151Compile.global_eval (lists R P x wire f t) n t w hw htb ht
    (Meta61151PinnedTests.bounded (index R) x wire (allowed R P) f t n hfb htb hwire)
  change (run (gates R P x wire f t n) w).getD (output R P x wire f t n) false=true ↔ _ at hc
  rw [hc]
  have he : (∃ e : Fin (count R) → Bool, ∀ c,
      (lists R P x wire f t c (e c)).all (fun r => w.getD r false)=true) ↔
      ∃ e : Fin (count R) → Bool, (∀ c, allowed R P c (e c)=true) ∧
        ∀ u, w.getD (wire u (Bool.xor (x u) (e (index R u)))) false=true :=
    exists_congr (all_tests_iff R P x wire f t w hf ht)
  exact he.trans (Meta61151SignedIndexed.feasible_iff R P x hx (fun u b => w.getD (wire u b) false))

theorem state_eval {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (hx : Meta61151Signed.Solves R x) (wire : α → Bool → Nat)
    (f t n : Nat) (hfb : f<n) (htb : t<n) (hwire : ∀ u b, wire u b<n)
    (w : List Bool) (hw : w.length=n) (hf : w.getD f false=false) (ht : w.getD t false=true)
    (u : α) (b : Bool) :
    (run (gates R P x wire f t n) w).getD (state R P x wire f t n u b) false=true ↔
      ∃ y, Good R P x (fun v e => w.getD (wire v e) false) y ∧ y u=b := by
  have hc := Meta61151Compile.state_eval (lists R P x wire f t) n t w hw htb ht
    (Meta61151PinnedTests.bounded (index R) x wire (allowed R P) f t n hfb htb hwire)
    (index R u) (Bool.xor (x u) b)
  change (run (gates R P x wire f t n) w).getD (state R P x wire f t n u b) false=true ↔ _ at hc
  rw [hc]
  apply Iff.trans ?_ (Meta61151SignedIndexed.state_iff R P x hx _ u b)
  apply exists_congr
  intro e
  exact and_congr_left (fun _ => all_tests_iff R P x wire f t w hf ht e)

theorem output_bound {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (wire : α → Bool → Nat) (f t n : Nat) (ht : t<n) :
    output R P x wire f t n<n+(gates R P x wire f t n).length := by
  have h := Meta61151States.global_bound
    (Meta61151Compile.testWire (lists R P x wire f t) n t)
    (n+Meta61151Compile.cost (lists R P x wire f t)) t (by omega)
  rw [Meta61151States.gates_length] at h
  simp only [output,gates,Meta61151Compile.gates_length]
  omega

theorem state_bound {α : Type*} [Fintype α] (R : α → α → Bool → Prop) (P : Set α)
    (x : α → Bool) (wire : α → Bool → Nat) (f t n : Nat) (u : α) (b : Bool) :
    state R P x wire f t n u b<n+(gates R P x wire f t n).length := by
  have h := Meta61151States.state_output_bound
    (Meta61151Compile.testWire (lists R P x wire f t) n t)
    (n+Meta61151Compile.cost (lists R P x wire f t)) t (index R u) (Bool.xor (x u) b)
  rw [Meta61151States.gates_length] at h
  simp only [state,gates,Meta61151Compile.gates_length]
  omega

end Meta61151SignedNetwork

namespace Meta61151Blocks
open PEqualNP.CircuitLowerBounds Meta61151Circuit

structure Block (q : Nat) where
  gates : Nat → List Gate
  out : Nat → Fin q → Nat

def stepGates {q : Nat} (b : Block q) (n : Nat) (acc : Fin q → Nat) : List Gate :=
  b.gates n ++ Meta61151Or.orBatch (List.ofFn (fun i => (acc i,b.out n i)))
def next {q : Nat} (b : Block q) (n : Nat) : Nat := n+(b.gates n).length+q
def stepOut {q : Nat} (b : Block q) (n : Nat) (i : Fin q) : Nat := n+(b.gates n).length+i.val

theorem step_length {q : Nat} (b : Block q) (n : Nat) (acc : Fin q → Nat) :
    (stepGates b n acc).length=(b.gates n).length+q := by
  simp [stepGates,Meta61151Or.batch_length]

theorem step_out_bound {q : Nat} (b : Block q) (n : Nat) (i : Fin q) : stepOut b n i<next b n := by
  have := i.isLt
  dsimp [stepOut,next]
  omega

theorem step_valid {q : Nat} (b : Block q) (n : Nat) (acc : Fin q → Nat)
    (hg : Valid n (b.gates n)) (ho : ∀ i, b.out n i<n+(b.gates n).length)
    (ha : ∀ i, acc i<n) : Valid n (stepGates b n acc) := by
  apply valid_append hg
  apply Meta61151Or.batch_valid
  simp only [List.forall_mem_ofFn_iff]
  intro i
  exact ⟨by have := ha i; omega,ho i⟩

theorem step_eval {q : Nat} (b : Block q) (n : Nat) (acc : Fin q → Nat)
    (w : List Bool) (hw : w.length=n) (ho : ∀ i, b.out n i<n+(b.gates n).length)
    (ha : ∀ i, acc i<n) (i : Fin q) :
    (run (stepGates b n acc) w).getD (stepOut b n i) false =
      (w.getD (acc i) false || (run (b.gates n) w).getD (b.out n i) false) := by
  let w1 := run (b.gates n) w
  have hl : w1.length=n+(b.gates n).length := by simp [w1,run_length,hw]
  have h := or_indexed_eval (fun i => (acc i,b.out n i)) w1 (fun i => by
    rw [hl]
    exact ⟨by have := ha i; omega,ho i⟩) i
  have hold : w1.getD (acc i) false=w.getD (acc i) false := run_old _ _ _ (by rw [hw]; exact ha i)
  rw [hl,hold] at h
  simpa only [stepGates,stepOut,run_append,w1] using h

def foldGates {q : Nat} : List (Block q) → Nat → (Fin q → Nat) → List Gate
  | [],_,_ => []
  | b::bs,n,acc => stepGates b n acc ++ foldGates bs (next b n) (stepOut b n)

def foldOut {q : Nat} : List (Block q) → Nat → (Fin q → Nat) → Fin q → Nat
  | [],_,acc => acc
  | b::bs,n,_ => foldOut bs (next b n) (stepOut b n)

theorem fold_out_bound {q : Nat} (bs : List (Block q)) (n : Nat) (acc : Fin q → Nat)
    (ha : ∀ i, acc i<n) : ∀ i, foldOut bs n acc i<n+(foldGates bs n acc).length := by
  induction bs generalizing n acc with
  | nil => simpa [foldGates,foldOut] using ha
  | cons b bs ih =>
    intro i
    have h := ih (next b n) (stepOut b n) (step_out_bound b n) i
    simpa [foldOut,foldGates,step_length,next,Nat.add_assoc] using h

theorem fold_length_le {q : Nat} (bs : List (Block q)) (start bound n : Nat)
    (acc : Fin q → Nat) (hn : start ≤ n)
    (hb : ∀ b∈bs, ∀ m, start ≤ m → (b.gates m).length ≤ bound) :
    (foldGates bs n acc).length ≤ (bound+q)*bs.length := by
  induction bs generalizing n acc with
  | nil => simp [foldGates]
  | cons b bs ih =>
    have hfirst := hb b (by simp) n hn
    have htail := ih (next b n) (stepOut b n) (by dsimp [next]; omega)
      (fun b' hb' m hm => hb b' (by simp [hb']) m hm)
    simp only [foldGates,List.length_append,step_length,List.length_cons]
    rw [Nat.mul_add,Nat.mul_one]
    omega

end Meta61151Blocks

namespace Meta61151Blocks
open PEqualNP.CircuitLowerBounds Meta61151Circuit

theorem fold_valid {q : Nat} (bs : List (Block q)) (start n : Nat) (acc : Fin q → Nat)
    (hn : start ≤ n) (ha : ∀ i, acc i < n)
    (hg : ∀ b∈bs, ∀ m, start ≤ m → Valid m (b.gates m))
    (ho : ∀ b∈bs, ∀ m, start ≤ m → ∀ i, b.out m i < m+(b.gates m).length) :
    Valid n (foldGates bs n acc) := by
  induction bs generalizing n acc with
  | nil => exact .nil n
  | cons b bs ih =>
    apply valid_append (step_valid b n acc (hg b (by simp) n hn) (ho b (by simp) n hn) ha)
    have h := ih (next b n) (stepOut b n) (by dsimp [next]; omega) (step_out_bound b n)
      (fun b' hb' m hm => hg b' (by simp [hb']) m hm)
      (fun b' hb' m hm => ho b' (by simp [hb']) m hm)
    simpa only [step_length,next,Nat.add_assoc] using h

def Prefix (start : Nat) (x w : List Bool) : Prop :=
  ∀ r, r < start → w.getD r false=x.getD r false

theorem prefix_run (start : Nat) (x w : List Bool) (gs : List Gate)
    (hl : start ≤ w.length) (h : Prefix start x w) : Prefix start x (run gs w) := by
  intro r hr
  rw [run_old _ _ _ (by omega)]
  exact h r hr

theorem fold_eval {q : Nat} (bs : List (Block q)) (start n : Nat) (acc : Fin q → Nat)
    (x w : List Bool) (hw : w.length=n) (hn : start ≤ n) (ha : ∀ i, acc i < n)
    (hpre : Prefix start x w) (value : Block q → Fin q → Bool)
    (ho : ∀ b∈bs, ∀ m, start ≤ m → ∀ i, b.out m i < m+(b.gates m).length)
    (he : ∀ b∈bs, ∀ m, start ≤ m → ∀ v : List Bool, v.length=m → Prefix start x v →
      ∀ i, (run (b.gates m) v).getD (b.out m i) false=value b i) :
    ∀ i, (run (foldGates bs n acc) w).getD (foldOut bs n acc i) false =
      (w.getD (acc i) false || bs.any (fun b => value b i)) := by
  induction bs generalizing n acc w with
  | nil => intro i; simp [foldGates,foldOut,run]
  | cons b bs ih =>
    intro i
    let w1 := run (stepGates b n acc) w
    have hw1 : w1.length=next b n := by simp [w1,run_length,step_length,hw,next,Nat.add_assoc]
    have hn1 : start ≤ next b n := by dsimp [next]; omega
    have hpre1 : Prefix start x w1 := prefix_run start x w _ (by omega) hpre
    have htail := ih (next b n) (stepOut b n) w1 hw1 hn1 (step_out_bound b n) hpre1
      (fun b' hb' m hm => ho b' (by simp [hb']) m hm)
      (fun b' hb' m hm v hv hp => he b' (by simp [hb']) m hm v hv hp) i
    have hstep := step_eval b n acc w hw (ho b (by simp) n hn) ha i
    rw [he b (by simp) n hn w hw hpre i] at hstep
    simp only [foldGates,foldOut,run_append]
    rw [htail,hstep]
    simp only [List.any_cons,Bool.or_assoc]

end Meta61151Blocks

namespace Meta61151Blocks
open PEqualNP.CircuitLowerBounds Meta61151Circuit

theorem fold_false_iff {q : Nat} (bs : List (Block q)) (start f : Nat) (x : List Bool)
    (hx : x.length=start) (hf : f < start) (hfalse : x.getD f false=false)
    (value : Block q → Fin q → Bool)
    (ho : ∀ b∈bs, ∀ m, start ≤ m → ∀ i, b.out m i < m+(b.gates m).length)
    (he : ∀ b∈bs, ∀ m, start ≤ m → ∀ v : List Bool, v.length=m → Prefix start x v →
      ∀ i, (run (b.gates m) v).getD (b.out m i) false=value b i) (i : Fin q) :
    (run (foldGates bs start (fun _ => f)) x).getD (foldOut bs start (fun _ => f) i) false=true ↔
      ∃ b∈bs, value b i=true := by
  have h := fold_eval bs start start (fun _ => f) x x hx (by omega) (fun _ => hf)
    (fun _ _ => rfl) value ho he i
  rw [h,hfalse,Bool.false_or,List.any_eq_true]

theorem final_budget (m n k a c b d size : Nat)
    (hk : k ≤ m+1) (ha : a ≤ 3*c) (hb : b ≤ 2^d)
    (hs : size ≤ 2*(m+3*n)+14*k+1+(12*a+1)*b) :
    size ≤ 64*(m+3*n+1+(c+1)*2^d) := by
  have hbase : 2*(m+3*n)+14*k+1 ≤ 64*(m+3*n+1) := by omega
  have hunit : 12*a+1 ≤ 64*(c+1) := by omega
  have hbranch := Nat.mul_le_mul hunit hb
  calc
    size ≤ 2*(m+3*n)+14*k+1+(12*a+1)*b := hs
    _ ≤ 64*(m+3*n+1)+(64*(c+1))*2^d := Nat.add_le_add hbase hbranch
    _ = 64*(m+3*n+1+(c+1)*2^d) := by ring

end Meta61151Blocks

namespace Meta61151ProblemBlock
open Meta61151Circuit Meta61151Blocks

structure Problem (α : Type*) where
  edge : α → α → Bool → Prop
  pins : Set α
  target : α → Bool

def Structural {α : Type*} (p : Problem α) (y : α → Bool) : Prop :=
  Meta61151Signed.Solves p.edge y ∧ ∀ u∈p.pins, y u=p.target u

def Query {α : Type*} (q : Option (α × Bool)) (y : α → Bool) : Prop :=
  match q with
  | none => True
  | some (u,b) => y u=b

def Answer {α : Type*} (p : Problem α) (w : α → Bool → Bool)
    (q : Option (α × Bool)) : Prop :=
  ∃ y, Structural p y ∧ (∀ u, w u (y u)=true) ∧ Query q y

noncomputable def block {α : Type*} [Fintype α] {q : Nat} (p : Problem α)
    (wire : α → Bool → Nat) (f t : Nat) (query : Fin q → Option (α × Bool)) : Block q := by
  classical
  exact if h : ∃ y, Structural p y then
    { gates := Meta61151SignedNetwork.gates p.edge p.pins h.choose wire f t
      out := fun n i => match query i with
        | none => Meta61151SignedNetwork.output p.edge p.pins h.choose wire f t n
        | some (u,b) => Meta61151SignedNetwork.state p.edge p.pins h.choose wire f t n u b }
    else { gates := fun _ => [], out := fun _ _ => f }

theorem size_bound {α : Type*} [Fintype α] {q : Nat} (p : Problem α)
    (wire : α → Bool → Nat) (f t n : Nat) (query : Fin q → Option (α × Bool)) :
    ((block p wire f t query).gates n).length ≤ 10*Fintype.card α := by
  classical
  unfold block
  split
  · exact Meta61151SignedNetwork.size_bound _ _ _ _ _ _ _
  · simp

theorem valid {α : Type*} [Fintype α] {q : Nat} (p : Problem α)
    (wire : α → Bool → Nat) (f t n : Nat) (query : Fin q → Option (α × Bool))
    (hf : f < n) (ht : t < n) (hw : ∀ u b, wire u b < n) :
    Valid n ((block p wire f t query).gates n) := by
  classical
  unfold block
  split
  · exact Meta61151SignedNetwork.valid _ _ _ _ _ _ _ hf ht hw
  · exact .nil n

theorem out_bound {α : Type*} [Fintype α] {q : Nat} (p : Problem α)
    (wire : α → Bool → Nat) (f t n : Nat) (query : Fin q → Option (α × Bool))
    (hf : f < n) (ht : t < n) (i : Fin q) :
    (block p wire f t query).out n i < n+((block p wire f t query).gates n).length := by
  classical
  unfold block
  split
  next h =>
    cases hq : query i with
    | none => simpa only [hq] using
        Meta61151SignedNetwork.output_bound p.edge p.pins h.choose wire f t n ht
    | some z => simpa only [hq] using
        Meta61151SignedNetwork.state_bound p.edge p.pins h.choose wire f t n z.1 z.2
  · exact hf

theorem good_iff {α : Type*} (p : Problem α) (x : α → Bool) (hx : Structural p x)
    (w : α → Bool → Bool) (y : α → Bool) :
    Meta61151SignedIndexed.Good p.edge p.pins x w y ↔
      Structural p y ∧ ∀ u, w u (y u)=true := by
  constructor
  · rintro ⟨hs,hp,hw⟩
    exact ⟨⟨hs,fun u hu => (hp u hu).trans (hx.2 u hu)⟩,hw⟩
  · rintro ⟨⟨hs,hp⟩,hw⟩
    exact ⟨hs,fun u hu => (hp u hu).trans (hx.2 u hu).symm,hw⟩

theorem eval {α : Type*} [Fintype α] {q : Nat} (p : Problem α)
    (wire : α → Bool → Nat) (f t n : Nat) (query : Fin q → Option (α × Bool))
    (hfb : f < n) (htb : t < n) (hwire : ∀ u b, wire u b < n)
    (w : List Bool) (hw : w.length=n) (hf : w.getD f false=false)
    (ht : w.getD t false=true) (i : Fin q) :
    (run ((block p wire f t query).gates n) w).getD ((block p wire f t query).out n i) false=true ↔
      Answer p (fun u b => w.getD (wire u b) false) (query i) := by
  classical
  unfold block
  split
  next h =>
    have hx := h.choose_spec
    cases hq : query i with
    | none =>
      have he := Meta61151SignedNetwork.global_eval p.edge p.pins h.choose hx.1 wire
        f t n hfb htb hwire w hw hf ht
      simp only [hq]
      rw [he]
      simp only [Answer,Query,and_true,good_iff p h.choose hx]
    | some z =>
      have he := Meta61151SignedNetwork.state_eval p.edge p.pins h.choose hx.1 wire
        f t n hfb htb hwire w hw hf ht z.1 z.2
      simp only [hq]
      rw [he]
      simp only [Answer,Query,good_iff p h.choose hx,and_assoc]
  next h =>
    simp only [run,List.foldl_nil,hf,Bool.false_eq_true,false_iff,Answer]
    rintro ⟨y,hy,_,_⟩
    exact h ⟨y,hy⟩

end Meta61151ProblemBlock

namespace Meta61151ProblemBlock
open PEqualNP.CircuitLowerBounds Meta61151Circuit Meta61151Blocks

theorem bool_ext (a b : Bool) (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

theorem eval_prefix {α : Type*} [Fintype α] {q : Nat} (p : Problem α)
    (wire : α → Bool → Nat) (f t start n : Nat) (query : Fin q → Option (α × Bool))
    (hfb : f < start) (htb : t < start) (hwire : ∀ u b, wire u b < start)
    (x w : List Bool) (hx : x.length=start) (hw : w.length=n) (hn : start ≤ n)
    (hp : Prefix start x w) (hf : x.getD f false=false) (ht : x.getD t false=true)
    (i : Fin q) :
    (run ((block p wire f t query).gates n) w).getD ((block p wire f t query).out n i) false =
    (run ((block p wire f t query).gates start) x).getD ((block p wire f t query).out start i) false := by
  apply bool_ext
  rw [eval p wire f t n query (by omega) (by omega) (fun u b => by have := hwire u b; omega)
    w hw ((hp f hfb).trans hf) ((hp t htb).trans ht) i]
  rw [eval p wire f t start query hfb htb hwire x hx hf ht i]
  have he : (fun u b => w.getD (wire u b) false)=(fun u b => x.getD (wire u b) false) := by
    funext u b
    exact hp _ (hwire u b)
  rw [he]

theorem finite_union {α : Type*} [Fintype α] {q : Nat} (ps : List (Problem α))
    (wire : α → Bool → Nat) (f t start : Nat) (query : Fin q → Option (α × Bool))
    (hf : f < start) (ht : t < start) (hwire : ∀ u b, wire u b < start) :
    ∃ (gs : List Gate) (out : Fin q → Nat),
      Valid start gs ∧ gs.length ≤ (10*Fintype.card α+q)*ps.length ∧
      (∀ i, out i < start+gs.length) ∧
      ∀ x : List Bool, x.length=start → x.getD f false=false → x.getD t false=true →
        ∀ i, (run gs x).getD (out i) false=true ↔
          ∃ p∈ps, Answer p (fun u b => x.getD (wire u b) false) (query i) := by
  classical
  let bs := ps.map (fun p => block p wire f t query)
  have hb : ∀ b∈bs, ∃ p∈ps, b=block p wire f t query := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact ⟨p,hp,rfl⟩
  have ho : ∀ b∈bs, ∀ n, start ≤ n → ∀ i, b.out n i < n+(b.gates n).length := by
    intro b hb' n hn i
    obtain ⟨p,_,rfl⟩ := hb b hb'
    exact out_bound p wire f t n query (by omega) (by omega) i
  refine ⟨foldGates bs start (fun _ => f),foldOut bs start (fun _ => f),?_,?_,?_,?_⟩
  · apply fold_valid bs start start _ (by omega) (fun _ => hf) ?_ ho
    intro b hb' n hn
    obtain ⟨p,_,rfl⟩ := hb b hb'
    exact valid p wire f t n query (by omega) (by omega) (fun u e => by have := hwire u e; omega)
  · have h := fold_length_le bs start (10*Fintype.card α) start (fun _ => f) (by omega) (by
      intro b hb' n _
      obtain ⟨p,_,rfl⟩ := hb b hb'
      exact size_bound p wire f t n query)
    simpa only [bs,List.length_map] using h
  · exact fold_out_bound bs start _ (fun _ => hf)
  · intro x hx hfalse htrue i
    let value := fun (b : Block q) (i : Fin q) => (run (b.gates start) x).getD (b.out start i) false
    have he : ∀ b∈bs, ∀ n, start ≤ n → ∀ v : List Bool, v.length=n → Prefix start x v →
        ∀ j, (run (b.gates n) v).getD (b.out n j) false=value b j := by
      intro b hb' n hn v hv hp j
      obtain ⟨p,_,rfl⟩ := hb b hb'
      exact eval_prefix p wire f t start n query hf ht hwire x v hx hv hn hp hfalse htrue j
    rw [fold_false_iff bs start f x hx hf hfalse value ho he i]
    constructor
    · rintro ⟨b,hb',hv⟩
      obtain ⟨p,hp,rfl⟩ := hb b hb'
      exact ⟨p,hp,(eval p wire f t start query hf ht hwire x hx hfalse htrue i).mp hv⟩
    · rintro ⟨p,hp,ha⟩
      refine ⟨block p wire f t query,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
      exact (eval p wire f t start query hf ht hwire x hx hfalse htrue i).mpr ha

end Meta61151ProblemBlock

namespace Meta61151Product

noncomputable def glue {α : Type*} (A : Set α) (u : A → Bool) (v : {a : α // a∉A} → Bool) : α → Bool := by
  classical
  exact fun a => if h : a∈A then u ⟨a,h⟩ else v ⟨a,h⟩

theorem glue_inside {α : Type*} (A : Set α) (u : A → Bool) (v : {a : α // a∉A} → Bool) (a : A) :
    glue A u v a.val=u a := by
  classical
  simp [glue,a.property]

theorem glue_outside {α : Type*} (A : Set α) (u : A → Bool) (v : {a : α // a∉A} → Bool) (a : {a : α // a∉A}) :
    glue A u v a.val=v a := by
  classical
  simp [glue,a.property]

def Good {α : Type*} (A : Set α) (P : (A → Bool) → Prop) (Q : ({a : α // a∉A} → Bool) → Prop)
    (y : α → Bool) : Prop := P (fun a => y a.val) ∧ Q (fun a => y a.val)

theorem global_iff {α : Type*} (A : Set α) (P : (A → Bool) → Prop) (Q : ({a : α // a∉A} → Bool) → Prop) :
    ((∃ u, P u) ∧ ∃ v, Q v) ↔ ∃ y, Good A P Q y := by
  constructor
  · rintro ⟨⟨u,hu⟩,v,hv⟩
    refine ⟨glue A u v,?_,?_⟩
    · simpa only [glue_inside] using hu
    · simpa only [glue_outside] using hv
  · rintro ⟨y,hy⟩
    exact ⟨⟨_,hy.1⟩,⟨_,hy.2⟩⟩

theorem state_inside_iff {α : Type*} (A : Set α) (P : (A → Bool) → Prop)
    (Q : ({a : α // a∉A} → Bool) → Prop) (a : A) (b : Bool) :
    ((∃ u, P u ∧ u a=b) ∧ ∃ v, Q v) ↔ ∃ y, Good A P Q y ∧ y a.val=b := by
  constructor
  · rintro ⟨⟨u,hu,ha⟩,v,hv⟩
    refine ⟨glue A u v,⟨?_,?_⟩,?_⟩
    · simpa only [glue_inside] using hu
    · simpa only [glue_outside] using hv
    · simpa only [glue_inside] using ha
  · rintro ⟨y,hy,ha⟩
    exact ⟨⟨_,hy.1,ha⟩,⟨_,hy.2⟩⟩

theorem state_outside_iff {α : Type*} (A : Set α) (P : (A → Bool) → Prop)
    (Q : ({a : α // a∉A} → Bool) → Prop) (a : {a : α // a∉A}) (b : Bool) :
    ((∃ u, P u) ∧ ∃ v, Q v ∧ v a=b) ↔ ∃ y, Good A P Q y ∧ y a.val=b := by
  constructor
  · rintro ⟨⟨u,hu⟩,v,hv,ha⟩
    refine ⟨glue A u v,⟨?_,?_⟩,?_⟩
    · simpa only [glue_inside] using hu
    · simpa only [glue_outside] using hv
    · simpa only [glue_outside] using ha
  · rintro ⟨y,hy,ha⟩
    exact ⟨⟨_,hy.1⟩,⟨_,hy.2,ha⟩⟩

open PEqualNP.CircuitLowerBounds Meta61151Circuit

theorem and_outputs {q : Nat} (left right : Fin q → Nat) (n : Nat)
    (hl : ∀ i, left i < n) (hr : ∀ i, right i < n) :
    ∃ (gs : List Gate) (out : Fin q → Nat),
      Valid n gs ∧ gs.length=q ∧ (∀ i, out i < n+gs.length) ∧
      ∀ w : List Bool, w.length=n → ∀ i,
        (run gs w).getD (out i) false=(w.getD (left i) false && w.getD (right i) false) := by
  refine ⟨andBatch (List.ofFn (fun i => (left i,right i))),fun i => n+i.val,?_,?_,?_,?_⟩
  · apply batch_valid
    simp only [List.forall_mem_ofFn_iff]
    exact fun i => ⟨hl i,hr i⟩
  · simp [batch_length]
  · intro i
    simp only [batch_length,List.length_ofFn]
    have := i.isLt
    omega
  · intro w hw i
    have h := and_indexed_eval (fun i => (left i,right i)) w (fun i => by
      rw [hw]
      exact ⟨hl i,hr i⟩) i
    simpa only [hw] using h

end Meta61151Product

namespace Meta61151CubicModel
open Meta61151ProblemBlock

variable {α β κ : Type*} [Fintype α] [DecidableEq α]

def selection (S : Finset α) (comp : α → κ) (e : κ → Bool) : Finset α :=
  Meta61151Orientation.selected S (fun u => e (comp u))

def Branch (F : β → Finset α) (T B S : Finset α) (comp : α → κ) (e : κ → Bool) : Prop :=
  Meta61151Branch.Holds F T B (selection S comp e)

def relation (F : β → Finset α) (T B S : Finset α) (comp : α → κ) : κ → κ → Bool → Prop :=
  Meta61151Transport.Mapped (Meta61151Branch.Edges F T B) comp (fun u => decide (u∈S))

def pins (F : β → Finset α) (T B : Finset α) (comp : α → κ) : Set κ :=
  {c | Meta61151Transport.Pins {u | Meta61151Branch.Pins F T B u} comp c}

def problem (F : β → Finset α) (T B S : Finset α) (comp : α → κ)
    (A : Set κ) (e₀ : κ → Bool) : Problem A where
  edge := fun c d => relation F T B S comp c.val d.val
  pins := {c | c.val∈pins F T B comp}
  target := fun c => e₀ c.val

theorem pins_support (F : β → Finset α) (T B : Finset α) (comp : α → κ) (A : Set κ)
    (hT : ∀ u∈T, comp u∈A) (hF : ∀ j u, u∈F j → comp u∈A) :
    pins F T B comp ⊆ A := by
  rintro c ⟨u,hu,rfl⟩
  rcases Meta61151Branch.pins_local F T B u hu with hu | ⟨j,hj⟩
  · exact hT u hu
  · exact hF j u hj

theorem relation_support (F : β → Finset α) (T B S : Finset α) (comp : α → κ) (A : Set κ)
    (hF : ∀ j u, u∈F j → comp u∈A) :
    ∀ c d s, relation F T B S comp c d s → c∈A ∧ d∈A := by
  rintro c d s ⟨u,v,hu,rfl,rfl,_⟩
  obtain ⟨j,hj,hk⟩ := Meta61151Branch.edges_local F T B u v hu
  exact ⟨hF j u hj,hF j v hk⟩

theorem restricted_iff (F : β → Finset α) (T B S : Finset α) (comp : α → κ)
    (A : Set κ) (e₀ e : κ → Bool) (hbase : Branch F T B S comp e₀)
    (hdegree : ∀ j, (F j\T).card ≤ 2)
    (hT : ∀ u∈T, comp u∈A) (hF : ∀ j u, u∈F j → comp u∈A) :
    Branch F T B S comp e ↔ Structural (problem F T B S comp A e₀) (fun c => e c.val) := by
  have h := Meta61151Transport.branch_orientation_iff F T B
    (selection S comp e₀) (selection S comp e) hbase hdegree comp (fun u => decide (u∈S)) e e₀
    (Meta61151Orientation.selected_bit S (fun u => e (comp u)))
    (Meta61151Orientation.selected_bit S (fun u => e₀ (comp u)))
  have hp := Meta61151Restriction.pins_iff (pins F T B comp) A (pins_support F T B comp A hT hF) e e₀
  have hr := Meta61151Restriction.solves_iff (relation F T B S comp) A
    (relation_support F T B S comp A hF) e
  change Branch F T B S comp e ↔
    (∀ c∈pins F T B comp, e c=e₀ c) ∧ Meta61151Signed.Solves (relation F T B S comp) e at h
  exact h.trans ((and_congr hp hr).trans and_comm)

theorem extended_iff (F : β → Finset α) (T B S : Finset α) (comp : α → κ)
    (A : Set κ) (e₀ : κ → Bool) (hbase : Branch F T B S comp e₀)
    (hdegree : ∀ j, (F j\T).card ≤ 2)
    (hT : ∀ u∈T, comp u∈A) (hF : ∀ j u, u∈F j → comp u∈A)
    (e : A → Bool) (outside : κ → Bool) :
    Branch F T B S comp (Meta61151Restriction.extend A e outside) ↔
      Structural (problem F T B S comp A e₀) e := by
  have h := restricted_iff F T B S comp A e₀
    (Meta61151Restriction.extend A e outside) hbase hdegree hT hF
  simpa only [Meta61151Restriction.extend_inside] using h

end Meta61151CubicModel

namespace Meta61151CubicModel
open Meta61151ProblemBlock

variable {α β κ : Type*} [Fintype α] [DecidableEq α]

noncomputable def eligible (F : β → Finset α) (T S : Finset α) (comp : α → κ) : Finset (Finset α) := by
  classical
  exact T.powerset.filter (fun B => ∃ e, Branch F T B S comp e)

noncomputable def witness (F : β → Finset α) (T S : Finset α) (comp : α → κ)
    (B : {B // B∈eligible F T S comp}) : κ → Bool := by
  classical
  exact (Finset.mem_filter.mp B.property).2.choose

theorem witness_branch (F : β → Finset α) (T S : Finset α) (comp : α → κ)
    (B : {B // B∈eligible F T S comp}) : Branch F T B.val S comp (witness F T S comp B) := by
  classical
  exact (Finset.mem_filter.mp B.property).2.choose_spec

noncomputable def family (F : β → Finset α) (T S : Finset α) (comp : α → κ)
    (A : Set κ) : List (Problem A) :=
  (eligible F T S comp).attach.toList.map (fun B => problem F T B.val S comp A (witness F T S comp B))

theorem family_length (F : β → Finset α) (T S D : Finset α) (comp : α → κ)
    (A : Set κ) (hT : T⊆D) : (family F T S comp A).length ≤ 2^D.card := by
  classical
  calc
    (family F T S comp A).length = (eligible F T S comp).card := by simp [family]
    _ ≤ T.powerset.card := Finset.card_filter_le _ _
    _ = 2^T.card := Finset.card_powerset T
    _ ≤ 2^D.card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hT)

theorem family_mem (F : β → Finset α) (T S : Finset α) (comp : α → κ)
    (A : Set κ) (p : Problem A) :
    p∈family F T S comp A ↔ ∃ B : {B // B∈eligible F T S comp},
      p=problem F T B.val S comp A (witness F T S comp B) := by
  classical
  constructor
  · intro h
    obtain ⟨B,_,hB⟩ := List.mem_map.mp h
    exact ⟨B,hB.symm⟩
  · rintro ⟨B,rfl⟩
    apply List.mem_map.mpr
    exact ⟨B,by simp,rfl⟩

theorem family_answer (F : β → Finset α) (T S : Finset α) (comp : α → κ)
    (A : Set κ) (hdegree : ∀ j, (F j\T).card ≤ 2)
    (hT : ∀ u∈T, comp u∈A) (hF : ∀ j u, u∈F j → comp u∈A)
    (w : A → Bool → Bool) (q : Option (A × Bool)) :
    (∃ p∈family F T S comp A, Answer p w q) ↔
      ∃ e : κ → Bool, (∀ j, (selection S comp e∩F j).card=1) ∧
        (∀ c : A, w c (e c.val)=true) ∧ Query q (fun c : A => e c.val) := by
  classical
  constructor
  · rintro ⟨p,hp,y,hy,hw,hq⟩
    obtain ⟨B,rfl⟩ := (family_mem F T S comp A p).mp hp
    let e := Meta61151Restriction.extend A y (fun _ => false)
    have hb : Branch F T B.val S comp e := (extended_iff F T B.val S comp A
      (witness F T S comp B) (witness_branch F T S comp B) hdegree hT hF y (fun _ => false)).mpr hy
    refine ⟨e,hb.2,?_,?_⟩
    · simpa only [e,Meta61151Restriction.extend_inside] using hw
    · simpa only [e,Meta61151Restriction.extend_inside] using hq
  · rintro ⟨e,he,hw,hq⟩
    let B := selection S comp e∩T
    have hb : Branch F T B S comp e := ⟨rfl,he⟩
    have hB : B∈eligible F T S comp := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,⟨e,hb⟩⟩
    let tag : {B // B∈eligible F T S comp} := ⟨B,hB⟩
    let p := problem F T B S comp A (witness F T S comp tag)
    refine ⟨p,(family_mem F T S comp A p).mpr ⟨tag,rfl⟩,fun c => e c.val,?_,hw,hq⟩
    exact (restricted_iff F T B S comp A (witness F T S comp tag) e
      (witness_branch F T S comp tag) hdegree hT hF).mp hb

end Meta61151CubicModel

namespace Meta61151Inputs

theorem uniform_length {α : Type*} {n : Nat} (f : Fin n → List α) (k : Nat)
    (h : ∀ i, (f i).length=k) : (List.ofFn f).flatten.length=k*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h]
    rw [ih (fun i => f i.succ) (fun i => h i.succ)]
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem uniform_get {α : Type*} {n : Nat} (f : Fin n → List α) (k : Nat)
    (h : ∀ i, (f i).length=k) (i : Fin n) (j : Nat) (hj : j < k) (d : α) :
    (List.ofFn f).flatten.getD (k*i.val+j) d=(f i).getD j d := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add]
      exact List.getD_append _ _ _ _ (by rw [h]; exact hj)
    · rw [List.getD_append_right _ _ _ _ (by rw [h]; simp only [Fin.val_succ,Nat.mul_add,Nat.mul_one]; omega)]
      rw [h]
      have he : k*i.succ.val+j-k=k*i.val+j := by simp [Fin.val_succ,Nat.mul_add]; omega
      rw [he]
      exact ih (fun i => f i.succ) (fun i => h i.succ) i

def offset (b : Bool) : Nat := if b then 1 else 0
def pairs {n : Nat} (f : Fin n → Bool → Bool) : List Bool :=
  (List.ofFn (fun i => [f i false,f i true])).flatten
def ports {n : Nat} (x : Fin 3 → Fin n → Bool → Bool) : List Bool :=
  (List.ofFn (fun i => pairs (x i))).flatten
def bits {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool) : List Bool :=
  (pairs a ++ ports x) ++ [false,true]

theorem pairs_length {n : Nat} (f : Fin n → Bool → Bool) : (pairs f).length=2*n :=
  uniform_length _ 2 (by simp)

theorem pairs_get {n : Nat} (f : Fin n → Bool → Bool) (i : Fin n) (b : Bool) :
    (pairs f).getD (2*i.val+offset b) false=f i b := by
  rw [pairs,uniform_get _ 2 (by simp) i (offset b) (by cases b <;> decide)]
  cases b <;> simp [offset]

theorem ports_length {n : Nat} (x : Fin 3 → Fin n → Bool → Bool) : (ports x).length=6*n := by
  rw [ports,uniform_length _ (2*n) (fun i => pairs_length (x i))]
  omega

theorem pair_index_bound {n : Nat} (i : Fin n) (b : Bool) : 2*i.val+offset b < 2*n := by
  have := i.isLt
  cases b <;> simp only [offset,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem ports_get {n : Nat} (x : Fin 3 → Fin n → Bool → Bool) (i : Fin 3) (j : Fin n) (b : Bool) :
    (ports x).getD (2*n*i.val+(2*j.val+offset b)) false=x i j b := by
  rw [ports,uniform_get _ (2*n) (fun i => pairs_length (x i)) i _ (pair_index_bound j b)]
  exact pairs_get (x i) j b

theorem port_index_bound {n : Nat} (i : Fin 3) (j : Fin n) (b : Bool) :
    2*n*i.val+(2*j.val+offset b) < 6*n := by
  have h := pair_index_bound j b
  have hm := Nat.mul_le_mul_left (2*n) (show i.val+1 ≤ 3 by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  omega

theorem bits_length {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool) :
    (bits a x).length=2*(m+3*n)+2 := by
  simp [bits,pairs_length,ports_length]
  omega

theorem row_read {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool)
    (i : Fin m) (b : Bool) : (bits a x).getD (2*i.val+offset b) false=a i b := by
  have h := pair_index_bound i b
  rw [bits,List.getD_append _ _ _ _ (by simp [pairs_length,ports_length]; omega)]
  rw [List.getD_append _ _ _ _ (by rw [pairs_length]; exact h)]
  exact pairs_get a i b

theorem port_read {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool)
    (i : Fin 3) (j : Fin n) (b : Bool) :
    (bits a x).getD (2*m+(2*n*i.val+(2*j.val+offset b))) false=x i j b := by
  have h := port_index_bound i j b
  rw [bits,List.getD_append _ _ _ _ (by simp [pairs_length,ports_length]; omega)]
  rw [List.getD_append_right _ _ _ _ (by rw [pairs_length]; omega),pairs_length,Nat.add_sub_cancel_left]
  exact ports_get x i j b

theorem constant_read {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool)
    (b : Bool) : (bits a x).getD (2*(m+3*n)+offset b) false=b := by
  rw [bits,List.getD_append_right _ _ _ _ (by simp [pairs_length,ports_length]; omega)]
  simp only [List.length_append,pairs_length,ports_length]
  have he : 2*(m+3*n)+offset b-(2*m+6*n)=offset b := by omega
  rw [he]
  cases b <;> simp [offset]

end Meta61151Inputs

namespace Meta61151Observations
open Meta61151Components

variable {α β : Type*} [Fintype α] [DecidableEq α]

abbrev Component (F : β → Finset α) := Option (Meta61151Components.Component (Meta61151Binary.Edge F))

def index (F : β → Finset α) (o : Option α) : Component F :=
  o.map (component (Meta61151Binary.Edge F))

def observe (S : Finset α) (o : Option α) : Bool :=
  o.elim false (fun u => decide (u∈S))

def Admissible (F : β → Finset α) (e : Component F → Bool) : Prop :=
  e none=false ∧ ∀ c, pinned F c → e (some c)=false

def allowed (F : β → Finset α) (c : Component F) (b : Bool) : Prop :=
  match c with
  | none => b=false
  | some c => pinned F c → b=false

theorem allowed_iff (F : β → Finset α) (e : Component F → Bool) :
    (∀ c, allowed F c (e c)) ↔ Admissible F e := by
  constructor
  · intro h
    exact ⟨h none,fun c => h (some c)⟩
  · rintro ⟨hn,hp⟩ c
    cases c with
    | none => exact hn
    | some c => exact hp c

theorem card_bound (F : β → Finset α) : Fintype.card (Component F) ≤ Fintype.card α+1 := by
  rw [Fintype.card_option]
  have := component_card (Meta61151Binary.Edge F)
  omega

theorem representation (F : β → Finset α) (degree : ∀ j, (F j).card ≤ 2)
    (S₀ S : Finset α) (hbase : ∀ j, (S₀∩F j).card=1) (hs : ∀ j, (S∩F j).card=1) :
    ∃ e : Component F → Bool, Admissible F e ∧
      ∀ o : Option α, observe S o=Bool.xor (observe S₀ o) (e (index F o)) := by
  obtain ⟨e,he,hval⟩ := exact_cover_representation F degree S₀ S hbase hs
  refine ⟨fun c => c.elim false e,⟨rfl,he⟩,?_⟩
  intro o
  cases o with
  | none => rfl
  | some u => exact hval u

theorem reconstruction (F : β → Finset α) (degree : ∀ j, (F j).card ≤ 2)
    (S₀ : Finset α) (hbase : ∀ j, (S₀∩F j).card=1)
    (e : Component F → Bool) (he : Admissible F e) :
    ∃ S : Finset α, (∀ j, (S∩F j).card=1) ∧
      ∀ o : Option α, observe S o=Bool.xor (observe S₀ o) (e (index F o)) := by
  let e' := fun c => e (some c)
  let S := Meta61151Orientation.selected S₀ (fun u => e' (component (Meta61151Binary.Edge F) u))
  refine ⟨S,exact_cover_reconstruction F degree S₀ hbase e' he.2,?_⟩
  intro o
  cases o with
  | none => simp [observe,index,he.1]
  | some u => exact Meta61151Orientation.selected_bit S₀ _ u

theorem permitted_iff {ι : Type*} (F : β → Finset α) (degree : ∀ j, (F j).card ≤ 2)
    (S₀ : Finset α) (hbase : ∀ j, (S₀∩F j).card=1)
    (obs : ι → Option α) (permission : ι → Bool → Bool) :
    (∃ e : Component F → Bool, Admissible F e ∧
      ∀ i, permission i (Bool.xor (observe S₀ (obs i)) (e (index F (obs i))))=true) ↔
      ∃ S : Finset α, (∀ j, (S∩F j).card=1) ∧ ∀ i, permission i (observe S (obs i))=true := by
  constructor
  · rintro ⟨e,he,hp⟩
    obtain ⟨S,hs,hval⟩ := reconstruction F degree S₀ hbase e he
    exact ⟨S,hs,fun i => by rw [hval]; exact hp i⟩
  · rintro ⟨S,hs,hp⟩
    obtain ⟨e,he,hval⟩ := representation F degree S₀ S hbase hs
    exact ⟨e,he,fun i => by rw [←hval]; exact hp i⟩

end Meta61151Observations

namespace Meta61151Incidence

def fiber {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q)) (i : Fin 3) (j : Nat) :
    Finset (Fin m) := Finset.univ.filter (fun r => (E r i).val=j)

def labels {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q)) (r : Fin m) :
    Finset (Fin 3 × Fin q) := Finset.univ.filter (fun p => (E r p.1).val=n+p.2.val)

theorem labels_card {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q)) (r : Fin m) :
    (labels E r).card≤3 := by
  classical
  have h := Finset.card_le_card_of_injOn Prod.fst
    (s:=labels E r) (t:=Finset.univ)
    (by intro p hp; simp)
    (by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      apply Prod.ext hab
      apply Fin.ext
      rw [hab] at ha'
      omega)
  simpa using h

theorem covered_card {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q))
    (K : Finset (Fin 3 × Fin q)) (D : Finset (Fin m))
    (hit : ∀ p∈K, ∃ r∈D, r∈fiber E p.1 (n+p.2.val)) : K.card≤3*D.card := by
  classical
  have sub : K ⊆ D.biUnion (labels E) := by
    intro p hp
    obtain ⟨r,hr,he⟩ := hit p hp
    apply Finset.mem_biUnion.mpr
    exact ⟨r,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩⟩
  calc
    K.card ≤ (D.biUnion (labels E)).card := Finset.card_le_card sub
    _ ≤ ∑ r∈D, (labels E r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r∈D, 3 := Finset.sum_le_sum (fun r _ => labels_card E r)
    _ = 3*D.card := by simp [Nat.mul_comm]

end Meta61151Incidence

namespace Meta61151PermissionItems
open Meta61151Observations Meta61151Inputs Meta61151Incidence

noncomputable def singletonObservation {α : Type*} [DecidableEq α] (F : Finset α) : Option α := by
  classical
  exact if h : F.Nonempty then some h.choose else none

theorem singleton_seen {α : Type*} [Fintype α] [DecidableEq α] (F S : Finset α)
    (hc : F.card ≤ 1) : decide ((S∩F).Nonempty)=observe S (singletonObservation F) := by
  classical
  unfold singletonObservation
  split
  next h =>
    change decide ((S∩F).Nonempty)=decide (h.choose∈S)
    apply Meta61151ProblemBlock.bool_ext
    simp only [decide_eq_true_eq]
    exact Meta61151FiberStates.private_seen F S _ hc h.choose_spec
  next h =>
    have hF : F=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hF,observe]

abbrev Item (m n : Nat) := Fin m ⊕ (Fin 3 × Fin n)

def permission {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool) :
    Item m n → Bool → Bool :=
  Sum.elim a (fun p => x p.1 p.2)

noncomputable def observation {m n q : Nat} (E : Fin m → Fin 3 → Fin (n+q)) :
    Item m n → Option (Fin m) :=
  Sum.elim some (fun p => singletonObservation (fiber E p.1 p.2.val))

def wire {m n : Nat} : Item m n → Bool → Nat
  | .inl r,b => 2*r.val+offset b
  | .inr (i,j),b => 2*m+(2*n*i.val+(2*j.val+offset b))

theorem item_card (m n : Nat) : Fintype.card (Item m n)=m+3*n := by
  simp [Item]

theorem wire_bound {m n : Nat} (i : Item m n) (b : Bool) : wire i b < 2*(m+3*n)+2 := by
  cases i with
  | inl r => have := pair_index_bound r b; dsimp [wire]; omega
  | inr p => have := port_index_bound p.1 p.2 b; dsimp [wire]; omega

theorem wire_read {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool)
    (i : Item m n) (b : Bool) : (bits a x).getD (wire i b) false=permission a x i b := by
  cases i with
  | inl r => exact row_read a x r b
  | inr p => exact port_read a x p.1 p.2 b

theorem row_observation {m n q : Nat} (E : Fin m → Fin 3 → Fin (n+q))
    (S : Finset (Fin m)) (r : Fin m) : observe S (observation E (.inl r))=decide (r∈S) := rfl

theorem port_observation {m n q : Nat} (E : Fin m → Fin 3 → Fin (n+q))
    (degree : ∀ i j, (fiber E i j).card ≤ if j < n then 1 else 3)
    (S : Finset (Fin m)) (i : Fin 3) (j : Fin n) :
    observe S (observation E (.inr (i,j)))=decide ((S∩fiber E i j.val).Nonempty) := by
  apply (singleton_seen _ _ _).symm
  simpa only [if_pos j.isLt] using degree i j.val

theorem permissions_iff {m n q : Nat} (E : Fin m → Fin 3 → Fin (n+q))
    (degree : ∀ i j, (fiber E i j).card ≤ if j < n then 1 else 3)
    (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool) (S : Finset (Fin m)) :
    (∀ i : Item m n, permission a x i (observe S (observation E i))=true) ↔
      (∀ r, a r (decide (r∈S))=true) ∧
      ∀ i j, x i j (decide ((S∩fiber E i j.val).Nonempty))=true := by
  constructor
  · intro h
    refine ⟨fun r => h (.inl r),?_⟩
    intro i j
    simpa only [permission,Sum.elim_inr,port_observation E degree] using h (.inr (i,j))
  · rintro ⟨ha,hx⟩ i
    cases i with
    | inl r => exact ha r
    | inr p => simpa only [permission,Sum.elim_inr,port_observation E degree] using hx p.1 p.2

end Meta61151PermissionItems

namespace Meta61151Network
open PEqualNP.CircuitLowerBounds Meta61151Circuit Meta61151ProblemBlock

abbrev Queries (α : Type*) := Option (α × Bool)

theorem query_card (α : Type*) [Fintype α] : Fintype.card (Queries α)=2*Fintype.card α+1 := by
  simp [Queries,Nat.mul_comm]

structure Network (n : Nat) (ι : Type*) where
  gates : List Gate
  out : ι → Nat
  valid : Valid n gates
  bounded : ∀ i, out i < n+gates.length

theorem union_network {α : Type*} [Fintype α] (ps : List (Problem α))
    (wire : α → Bool → Nat) (f t n : Nat)
    (hf : f < n) (ht : t < n) (hw : ∀ u b, wire u b < n) :
    ∃ N : Network n (Queries α), N.gates.length ≤ (12*Fintype.card α+1)*ps.length ∧
      ∀ x : List Bool, x.length=n → x.getD f false=false → x.getD t false=true →
        ∀ q, (run N.gates x).getD (N.out q) false=true ↔
          ∃ p∈ps, Answer p (fun u b => x.getD (wire u b) false) q := by
  classical
  let eqv := Fintype.equivFin (Queries α)
  obtain ⟨gs,out,hg,hlen,hout,he⟩ := finite_union ps wire f t n eqv.symm hf ht hw
  refine ⟨⟨gs,fun q => out (eqv q),hg,fun q => hout (eqv q)⟩,?_,?_⟩
  · have hc := query_card α
    have hn : 10*Fintype.card α+Fintype.card (Queries α)=12*Fintype.card α+1 := by omega
    simpa only [hn] using hlen
  · intro x hx hfalse htrue q
    simpa only [Equiv.symm_apply_apply] using he x hx hfalse htrue (eqv q)

def freeProblem (α : Type*) : Problem α where
  edge := fun _ _ _ => False
  pins := ∅
  target := fun _ => false

theorem free_answer {α : Type*} (w : α → Bool → Bool) (q : Queries α) :
    Answer (freeProblem α) w q ↔ ∃ y, (∀ u, w u (y u)=true) ∧ Query q y := by
  simp [Answer,Structural,freeProblem,Meta61151Signed.Solves]

theorem independent_network {α : Type*} [Fintype α] (wire : α → Bool → Nat) (f t n : Nat)
    (hf : f < n) (ht : t < n) (hw : ∀ u b, wire u b < n) :
    ∃ N : Network n (Queries α), N.gates.length ≤ 10*Fintype.card α ∧
      ∀ x : List Bool, x.length=n → x.getD f false=false → x.getD t false=true →
        ∀ q, (run N.gates x).getD (N.out q) false=true ↔
          ∃ y, (∀ u, x.getD (wire u (y u)) false=true) ∧ Query q y := by
  classical
  let eqv := Fintype.equivFin (Queries α)
  let B := block (freeProblem α) wire f t eqv.symm
  refine ⟨⟨B.gates n,fun q => B.out n (eqv q),
    Meta61151ProblemBlock.valid _ _ _ _ _ _ hf ht hw,
    fun q => out_bound _ _ _ _ _ _ hf ht (eqv q)⟩,size_bound _ _ _ _ _ _,?_⟩
  intro x hx hfalse htrue q
  have he := Meta61151ProblemBlock.eval (freeProblem α) wire f t n eqv.symm hf ht hw x hx hfalse htrue (eqv q)
  simpa only [Equiv.symm_apply_apply,free_answer] using he

noncomputable def leftQuery {α : Type*} (A : Set α) : Queries α → Queries A := by
  classical
  exact fun q => match q with
    | none => none
    | some (u,b) => if h : u∈A then some (⟨u,h⟩,b) else none

noncomputable def rightQuery {α : Type*} (A : Set α) : Queries α → Queries {u : α // u∉A} := by
  classical
  exact fun q => match q with
    | none => none
    | some (u,b) => if h : u∈A then none else some (⟨u,h⟩,b)

theorem query_product {α : Type*} (A : Set α) (P : (A → Bool) → Prop)
    (Q : ({u : α // u∉A} → Bool) → Prop) (q : Queries α) :
    ((∃ y, P y ∧ Query (leftQuery A q) y) ∧ ∃ y, Q y ∧ Query (rightQuery A q) y) ↔
      ∃ y, Meta61151Product.Good A P Q y ∧ Query q y := by
  classical
  cases q with
  | none => simpa only [leftQuery,rightQuery,Query,and_true] using Meta61151Product.global_iff A P Q
  | some z =>
    rcases z with ⟨u,b⟩
    by_cases h : u∈A
    · simpa only [leftQuery,rightQuery,dif_pos h,Query,and_true] using
        Meta61151Product.state_inside_iff A P Q ⟨u,h⟩ b
    · simpa only [leftQuery,rightQuery,dif_neg h,Query,and_true] using
        Meta61151Product.state_outside_iff A P Q ⟨u,h⟩ b

end Meta61151Network

namespace Meta61151Network
open PEqualNP.CircuitLowerBounds Meta61151Circuit Meta61151ProblemBlock

theorem merge_network {α : Type*} [Fintype α] (A : Set α) (n : Nat)
    (L : Network n (Queries A))
    (R : Network (n+L.gates.length) (Queries {u : α // u∉A})) :
    ∃ N : Network n (Queries α),
      N.gates.length=L.gates.length+R.gates.length+(2*Fintype.card α+1) ∧
      ∀ w : List Bool, w.length=n → ∀ q,
        (run N.gates w).getD (N.out q) false =
          ((run L.gates w).getD (L.out (leftQuery A q)) false &&
           (run R.gates (run L.gates w)).getD (R.out (rightQuery A q)) false) := by
  classical
  let eqv := Fintype.equivFin (Queries α)
  let n₂ := n+L.gates.length+R.gates.length
  let left := fun i => L.out (leftQuery A (eqv.symm i))
  let right := fun i => R.out (rightQuery A (eqv.symm i))
  have hl : ∀ i, left i < n₂ := by
    intro i
    have := L.bounded (leftQuery A (eqv.symm i))
    dsimp [left,n₂]
    omega
  have hr : ∀ i, right i < n₂ := fun i => R.bounded (rightQuery A (eqv.symm i))
  obtain ⟨gs,out,hg,hlen,hbound,he⟩ := Meta61151Product.and_outputs left right n₂ hl hr
  have hvalid : Valid n ((L.gates++R.gates)++gs) := by
    apply valid_append (valid_append L.valid R.valid)
    simpa only [List.length_append,Nat.add_assoc,n₂] using hg
  have hb : ∀ q, out (eqv q) < n+((L.gates++R.gates)++gs).length := by
    intro q
    simpa only [List.length_append,Nat.add_assoc,n₂] using hbound (eqv q)
  refine ⟨⟨(L.gates++R.gates)++gs,fun q => out (eqv q),hvalid,hb⟩,?_,?_⟩
  · simp only [List.length_append,hlen,query_card]
  · intro w hw q
    have hw₂ : (run R.gates (run L.gates w)).length=n₂ := by
      simp only [run_length,hw,n₂]
    have hev := he (run R.gates (run L.gates w)) hw₂ (eqv q)
    simp only [left,right,Equiv.symm_apply_apply] at hev
    have hold := run_old R.gates (run L.gates w) (L.out (leftQuery A q)) (by
      rw [run_length,hw]
      exact L.bounded _)
    simpa only [run_append,hold] using hev

theorem merge_spec {α : Type*} [Fintype α] (A : Set α) (n : Nat)
    (L : Network n (Queries A))
    (R : Network (n+L.gates.length) (Queries {u : α // u∉A}))
    (w : List Bool) (hw : w.length=n)
    (P : (A → Bool) → Prop) (Q : ({u : α // u∉A} → Bool) → Prop)
    (hL : ∀ q, (run L.gates w).getD (L.out q) false=true ↔ ∃ y, P y ∧ Query q y)
    (hR : ∀ q, (run R.gates (run L.gates w)).getD (R.out q) false=true ↔ ∃ y, Q y ∧ Query q y) :
    ∃ N : Network n (Queries α),
      N.gates.length=L.gates.length+R.gates.length+(2*Fintype.card α+1) ∧
      ∀ q, (run N.gates w).getD (N.out q) false=true ↔
        ∃ y, Meta61151Product.Good A P Q y ∧ Query q y := by
  obtain ⟨N,hlen,he⟩ := merge_network A n L R
  refine ⟨N,hlen,?_⟩
  intro q
  rw [he w hw q,Bool.and_eq_true,hL,hR]
  exact query_product A P Q q

end Meta61151Network

namespace Meta61151Network
open Meta61151Circuit Meta61151ProblemBlock

def Inside {α : Type*} (ps : List (Problem α)) (w : α → Bool → Bool) (y : α → Bool) : Prop :=
  (∃ p∈ps, Structural p y) ∧ ∀ u, w u (y u)=true

theorem family_query_iff {α : Type*} (ps : List (Problem α)) (w : α → Bool → Bool) (q : Queries α) :
    (∃ p∈ps, Answer p w q) ↔ ∃ y, Inside ps w y ∧ Query q y := by
  constructor
  · rintro ⟨p,hp,y,hs,hw,hq⟩
    exact ⟨y,⟨⟨p,hp,hs⟩,hw⟩,hq⟩
  · rintro ⟨y,⟨⟨p,hp,hs⟩,hw⟩,hq⟩
    exact ⟨p,hp,y,hs,hw,hq⟩

def Accepted {α : Type*} (A : Set α) (ps : List (Problem A)) (w : α → Bool → Bool) (y : α → Bool) : Prop :=
  (∃ p∈ps, Structural p (fun c : A => y c.val)) ∧ ∀ u, w u (y u)=true

theorem product_accepted {α : Type*} (A : Set α) (ps : List (Problem A))
    (w : α → Bool → Bool) (y : α → Bool) :
    Meta61151Product.Good A (Inside ps (fun c b => w c.val b))
      (fun z => ∀ c : {u : α // u∉A}, w c.val (z c)=true) y ↔ Accepted A ps w y := by
  classical
  constructor
  · rintro ⟨⟨hs,hi⟩,ho⟩
    refine ⟨hs,?_⟩
    intro u
    by_cases h : u∈A
    · exact hi ⟨u,h⟩
    · exact ho ⟨u,h⟩
  · rintro ⟨hs,hw⟩
    exact ⟨⟨hs,fun c => hw c.val⟩,fun c => hw c.val⟩

theorem localized_network {α : Type*} [Fintype α] (A : Set α)
    [Fintype A] [Fintype {u : α // u∉A}] (ps : List (Problem A))
    (wire : α → Bool → Nat) (f t n : Nat)
    (hf : f < n) (ht : t < n) (hw : ∀ u b, wire u b < n) :
    ∃ N : Network n (Queries α),
      N.gates.length ≤ (12*Fintype.card A+1)*ps.length+12*Fintype.card α+1 ∧
      ∀ x : List Bool, x.length=n → x.getD f false=false → x.getD t false=true →
        ∀ q, (run N.gates x).getD (N.out q) false=true ↔
          ∃ y, Accepted A ps (fun u b => x.getD (wire u b) false) y ∧ Query q y := by
  classical
  obtain ⟨L,hlenL,hL⟩ := union_network ps (fun c b => wire c.val b) f t n hf ht (fun c => hw c.val)
  obtain ⟨R,hlenR,hR⟩ := independent_network (fun c : {u : α // u∉A} => wire c.val) f t
    (n+L.gates.length) (by omega) (by omega) (fun c b => by have := hw c.val b; omega)
  obtain ⟨N,hlenN,hN⟩ := merge_network A n L R
  refine ⟨N,?_,?_⟩
  · have hc : Fintype.card {u : α // u∉A} ≤ Fintype.card α :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [hlenN]
    omega
  · intro x hx hfalse htrue q
    have hxl : (run L.gates x).length=n+L.gates.length := by rw [run_length,hx]
    have hfl : (run L.gates x).getD f false=false := (run_old _ _ _ (by omega)).trans hfalse
    have htl : (run L.gates x).getD t false=true := (run_old _ _ _ (by omega)).trans htrue
    have hrl := hR (run L.gates x) hxl hfl htl (rightQuery A q)
    have hwire : (fun (u : {u : α // u∉A}) b => (run L.gates x).getD (wire u.val b) false)=
        (fun (u : {u : α // u∉A}) b => x.getD (wire u.val b) false) := by
      funext u b
      exact run_old _ _ _ (by rw [hx]; exact hw u.val b)
    change (run R.gates (run L.gates x)).getD (R.out (rightQuery A q)) false=true ↔
      ∃ y, (∀ u, (fun (u : {u : α // u∉A}) b => (run L.gates x).getD (wire u.val b) false) u (y u)=true) ∧
        Query (rightQuery A q) y at hrl
    rw [hwire] at hrl
    rw [hN x hx q,Bool.and_eq_true,hL x hx hfalse htrue,hrl,family_query_iff,query_product]
    apply exists_congr
    intro y
    exact and_congr_left (fun _ => product_accepted A ps (fun u b => x.getD (wire u b) false) y)

end Meta61151Network

namespace Meta61151Network
open Meta61151Circuit Meta61151ProblemBlock

theorem shared_tests {ι : Type*} [Fintype ι] {k : Nat} (comp : ι → Fin k)
    (base : ι → Bool) (wire : ι → Bool → Nat) (allowed : Fin k → Bool → Bool)
    (f t n : Nat) (hf : f < n) (ht : t < n) (hwire : ∀ u b, wire u b < n)
    (x : List Bool) (hx : x.length=n) (hfalse : x.getD f false=false) (htrue : x.getD t false=true)
    (e : Fin k → Bool) :
    (∀ c, (run (Meta61151Compile.testGates (Meta61151PinnedTests.lists comp base wire allowed f t) n t) x).getD
      (Meta61151Compile.testWire (Meta61151PinnedTests.lists comp base wire allowed f t) n t c (e c)) false=true) ↔
      (∀ c, allowed c (e c)=true) ∧ ∀ u, x.getD (wire u (Bool.xor (base u) (e (comp u)))) false=true := by
  have bounds := Meta61151PinnedTests.bounded comp base wire allowed f t n hf ht hwire
  simp only [Meta61151Compile.test_eval _ n t x hx ht htrue bounds,
    Meta61151PinnedTests.semantics comp base wire allowed f t x hfalse htrue]
  constructor
  · intro h
    exact ⟨fun c => (h c).1,fun u => (h (comp u)).2 u rfl⟩
  · rintro ⟨ha,hp⟩ c
    refine ⟨ha c,?_⟩
    intro u hu
    simpa only [hu] using hp u

theorem shared_network {ι : Type*} [Fintype ι] {k : Nat} (comp : ι → Fin k)
    (base : ι → Bool) (wire : ι → Bool → Nat) (allowed : Fin k → Bool → Bool)
    (A : Set (Fin k)) [Fintype A] [Fintype {u : Fin k // u∉A}] (ps : List (Problem A))
    (f t n : Nat) (hf : f < n) (ht : t < n) (hwire : ∀ u b, wire u b < n) :
    ∃ N : Network n (Queries (Fin k)),
      N.gates.length ≤ 2*Fintype.card ι+14*k+1+(12*Fintype.card A+1)*ps.length ∧
      ∀ x : List Bool, x.length=n → x.getD f false=false → x.getD t false=true →
        ∀ q, (run N.gates x).getD (N.out q) false=true ↔
          ∃ e : Fin k → Bool, (∃ p∈ps, Structural p (fun c : A => e c.val)) ∧
            (∀ c, allowed c (e c)=true) ∧
            (∀ u, x.getD (wire u (Bool.xor (base u) (e (comp u)))) false=true) ∧ Query q e := by
  let lists := Meta61151PinnedTests.lists comp base wire allowed f t
  let G := Meta61151Compile.testGates lists n t
  let cost := Meta61151Compile.cost lists
  let test := Meta61151Compile.testWire lists n t
  have glen : G.length=cost := Meta61151Compile.prefix_length lists n t
  have hcost : cost=2*Fintype.card ι+2*k := Meta61151PinnedTests.cost_eq comp base wire allowed f t
  have bounds := Meta61151PinnedTests.bounded comp base wire allowed f t n hf ht hwire
  have gvalid : Valid n G := family_valid _ n t ht (Meta61151Compile.list_bounds lists n bounds)
  have tb : ∀ c b, test c b < n+cost := Meta61151Compile.test_bound lists n t ht
  obtain ⟨R,hlenR,hR⟩ := localized_network A ps test f t (n+cost) (by omega) (by omega) tb
  have nv : Valid n (G++R.gates) := valid_append gvalid (by simpa only [glen] using R.valid)
  have nb : ∀ q, R.out q < n+(G++R.gates).length := by
    intro q
    simpa only [List.length_append,glen,Nat.add_assoc] using R.bounded q
  refine ⟨⟨G++R.gates,R.out,nv,nb⟩,?_,?_⟩
  · simp only [Fintype.card_fin] at hlenR
    simp only [List.length_append,glen]
    omega
  · intro x hx hfalse htrue q
    have hgx : (run G x).length=n+cost := by rw [run_length,hx,glen]
    have hgf : (run G x).getD f false=false := (run_old _ _ _ (by omega)).trans hfalse
    have hgt : (run G x).getD t false=true := (run_old _ _ _ (by omega)).trans htrue
    have he := hR (run G x) hgx hgf hgt q
    simp only [run_append]
    rw [he]
    apply exists_congr
    intro e
    have hs := shared_tests comp base wire allowed f t n hf ht hwire x hx hfalse htrue e
    change ((∃ p∈ps, Structural p (fun c : A => e c.val)) ∧
      (∀ c, (run G x).getD (test c (e c)) false=true)) ∧ Query q e ↔ _
    rw [hs]
    exact and_assoc.trans (and_congr_right (fun _ => and_assoc))

end Meta61151Network

namespace Meta61151CubicModel
open Meta61151ProblemBlock

theorem family_structural {α β κ : Type*} [Fintype α] [DecidableEq α]
    (F : β → Finset α) (T S : Finset α) (comp : α → κ) (A : Set κ)
    (hdegree : ∀ j, (F j\T).card ≤ 2)
    (hT : ∀ u∈T, comp u∈A) (hF : ∀ j u, u∈F j → comp u∈A) (e : κ → Bool) :
    (∃ p∈family F T S comp A, Structural p (fun c : A => e c.val)) ↔
      ∀ j, (selection S comp e∩F j).card=1 := by
  classical
  constructor
  · rintro ⟨p,hp,hs⟩
    obtain ⟨B,rfl⟩ := (family_mem F T S comp A p).mp hp
    exact ((restricted_iff F T B.val S comp A (witness F T S comp B) e
      (witness_branch F T S comp B) hdegree hT hF).mpr hs).2
  · intro he
    let B := selection S comp e∩T
    have hb : Branch F T B S comp e := ⟨rfl,he⟩
    have hB : B∈eligible F T S comp := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,⟨e,hb⟩⟩
    let tag : {B // B∈eligible F T S comp} := ⟨B,hB⟩
    let p := problem F T B S comp A (witness F T S comp tag)
    exact ⟨p,(family_mem F T S comp A p).mpr ⟨tag,rfl⟩,
      (restricted_iff F T B S comp A (witness F T S comp tag) e
        (witness_branch F T S comp tag) hdegree hT hF).mp hb⟩

end Meta61151CubicModel

namespace Meta61151FiniteModel
open Meta61151Observations

variable {α β : Type*} [Fintype α] [DecidableEq α]

noncomputable def count (F : β → Finset α) : Nat := Fintype.card (Component F)
noncomputable def equiv (F : β → Finset α) : Component F ≃ Fin (count F) := Fintype.equivFin _
noncomputable def group (F : β → Finset α) (o : Option α) : Fin (count F) := equiv F (index F o)
noncomputable def row (F : β → Finset α) (u : α) : Fin (count F) := group F (some u)

noncomputable def allowed (F : β → Finset α) (c : Fin (count F)) (b : Bool) : Bool := by
  classical
  exact decide (Meta61151Observations.allowed F ((equiv F).symm c) b)

theorem allowed_all (F : β → Finset α) (e : Fin (count F) → Bool) :
    (∀ c, allowed F c (e c)=true) ↔ Admissible F (fun c => e (equiv F c)) := by
  classical
  rw [←Meta61151Observations.allowed_iff]
  simp only [allowed,decide_eq_true_eq]
  constructor
  · intro h c
    simpa only [Equiv.symm_apply_apply] using h (equiv F c)
  · intro h c
    simpa only [Equiv.apply_symm_apply] using h ((equiv F).symm c)

theorem count_bound (F : β → Finset α) : count F ≤ Fintype.card α+1 := card_bound F

theorem selected_cover (F : β → Finset α) (degree : ∀ j, (F j).card ≤ 2)
    (S₀ : Finset α) (hbase : ∀ j, (S₀∩F j).card=1)
    (e : Fin (count F) → Bool) (he : ∀ c, allowed F c (e c)=true) :
    ∀ j, (Meta61151CubicModel.selection S₀ (row F) e∩F j).card=1 := by
  have hp := (allowed_all F e).mp he
  exact Meta61151Components.exact_cover_reconstruction F degree S₀ hbase
    (fun c => e (equiv F (some c))) hp.2

theorem selected_observation (F : β → Finset α) (S₀ : Finset α)
    (e : Fin (count F) → Bool) (he : ∀ c, allowed F c (e c)=true) (o : Option α) :
    observe (Meta61151CubicModel.selection S₀ (row F) e) o =
      Bool.xor (observe S₀ o) (e (group F o)) := by
  have hp := (allowed_all F e).mp he
  cases o with
  | none => simp [observe,group,index,hp.1]
  | some u => exact Meta61151Orientation.selected_bit S₀ (fun u => e (row F u)) u

theorem representation (F : β → Finset α) (degree : ∀ j, (F j).card ≤ 2)
    (S₀ S : Finset α) (hbase : ∀ j, (S₀∩F j).card=1) (hs : ∀ j, (S∩F j).card=1) :
    ∃ e : Fin (count F) → Bool, (∀ c, allowed F c (e c)=true) ∧
      Meta61151CubicModel.selection S₀ (row F) e=S ∧
      ∀ o, observe S o=Bool.xor (observe S₀ o) (e (group F o)) := by
  obtain ⟨e,he,hval⟩ := Meta61151Observations.representation F degree S₀ S hbase hs
  let ef := fun c => e ((equiv F).symm c)
  have ha : ∀ c, allowed F c (ef c)=true := (allowed_all F ef).mpr (by
    simpa only [ef,Equiv.symm_apply_apply] using he)
  have hv : ∀ o, observe S o=Bool.xor (observe S₀ o) (ef (group F o)) := by
    intro o
    simpa only [ef,group,Equiv.symm_apply_apply] using hval o
  refine ⟨ef,ha,?_,hv⟩
  ext u
  have h := (selected_observation F S₀ ef ha (some u)).trans (hv (some u)).symm
  change decide (u∈Meta61151CubicModel.selection S₀ (row F) ef)=decide (u∈S) at h
  by_cases hl : u∈Meta61151CubicModel.selection S₀ (row F) ef <;>
    by_cases hr : u∈S <;> simp_all

end Meta61151FiniteModel

namespace Meta61151CoverNetwork
open Meta61151Network Meta61151Circuit Meta61151ProblemBlock Meta61151Observations

variable {α β γ : Type*} [Fintype α] [DecidableEq α]

def ObservedQuery (q : Queries (Option α)) (S : Finset α) : Prop :=
  match q with
  | none => True
  | some (o,b) => observe S o=b

noncomputable def physicalQuery (F : β → Finset α) (S₀ : Finset α) :
    Queries (Option α) → Queries (Fin (Meta61151FiniteModel.count F))
  | none => none
  | some (o,b) => some (Meta61151FiniteModel.group F o,Bool.xor (observe S₀ o) b)

theorem physical_iff (F : β → Finset α) (S₀ S : Finset α)
    (e : Fin (Meta61151FiniteModel.count F) → Bool)
    (hv : ∀ o, observe S o=Bool.xor (observe S₀ o) (e (Meta61151FiniteModel.group F o)))
    (q : Queries (Option α)) : Query (physicalQuery F S₀ q) e ↔ ObservedQuery q S := by
  cases q with
  | none => rfl
  | some z =>
    rcases z with ⟨o,b⟩
    change e (Meta61151FiniteModel.group F o)=Bool.xor (observe S₀ o) b ↔ observe S o=b
    rw [hv o]
    exact (Meta61151Signed.encoded_fixed _ _ _).symm

theorem cover_network {ι : Type*} [Fintype ι]
    (F : β → Finset α) (degree : ∀ j, (F j).card ≤ 2)
    (G : γ → Finset α) (T D S₀ : Finset α) (hTD : T⊆D)
    (hbase : ∀ j, (S₀∩F j).card=1) (hdegree : ∀ j, (G j\T).card ≤ 2)
    (A : Set (Fin (Meta61151FiniteModel.count F)))
    [Fintype A] [Fintype {u : Fin (Meta61151FiniteModel.count F) // u∉A}]
    (hT : ∀ u∈T, Meta61151FiniteModel.row F u∈A)
    (hG : ∀ j u, u∈G j → Meta61151FiniteModel.row F u∈A)
    (obs : ι → Option α) (wire : ι → Bool → Nat) (f t n : Nat)
    (hf : f < n) (ht : t < n) (hw : ∀ u b, wire u b < n) :
    ∃ N : Network n (Queries (Option α)),
      N.gates.length ≤ 2*Fintype.card ι+14*Meta61151FiniteModel.count F+1+
        (12*Fintype.card A+1)*2^D.card ∧
      ∀ x : List Bool, x.length=n → x.getD f false=false → x.getD t false=true →
        ∀ q, (run N.gates x).getD (N.out q) false=true ↔
          ∃ S : Finset α, (∀ j, (S∩F j).card=1) ∧ (∀ j, (S∩G j).card=1) ∧
            (∀ i, x.getD (wire i (observe S (obs i))) false=true) ∧ ObservedQuery q S := by
  classical
  let comp := Meta61151FiniteModel.row F
  let ps := Meta61151CubicModel.family G T S₀ comp A
  obtain ⟨R,hlenR,hR⟩ := shared_network
    (fun i => Meta61151FiniteModel.group F (obs i)) (fun i => observe S₀ (obs i)) wire
    (Meta61151FiniteModel.allowed F) A ps f t n hf ht hw
  refine ⟨⟨R.gates,fun q => R.out (physicalQuery F S₀ q),R.valid,fun q => R.bounded _⟩,?_,?_⟩
  · have hlen := Meta61151CubicModel.family_length G T S₀ D comp A hTD
    have hm := Nat.mul_le_mul_left (12*Fintype.card A+1) hlen
    exact hlenR.trans (Nat.add_le_add_left hm _)
  · intro x hx hfalse htrue q
    have he := hR x hx hfalse htrue (physicalQuery F S₀ q)
    rw [he]
    constructor
    · rintro ⟨e,hp,ha,hw,hq⟩
      let S := Meta61151CubicModel.selection S₀ comp e
      have hF := Meta61151FiniteModel.selected_cover F degree S₀ hbase e ha
      have hGc := (Meta61151CubicModel.family_structural G T S₀ comp A hdegree hT hG e).mp hp
      have hv := Meta61151FiniteModel.selected_observation F S₀ e ha
      refine ⟨S,hF,hGc,?_,(physical_iff F S₀ S e hv q).mp hq⟩
      intro i
      rw [hv (obs i)]
      exact hw i
    · rintro ⟨S,hF,hGc,hw,hq⟩
      obtain ⟨e,ha,hsel,hv⟩ := Meta61151FiniteModel.representation F degree S₀ S hbase hF
      refine ⟨e,?_,ha,?_,(physical_iff F S₀ S e hv q).mpr hq⟩
      · apply (Meta61151CubicModel.family_structural G T S₀ comp A hdegree hT hG e).mpr
        simpa only [comp,hsel] using hGc
      · intro i
        rw [←hv (obs i)]
        exact hw i

end Meta61151CoverNetwork

namespace Meta61151Marked

theorem small_hitting_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : Finset α) (D : Finset β) (R : α → β → Prop)
    (hit : ∀ p∈K, ∃ r∈D, R p r) :
    ∃ T : Finset β, T⊆D ∧ T.card≤K.card ∧
      (∀ p∈K, ∃ r∈T, R p r) ∧ (∀ r∈T, ∃ p∈K, R p r) := by
  classical
  let pick : {p // p∈K} → β := fun p => Classical.choose (hit p.val p.property)
  have hp : ∀ p : {p // p∈K}, pick p∈D ∧ R p.val (pick p) := by
    intro p
    exact Classical.choose_spec (hit p.val p.property)
  let T := K.attach.image pick
  refine ⟨T,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
    exact (hp p).1
  · simpa only [Finset.card_attach] using (Finset.card_image_le (s:=K.attach) (f:=pick))
  · intro p hpk
    exact ⟨pick ⟨p,hpk⟩,Finset.mem_image.mpr ⟨⟨p,hpk⟩,Finset.mem_attach _ _,rfl⟩,
      (hp ⟨p,hpk⟩).2⟩
  · intro r hr
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨p.val,p.property,(hp p).2⟩

end Meta61151Marked

namespace Meta61151Affected
open Meta61151Incidence

def rows {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q))
    (K : Finset (Fin 3 × Fin q)) : Finset (Fin m) :=
  K.biUnion (fun p => fiber E p.1 (n+p.2.val))

theorem rows_card {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q))
    (K : Finset (Fin 3 × Fin q))
    (degree : ∀ p∈K, (fiber E p.1 (n+p.2.val)).card≤3) : (rows E K).card≤3*K.card := by
  classical
  calc
    (rows E K).card ≤ ∑ p∈K, (fiber E p.1 (n+p.2.val)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p∈K, 3 := Finset.sum_le_sum degree
    _ = 3*K.card := by simp [Nat.mul_comm]

theorem components_card {n q m : Nat} {κ : Type*} [DecidableEq κ]
    (E : Fin m → Fin 3 → Fin (n+q)) (K : Finset (Fin 3 × Fin q))
    (degree : ∀ p∈K, (fiber E p.1 (n+p.2.val)).card≤3) (component : Fin m → κ) :
    ((rows E K).image component).card≤3*K.card :=
  Finset.card_image_le.trans (rows_card E K degree)

theorem marked_affected {n q m : Nat} {κ : Type*} [DecidableEq κ]
    (E : Fin m → Fin 3 → Fin (n+q)) (K : Finset (Fin 3 × Fin q))
    (T : Finset (Fin m)) (touch : ∀ r∈T, ∃ p∈K, r∈fiber E p.1 (n+p.2.val))
    (component : Fin m → κ) : T.image component ⊆ (rows E K).image component := by
  intro c hc
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨p,hp,he⟩ := touch r hr
  exact Finset.mem_image.mpr ⟨r,Finset.mem_biUnion.mpr ⟨p,hp,he⟩,rfl⟩

end Meta61151Affected

namespace Meta61151Instance
open Meta61151Incidence Meta61151Network Meta61151CoverNetwork Meta61151Circuit

def cubic {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q)) : Finset (Fin 3 × Fin q) :=
  Finset.univ.filter (fun p => (fiber E p.1 (n+p.2.val)).card=3)

def Cover {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q)) (S : Finset (Fin m)) : Prop :=
  ∀ i (j : Fin q), (S∩fiber E i (n+j.val)).card=1

def Permitted {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q))
    (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool) (S : Finset (Fin m)) : Prop :=
  ∀ z : Meta61151PermissionItems.Item m n,
    Meta61151PermissionItems.permission a x z
      (Meta61151Observations.observe S (Meta61151PermissionItems.observation E z))=true

theorem instance_network {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q))
    (degree : ∀ i j, (fiber E i j).card ≤ if j < n then 1 else 3)
    (D : Finset (Fin m)) (hit : ∀ p∈cubic E, ∃ r∈D, r∈fiber E p.1 (n+p.2.val))
    (S₀ : Finset (Fin m)) (hbase : Cover E S₀) :
    ∃ N : Network (2*(m+3*n)+2) (Queries (Option (Fin m))),
      N.gates.length ≤ 64*(m+3*n+1+((cubic E).card+1)*2^D.card) ∧
      ∀ a x z, (run N.gates (Meta61151Inputs.bits a x)).getD (N.out z) false=true ↔
        ∃ S, Cover E S ∧ Permitted E a x S ∧ ObservedQuery z S := by
  classical
  let K := cubic E
  let F := fun p : {p : Fin 3 × Fin q // p∉K} => fiber E p.val.1 (n+p.val.2.val)
  let G := fun p : {p : Fin 3 × Fin q // p∈K} => fiber E p.val.1 (n+p.val.2.val)
  have degree3 (p : Fin 3 × Fin q) : (fiber E p.1 (n+p.2.val)).card ≤ 3 := by
    simpa only [if_neg (show ¬n+p.2.val < n by omega)] using degree p.1 (n+p.2.val)
  have fdegree : ∀ p, (F p).card ≤ 2 := by
    intro p
    have hle := degree3 p.val
    have hne : (F p).card≠3 := by
      intro he
      apply p.property
      simpa only [K,cubic,Finset.mem_filter,Finset.mem_univ,true_and] using he
    dsimp [F] at hne ⊢
    omega
  obtain ⟨T,hTD,_,hTK,hTouch⟩ := Meta61151Marked.small_hitting_subset K D
    (fun p r => r∈fiber E p.1 (n+p.2.val)) hit
  have gdegree : ∀ p, (G p\T).card ≤ 2 := by
    intro p
    apply Meta61151ResidualChoices.remaining_degree (G p) T (degree3 p.val)
    intro _
    obtain ⟨r,hrT,hrG⟩ := hTK p.val p.property
    exact ⟨r,Finset.mem_inter.mpr ⟨hrG,hrT⟩⟩
  let comp := Meta61151FiniteModel.row F
  let affected := (Meta61151Affected.rows E K).image comp
  let A : Set (Fin (Meta61151FiniteModel.count F)) := affected
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype {u : Fin (Meta61151FiniteModel.count F) // u∉A} := Fintype.ofFinite _
  have hAc : Fintype.card A ≤ 3*K.card := by
    change Fintype.card affected ≤ _
    rw [Fintype.card_coe]
    exact Meta61151Affected.components_card E K (fun p _ => degree3 p) comp
  have htA : ∀ u∈T, comp u∈A := by
    intro u hu
    obtain ⟨p,hp,he⟩ := hTouch u hu
    exact Finset.mem_image.mpr ⟨u,Finset.mem_biUnion.mpr ⟨p,hp,he⟩,rfl⟩
  have hgA : ∀ p u, u∈G p → comp u∈A := by
    intro p u hu
    exact Finset.mem_image.mpr ⟨u,Finset.mem_biUnion.mpr ⟨p.val,p.property,hu⟩,rfl⟩
  have hFbase : ∀ p, (S₀∩F p).card=1 := fun p => hbase p.val.1 p.val.2
  obtain ⟨N,hlen,hN⟩ := cover_network F fdegree G T D S₀ hTD hFbase gdegree A htA hgA
    (Meta61151PermissionItems.observation E) Meta61151PermissionItems.wire
    (2*(m+3*n)) (2*(m+3*n)+1) (2*(m+3*n)+2) (by omega) (by omega)
    Meta61151PermissionItems.wire_bound
  refine ⟨N,?_,?_⟩
  · have hk : Meta61151FiniteModel.count F ≤ m+1 := by
      simpa only [Fintype.card_fin] using Meta61151FiniteModel.count_bound F
    simp only [Meta61151PermissionItems.item_card] at hlen
    exact Meta61151Blocks.final_budget m n (Meta61151FiniteModel.count F) (Fintype.card A)
      K.card (2^D.card) D.card N.gates.length hk hAc (by omega) hlen
  · intro a x z
    have he := hN (Meta61151Inputs.bits a x) (Meta61151Inputs.bits_length a x)
      (by simpa [Meta61151Inputs.offset] using Meta61151Inputs.constant_read a x false)
      (by simpa [Meta61151Inputs.offset] using Meta61151Inputs.constant_read a x true) z
    rw [he]
    apply exists_congr
    intro S
    simp only [Meta61151PermissionItems.wire_read]
    have hsplit : ((∀ p, (S∩F p).card=1) ∧ ∀ p, (S∩G p).card=1) ↔ Cover E S := by
      constructor
      · rintro ⟨hF,hG⟩ i j
        by_cases h : (i,j)∈K
        · exact hG ⟨(i,j),h⟩
        · exact hF ⟨(i,j),h⟩
      · intro h
        exact ⟨fun p => h p.val.1 p.val.2,fun p => h p.val.1 p.val.2⟩
    change (∀ p, (S∩F p).card=1) ∧ (∀ p, (S∩G p).card=1) ∧ Permitted E a x S ∧ ObservedQuery z S ↔ _
    rw [←and_assoc,hsplit]

end Meta61151Instance

namespace Meta61151Instance
open Meta61151Network Meta61151CoverNetwork Meta61151Circuit Meta61151Incidence

theorem all_network {n q m : Nat} (E : Fin m → Fin 3 → Fin (n+q))
    (degree : ∀ i j, (fiber E i j).card ≤ if j < n then 1 else 3)
    (D : Finset (Fin m)) (hit : ∀ p∈cubic E, ∃ r∈D, r∈fiber E p.1 (n+p.2.val)) :
    ∃ N : Network (2*(m+3*n)+2) (Queries (Option (Fin m))),
      N.gates.length ≤ 64*(m+3*n+1+((cubic E).card+1)*2^D.card) ∧
      ∀ a x z, (run N.gates (Meta61151Inputs.bits a x)).getD (N.out z) false=true ↔
        ∃ S, Cover E S ∧ Permitted E a x S ∧ ObservedQuery z S := by
  classical
  by_cases h : ∃ S, Cover E S
  · obtain ⟨S,hS⟩ := h
    exact instance_network E degree D hit S hS
  · refine ⟨⟨[],fun _ => 2*(m+3*n),.nil _,fun _ => by simp⟩,by simp,?_⟩
    intro a x z
    have hc : (Meta61151Inputs.bits a x).getD (2*(m+3*n)) false=false := by
      simpa [Meta61151Inputs.offset] using Meta61151Inputs.constant_read a x false
    simp only [run,List.foldl_nil,hc,Bool.false_eq_true,false_iff]
    rintro ⟨S,hS,_,_⟩
    exact h ⟨S,hS⟩

end Meta61151Instance

end PEqualNP.Outside.L_meta_61151

open PEqualNP.Outside.L_meta_61151

theorem PEqualNP.Outside.L_meta_61151 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q m : Nat) (E : Fin m → Fin 3 → Fin (n+q)), Function.Injective E →
  let V := Fin 3 → Fin n → Bool → Bool
  let A := Fin m → Bool → Bool
  let fiber := fun (i : Fin 3) (j : Nat) => Finset.univ.filter (fun r : Fin m => (E r i).val = j)
  let cubic := Finset.univ.filter (fun p : Fin 3 × Fin q => (fiber p.1 (n+p.2.val)).card = 3)
  (∀ i j, (fiber i j).card ≤ if j < n then 1 else 3) →
  ∀ D : Finset (Fin m), (∀ p ∈ cubic, ∃ r ∈ D, r ∈ fiber p.1 (n+p.2.val)) →
    let seen := fun (S : Finset (Fin m)) (i : Fin 3) (j : Fin n) =>
      decide ((S ∩ fiber i j.val).Nonempty)
    let ok := fun (a : A) (x : V) (S : Finset (Fin m)) =>
      (∀ i (j : Fin q), (S ∩ fiber i (n+j.val)).card = 1) ∧
      (∀ r, a r (decide (r ∈ S)) = true) ∧ (∀ i j, x i j (seen S i j) = true)
    let bits := fun (a : A) (x : V) =>
      (List.ofFn (fun r => [a r false, a r true])).flatten ++
      (List.ofFn (fun i => (List.ofFn (fun j => [x i j false, x i j true])).flatten)).flatten ++ [false,true]
    let b := 2*(m+3*n)+2
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
      C.output < b+C.size ∧ C.size ≤ 64*(m+3*n+1+(cubic.card+1)*2^D.card) ∧
      ∃ (tap : Fin m → Bool → Fin (b+C.size)) (port : Fin 3 → Fin n → Bool → Fin (b+C.size)),
        ∀ a x, (C.eval (bits a x) = true ↔ ∃ S, ok a x S) ∧
        (∀ r e, (C.wires (bits a x)).getD (tap r e).val false = true ↔
          ∃ S, ok a x S ∧ decide (r ∈ S) = e) ∧
        ∀ i j e, (C.wires (bits a x)).getD (port i j e).val false = true ↔
          ∃ S, ok a x S ∧ seen S i j = e) := by
  classical
  intro n q m E hinj
  dsimp only
  intro degree D hit
  have degree' : ∀ i j, (Meta61151Incidence.fiber E i j).card ≤ if j < n then 1 else 3 := by
    intro i j
    unfold Meta61151Incidence.fiber
    convert degree i j using 1 <;> congr! (config := .unfoldSameFun)
  have hit' : ∀ p∈Meta61151Instance.cubic E, ∃ r∈D, r∈Meta61151Incidence.fiber E p.1 (n+p.2.val) := by
    unfold Meta61151Instance.cubic Meta61151Incidence.fiber
    convert hit using 1 <;> congr! (config := .unfoldSameFun)
  obtain ⟨N,hlen,hN⟩ := Meta61151Instance.all_network E degree' D hit' 
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨N.gates,N.out none⟩
  refine ⟨C,Meta61151Circuit.valid_monotone N.valid _,
    Meta61151Circuit.valid_backward N.valid _,N.bounded none,?_,?_⟩
  · simp only [C,PEqualNP.CircuitLowerBounds.Circuit.size,Meta61151Instance.cubic,Meta61151Incidence.fiber] at hlen ⊢
    convert hlen using 1 <;> congr! (config := .unfoldSameFun)
  refine ⟨(fun r e => ⟨N.out (some (some r,e)),N.bounded _⟩),
    (fun i j e => ⟨N.out (some (Meta61151PermissionItems.observation E (.inr (i,j)),e)),N.bounded _⟩),?_⟩
  intro a x
  constructor
  · have he := hN a x none
    simp only [Meta61151Instance.Permitted,Meta61151PermissionItems.permissions_iff E degree'] at he
    simp only [C,PEqualNP.CircuitLowerBounds.Circuit.eval,PEqualNP.CircuitLowerBounds.Circuit.wires,
      Meta61151Circuit.run,Meta61151Inputs.bits,Meta61151Inputs.pairs,Meta61151Inputs.ports,List.append_assoc,
      Meta61151CoverNetwork.ObservedQuery,and_true,Meta61151Instance.Cover,Meta61151Instance.Permitted,
      Meta61151PermissionItems.permissions_iff E degree',Meta61151Incidence.fiber] at he ⊢
    convert he using 1 <;> congr! (config := .unfoldSameFun)
  constructor
  · intro r e
    have he := hN a x (some (some r,e))
    simp only [Meta61151Instance.Permitted,Meta61151PermissionItems.permissions_iff E degree'] at he
    simp only [C,PEqualNP.CircuitLowerBounds.Circuit.wires,Meta61151Circuit.run,
      Meta61151Inputs.bits,Meta61151Inputs.pairs,Meta61151Inputs.ports,List.append_assoc,
      Meta61151CoverNetwork.ObservedQuery,Meta61151Observations.observe,Option.elim_some,
      Meta61151Instance.Cover,Meta61151Instance.Permitted,
      Meta61151PermissionItems.permissions_iff E degree',Meta61151Incidence.fiber,and_assoc] at he ⊢
    convert he using 1 <;> congr! (config := .unfoldSameFun)
  · intro i j e
    have he := hN a x (some (Meta61151PermissionItems.observation E (.inr (i,j)),e))
    simp only [Meta61151Instance.Permitted,Meta61151PermissionItems.permissions_iff E degree'] at he
    simp only [C,PEqualNP.CircuitLowerBounds.Circuit.wires,Meta61151Circuit.run,
      Meta61151Inputs.bits,Meta61151Inputs.pairs,Meta61151Inputs.ports,List.append_assoc,
      Meta61151CoverNetwork.ObservedQuery,Meta61151PermissionItems.port_observation E degree',
      Meta61151Instance.Cover,Meta61151Instance.Permitted,
      Meta61151PermissionItems.permissions_iff E degree',Meta61151Incidence.fiber,and_assoc] at he ⊢
    convert he using 1 <;> congr! (config := .unfoldSameFun)
