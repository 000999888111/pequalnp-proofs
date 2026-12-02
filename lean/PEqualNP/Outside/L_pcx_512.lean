import Mathlib.Combinatorics.SimpleGraph.Acyclic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_512

/-- The private slots of a selector are matched in a uniquely determined order. -/
theorem selector {n : ℕ} (f : Fin n → Fin (n+1)) (hinj : Function.Injective f)
    (hedge : ∀ i, f i = i.castSucc ∨ f i = i.succ) :
    ∃ p : Fin (n+1), f = p.succAbove := by
  classical
  have mono : StrictMono f := by
    intro i j hij
    apply lt_of_le_of_ne _ (hinj.ne hij.ne)
    change (f i).val ≤ (f j).val
    have hij' : i.val < j.val := hij
    rcases hedge i with h|h <;> rcases hedge j with k|k <;> rw [h,k] <;> simp <;> omega
  have hn : ¬ Function.Surjective f := by
    intro hs
    simpa using Fintype.card_le_of_surjective f hs
  obtain ⟨p,hp⟩ := not_forall.mp hn
  have ex (i : Fin n) : ∃ j, p.succAbove j = f i := by
    change f i ∈ Set.range p.succAbove
    rw [Fin.range_succAbove]
    exact fun he => hp ⟨i,he⟩
  choose g hg using ex
  have hm : StrictMono g := fun _ _ h => (Fin.strictMono_succAbove p).lt_iff_lt.mp (by simpa only [hg] using mono h)
  have he := hm.eq_id
  exact ⟨p, funext fun i => by simpa [he] using (hg i).symm⟩

/-- In any cycle the highest vertex has two distinct neighbours of no greater height. -/
theorem forest_of_rank {V : Type*} (G : SimpleGraph V) (rank : V → ℕ)
    (unique : ∀ v a b, G.Adj v a → G.Adj v b → rank a ≤ rank v → rank b ≤ rank v → a=b) :
    G.IsAcyclic := by
  classical
  intro u w hc
  obtain ⟨v,hv,hm⟩ := w.support.toFinset.exists_max_image rank ⟨u, by simp⟩
  have hv' : v ∈ w.support := List.mem_toFinset.mp hv
  let t := w.rotate v hv'
  have ht : t.IsCycle := hc.rotate ..
  have hmax (i : ℕ) : rank (t.getVert i) ≤ rank v := by
    apply hm
    apply List.mem_toFinset.mpr
    exact (w.mem_support_rotate_iff v hv').mp (t.getVert_mem_support i)
  exact ht.snd_ne_penultimate (unique v t.snd t.penultimate (t.adj_snd ht.not_nil)
    (t.adj_penultimate ht.not_nil).symm (hmax _) (hmax _))

abbrev I (n : ℕ) := Fin (n+1)
abbrev Host (n : ℕ) := (I n × I n) ⊕ ((I n × Fin n) ⊕ (I n × I n))
abbrev slot {n : ℕ} (i j : I n) : Host n := .inl (i,j)
abbrev conn {n : ℕ} (i : I n) (k : Fin n) : Host n := .inr (.inl (i,k))
abbrev mid {n : ℕ} (i j : I n) : Host n := .inr (.inr (i,j))

def near {n : ℕ} (j : I n) (k : Fin n) : Prop := j = k.castSucc ∨ j = k.succ

theorem near_skip {n : ℕ} (p : I n) (k : Fin n) : near (p.succAbove k) k := by
  simp only [near,Fin.succAbove]; split <;> simp

def edge {n : ℕ} : Host n → Host n → Prop
  | .inl (i,j), .inr (.inl (i',k)) => i = i' ∧ near j k
  | .inl (i,j), .inr (.inr (a,b)) => i=a ∧ j=b
  | .inr (.inl (i,k)), .inl (i',j) => i=i' ∧ near j k
  | .inr (.inr (a,b)), .inr (.inr (i,j)) => a=i ∧ b=j
  | .inr (.inr (i,j)), .inl (b,a) => i=a ∧ j=b
  | _, _ => False

def wire {n : ℕ} (π : Equiv.Perm (I n)) : Host n → Host n
  | .inl (i,j) => match finSuccEquiv' (π i) j with
    | none => mid i j
    | some k => conn i k
  | .inr (.inl (j,k)) => slot j ((π.symm j).succAbove k)
  | .inr (.inr (i,j)) => if π i = j then slot j i else mid i j

def swap {n : ℕ} : Host n → Host n
  | .inr (.inr (i,j)) => mid j i
  | x => x

theorem wire_inverse {n : ℕ} (π : Equiv.Perm (I n)) (x : Host n) :
    swap (wire π.symm (swap (wire π x))) = x := by
  rcases x with ⟨i,j⟩ | (⟨j,k⟩ | ⟨i,j⟩)
  · refine Fin.succAboveCases (π i) ?_ (fun k => ?_) j
    · simp [wire,swap]
    · simp [wire,swap]
  · simp [wire,swap]
  · by_cases h : π i = j
    · subst j; simp [wire,swap]
    · have hh : π.symm j ≠ i := by simpa [Equiv.symm_apply_eq] using Ne.symm h
      simp [wire,swap,h,hh]

theorem swap_swap {n : ℕ} (x : Host n) : swap (swap x) = x := by
  rcases x with ⟨i,j⟩ | (⟨j,k⟩ | ⟨i,j⟩) <;> rfl

def lift {n : ℕ} (π : Equiv.Perm (I n)) : Equiv.Perm (Host n) where
  toFun := wire π
  invFun x := swap (wire π.symm (swap x))
  left_inv := wire_inverse π
  right_inv x := by
    have h := congrArg swap (wire_inverse π.symm (swap x))
    simpa [swap_swap] using h

theorem wire_edge {n : ℕ} (π : Equiv.Perm (I n)) (x : Host n) : edge x (wire π x) := by
  rcases x with ⟨i,j⟩ | (⟨j,k⟩ | ⟨i,j⟩)
  · refine Fin.succAboveCases (π i) ?_ (fun k => ?_) j <;> simp [wire,edge,near_skip]
  · simp [wire,edge,near_skip]
  · by_cases hh : π i=j <;> simp [wire,edge,hh]

theorem slot_hit {n : ℕ} (π : Equiv.Perm (I n)) (i j : I n) : wire π (slot i j) = mid i j ↔ π i=j := by
  refine Fin.succAboveCases (π i) ?_ (fun k => ?_) j <;> simp [wire, Fin.ne_succAbove]

theorem mid_hit {n : ℕ} (π : Equiv.Perm (I n)) (i j : I n) : wire π (mid i j) = slot j i ↔ π i=j := by
  by_cases h : π i=j <;> simp [wire,h]

theorem lift_inj {n : ℕ} : Function.Injective (@lift n) := by
  intro π ρ h; apply Equiv.ext; intro i; symm
  apply (slot_hit ρ i (π i)).mp
  change lift ρ (slot i (π i)) = _
  rw [← h]; exact (slot_hit π i _).mpr rfl


theorem edge_swap {n : ℕ} (x y : Host n) : edge x y → edge (swap y) (swap x) := by
  rcases x with ⟨i,j⟩ | (⟨j,k⟩ | ⟨i,j⟩) <;> rcases y with ⟨a,b⟩ | (⟨c,d⟩ | ⟨e,f⟩) <;>
    simp only [edge,swap] <;> tauto

theorem connectors {n : ℕ} (σ : Equiv.Perm (Host n)) (he : ∀ x, edge x (σ x)) :
    ∃ g : I n → I n, ∀ j k, σ (conn j k) = slot j ((g j).succAbove k) := by
  classical
  have aux (j : I n) (k : Fin n) : ∃ i, σ (conn j k) = slot j i ∧ near i k := by
    have hh := he (conn j k)
    rcases h : σ (conn j k) with ⟨a,b⟩ | (⟨c,d⟩ | ⟨e,f⟩) <;> rw [h] at hh
    · exact ⟨b,by rw [hh.1],hh.2⟩
    · exact False.elim hh
    · exact False.elim hh
  choose a ha hn using aux
  have hi (j) : Function.Injective (a j) := by
    intro k l h
    have t : σ (conn j k) = σ (conn j l) := by rw [ha,ha,h]
    simpa using σ.injective t
  choose g hg using fun j => selector (a j) (hi j) (hn j)
  exact ⟨g, fun j k => by rw [ha,hg]⟩

def transposer {n : ℕ} : Equiv.Perm (Host n) := ⟨swap,swap,swap_swap,swap_swap⟩

theorem decode {n : ℕ} (σ : Equiv.Perm (Host n)) (he : ∀ x, edge x (σ x)) :
    ∃ π, lift π = σ := by
  classical
  let ρ := (transposer.trans σ.symm).trans transposer
  have he' (x : Host n) : edge x (ρ x) := by
    have t := edge_swap _ _ (he (σ.symm (swap x)))
    simpa [ρ,transposer,swap_swap] using t
  obtain ⟨g,hg⟩ := connectors σ he
  obtain ⟨f,hf'⟩ := connectors ρ he'
  have hf (i k) : σ (slot i ((f i).succAbove k)) = conn i k := by
    have h := congrArg swap (hf' i k)
    change swap (swap (σ.symm (conn i k))) = slot i ((f i).succAbove k) at h
    rw [swap_swap] at h
    exact (σ.symm_apply_eq.mp h).symm
  have hsl (i : I n) : σ (slot i (f i)) = mid i (f i) := by
    have hh := he (slot i (f i))
    rcases h : σ (slot i (f i)) with ⟨a,b⟩ | (⟨c,k⟩ | ⟨e,v⟩) <;> rw [h] at hh
    · exact False.elim hh
    · obtain ⟨rfl,_⟩ := hh
      have w := σ.injective (h.trans (hf i k).symm)
      simp at w
    · obtain ⟨rfl,rfl⟩ := hh; rfl
  have hmid (i : I n) : σ (mid i (f i)) = slot (f i) i := by
    have hh := he (mid i (f i))
    rcases h : σ (mid i (f i)) with ⟨a,b⟩ | (⟨c,k⟩ | ⟨e,v⟩) <;> rw [h] at hh
    · obtain ⟨rfl,rfl⟩ := hh; rfl
    · exact False.elim hh
    · obtain ⟨rfl,rfl⟩ := hh
      have := σ.injective (h.trans (hsl i).symm)
      contradiction
  have hgf (i) : g (f i) = i := by
    by_contra bad
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm bad)
    have w := hg (f i) k
    rw [hk] at w
    have := σ.injective (w.trans (hmid i).symm)
    simp [conn,mid] at this
  have inj : Function.Injective f := fun i j h => by simpa [hgf] using congrArg g h
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have ps (j) : π.symm j = g j := by
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [π.symm_apply_apply]; exact (hgf i).symm
  refine ⟨π, Equiv.ext fun x => ?_⟩
  change wire π x = σ x
  rcases x with ⟨i,j⟩ | (⟨j,k⟩ | ⟨i,j⟩)
  · refine Fin.succAboveCases (π i) ?_ (fun k => ?_) j
    · simpa [wire] using (show σ (slot i (π i)) = mid i (π i) from hsl i).symm
    · simpa [wire] using (show σ (slot i ((π i).succAbove k)) = conn i k from hf i k).symm
  · simpa [wire,ps] using (hg j k).symm
  · by_cases hl : π i = j
    · subst j; simpa [wire] using (show σ (mid i (π i)) = slot (π i) i from hmid i).symm
    · have hh := he (mid i j)
      simp only [wire,ite_eq_right hl]
      rcases h : σ (mid i j) with ⟨a,b⟩ | (⟨c,k⟩ | ⟨e,v⟩) <;> rw [h] at hh
      · obtain ⟨rfl,rfl⟩ := hh
        have hn : i ≠ g j := by rw [← ps]; exact fun heq => hl ((π.eq_symm_apply).mp heq)
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hn
        have w := hg j k
        rw [hk] at w
        have := σ.injective (w.trans h.symm)
        simp [conn,mid] at this
      · exact False.elim hh
      · obtain ⟨rfl,rfl⟩ := hh; rfl


def side {n : ℕ} : Host n → Bool
  | .inl _ => true
  | .inr _ => false

def code {n : ℕ} : Host n ⊕ Host n → ℕ × ℕ × ℕ
  | .inl (.inl (i,j)) => (0,i.val,j.val)
  | .inl (.inr (.inl (i,k))) => (1,i.val,k.val)
  | .inl (.inr (.inr (i,j))) => (2,i.val,j.val)
  | .inr (.inl (i,j)) => (3,i.val,j.val)
  | .inr (.inr (.inl (i,k))) => (4,i.val,k.val)
  | .inr (.inr (.inr (i,j))) => (5,i.val,j.val)

theorem code_inj {n : ℕ} : Function.Injective (@code n) := by
  rintro ((⟨i,j⟩ | (⟨a,k⟩ | ⟨b,c⟩)) | (⟨e,f⟩ | (⟨g,h⟩ | ⟨l,m⟩)))
    ((⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩)) | (⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩))) <;> simp [code, Fin.ext_iff]

def height (n : ℕ) : Bool → ℕ × ℕ × ℕ → ℕ
  | true,(0,_,j) => 2*j
  | true,(4,_,k) => 2*k+1
  | true,(5,_,_) => 2*n+4
  | false,(3,_,i) => 2*i
  | false,(1,_,k) => 2*k+1
  | false,(2,_,_) => 2*n+3
  | false,(5,_,_) => 2*n+4
  | _,_ => 0

def parent : Bool → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | true,(0,i,j) => (4,i,j-1)
  | true,(4,i,k) => (0,i,k)
  | true,(5,i,j) => (0,i,j)
  | false,(3,j,i) => (1,j,i-1)
  | false,(1,j,k) => (3,j,k)
  | false,(2,i,j) => (3,j,i)
  | false,(5,i,j) => (2,i,j)
  | _,v => v

theorem parent_edge {n : ℕ} (x y : Host n) (h : edge x y) :
    let b := side x
    let u := code (Sum.inl x)
    let v := code (Sum.inr y)
    (height n b u ≤ height n b v → parent b v = u) ∧
    (height n b v ≤ height n b u → parent b u = v) := by
  rcases x with ⟨i,j⟩ | (⟨j,k⟩ | ⟨i,j⟩) <;> rcases y with ⟨a,b⟩ | (⟨c,d⟩ | ⟨e,f⟩) <;>
    simp only [edge, near] at h
  all_goals obtain ⟨rfl,h⟩ := h
  all_goals rcases h with rfl|rfl
  all_goals simp [side,code,height,parent]
  all_goals omega


theorem forest_labeled {n : ℕ} {V : Type*} (e : Host n ≃ V) (b : Bool)
    (S : Finset V) (B : Finset (V × V))
    (hs : ∀ i, i ∈ S ↔ side (e.symm i) = b)
    (hb : ∀ i j, (i,j) ∈ B ↔ edge (e.symm i) (e.symm j)) :
    (SimpleGraph.fromRel (fun v w : V ⊕ V =>
       ∃ i j, v = Sum.inl i ∧ w = Sum.inr j ∧ i ∈ S ∧ (i,j) ∈ B)).IsAcyclic := by
  classical
  let f := e.symm.sumCongr e.symm
  let key (v : V ⊕ V) := code (f v)
  let rank (v : V ⊕ V) := height n b (key v)
  apply forest_of_rank _ rank
  intro v x y hx hy dx dy
  have step (a c : V ⊕ V) (adj : (SimpleGraph.fromRel (fun v w : V ⊕ V =>
       ∃ i j, v = Sum.inl i ∧ w = Sum.inr j ∧ i ∈ S ∧ (i,j) ∈ B)).Adj a c)
       (h : rank c ≤ rank a) : parent b (key a) = key c := by
    rcases adj.2 with ⟨i,j,rfl,rfl,hi,hij⟩ | ⟨i,j,rfl,rfl,hi,hij⟩
    · have t := parent_edge _ _ ((hb i j).mp hij)
      dsimp only at t; rw [(hs i).mp hi] at t
      exact t.2 h
    · have t := parent_edge _ _ ((hb i j).mp hij)
      dsimp only at t; rw [(hs i).mp hi] at t
      exact t.1 h
  exact f.injective (code_inj ((step v x hx dx).symm.trans (step v y hy dy)))

def color {n : ℕ} : Host n → Host n → Fin 3
  | .inl (_,j), .inr (.inl (_,k)) => if j = k.castSucc then 0 else 1
  | .inr (.inl (_,k)), .inl (_,j) => if j = k.castSucc then 0 else 1
  | .inl _, .inr (.inr _) => 2
  | .inr (.inr _), .inl _ => 2
  | _,_ => 0

theorem color_swap {n : ℕ} (x y : Host n) : color (swap y) (swap x) = color x y := by
  rcases x with ⟨i,j⟩ | (⟨j,k⟩ | ⟨i,j⟩) <;> rcases y with ⟨a,b⟩ | (⟨c,d⟩ | ⟨e,f⟩) <;> rfl

theorem color_inj {n : ℕ} (x a b : Host n) (ha : edge x a) (hb : edge x b)
    (hc : color x a = color x b) : a=b := by
  rcases x with ⟨i,j⟩ | (⟨j,k⟩ | ⟨i,j⟩) <;>
    rcases a with ⟨p,q⟩ | (⟨p,q⟩ | ⟨p,q⟩) <;>
    rcases b with ⟨s,t⟩ | (⟨s,t⟩ | ⟨s,t⟩) <;>
    simp only [edge,near] at ha hb
  all_goals simp only [color] at hc
  all_goals grind [Fin.ext_iff]

theorem color_inj_right {n : ℕ} (y a b : Host n) (ha : edge a y) (hb : edge b y)
    (hc : color a y = color b y) : a=b := by
  have h := color_inj (swap y) (swap a) (swap b) (edge_swap _ _ ha) (edge_swap _ _ hb)
    (by simpa only [color_swap] using hc)
  simpa only [swap_swap] using congrArg swap h


def leftWire {n : ℕ} (i p t : I n) : Host n :=
  match finSuccEquiv' p t with
  | none => mid i t
  | some k => conn i k

def midWire {n : ℕ} (j p t : I n) : Host n :=
  if t=p then slot j t else mid t j

theorem midWire_eq {n : ℕ} (π : Equiv.Perm (I n)) (j t : I n) :
    midWire j (π.symm j) t = wire π (mid t j) := by
  simp only [midWire,wire,Equiv.eq_symm_apply]

def leftOK {n : ℕ} {V : Type*} (e : Host n ≃ V) (X : Finset (V×V)) (i j : I n) : Prop :=
  ∀ t, (e (slot i t),e (leftWire i j t)) ∈ X

def rightOK {n : ℕ} {V : Type*} (e : Host n ≃ V) (Y : Finset (V×V)) (i j : I n) : Prop :=
  (∀ k, (e (conn j k), e (slot j (i.succAbove k))) ∈ Y) ∧
  (∀ t, (e (mid t j), e (midWire j i t)) ∈ Y)

theorem local_masks {n : ℕ} {V : Type*} (e : Host n ≃ V) (π : Equiv.Perm (I n))
    (X Y : Finset (V×V)) :
    (∀ x : Host n, (e x,e (wire π x)) ∈ (if side x = true then X else Y)) ↔
    ∀ i, leftOK e X i (π i) ∧ rightOK e Y i (π i) := by
  constructor
  · intro h i
    refine ⟨fun t => h (slot i t),?_,?_⟩
    · intro k
      simpa [side,wire] using h (conn (π i) k)
    · intro t
      simpa [side,← midWire_eq] using h (mid t (π i))
  · intro h x
    rcases x with ⟨i,t⟩ | (⟨j,k⟩ | ⟨t,j⟩)
    · exact (h i).1 t
    · simpa [side,wire] using (h (π.symm j)).2.1 k
    · simpa [side,← midWire_eq] using (h (π.symm j)).2.2 t

noncomputable def allowL {n : ℕ} {V : Type*} (e : Host n ≃ V) (X : Finset (V×V)) :
    Finset (I n × I n) := by
  classical
  exact Finset.univ.filter fun a => leftOK e X a.1 a.2

noncomputable def allowR {n : ℕ} {V : Type*} (e : Host n ≃ V) (Y : Finset (V×V)) :
    Finset (I n × I n) := by
  classical
  exact Finset.univ.filter fun a => rightOK e Y a.1 a.2

def inputL {n : ℕ} {V : Type*} (e : Host n ≃ V) (x : I n × I n) : V × V :=
  (e (slot x.1 x.2),e (mid x.1 x.2))

def inputR {n : ℕ} {V : Type*} (e : Host n ≃ V) (x : I n × I n) : V × V :=
  (e (mid x.1 x.2),e (slot x.2 x.1))

theorem pins_unique {n : ℕ} {V : Type*} (e : Host n ≃ V) :
    (Function.Injective (fun a => (inputL e a).1) ∧ Function.Injective (fun a => (inputL e a).2)) ∧
    (Function.Injective (fun a => (inputR e a).1) ∧ Function.Injective (fun a => (inputR e a).2)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> rintro ⟨i,j⟩ ⟨a,b⟩ h <;> simpa [inputL,inputR,slot,mid,and_comm] using e.injective h

def pinL {n : ℕ} {V : Type*} (e : Host n ≃ V) : (I n × I n) ↪ (V×V) :=
  ⟨inputL e, fun _ _ h => (pins_unique e).1.1 (congrArg Prod.fst h)⟩

def pinR {n : ℕ} {V : Type*} (e : Host n ≃ V) : (I n × I n) ↪ (V×V) :=
  ⟨inputR e, fun _ _ h => (pins_unique e).2.1 (congrArg Prod.fst h)⟩


theorem count3 {V : Type*} [Fintype V] (P : V → Prop) [DecidablePred P] (c : V → Fin 3)
    (hi : ∀ a, P a → ∀ b, P b → c a = c b → a=b) :
    (Finset.univ.filter P).card ≤ 3 := by
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter P) (t := Finset.univ) c
    (by simp [Set.MapsTo]) (fun a ha b hb => hi a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2)
  simpa using h

def lifted {n : ℕ} {V : Type*} (e : Host n ≃ V) : Equiv.Perm (I n) ↪ Equiv.Perm V :=
  ⟨fun π => e.permCongr (lift π),e.permCongr.injective.comp lift_inj⟩

theorem lifted_at {n : ℕ} {V : Type*} (e : Host n ≃ V) (π : Equiv.Perm (I n)) (x : Host n) :
    lifted e π (e x) = e (wire π x) := by simp [lifted,Equiv.permCongr_apply,lift]

noncomputable def board {n : ℕ} {V : Type*} [Fintype V] (e : Host n ≃ V) : Finset (V×V) := by
  classical
  exact Finset.univ.filter fun a => edge (e.symm a.1) (e.symm a.2)

def slots {n : ℕ} {V : Type*} (e : Host n ≃ V) : Finset V :=
  Finset.univ.map ⟨fun a : I n × I n => e (slot a.1 a.2),(pins_unique e).1.1⟩

theorem board_mem {n : ℕ} {V : Type*} [Fintype V] (e : Host n ≃ V) (i j : V) :
    (i,j) ∈ board e ↔ edge (e.symm i) (e.symm j) := by classical simp [board]

theorem slot_mem {n : ℕ} {V : Type*} (e : Host n ≃ V) (v : V) :
    v ∈ slots e ↔ side (e.symm v) = true := by
  obtain ⟨x,rfl⟩ := e.surjective v
  rcases x with ⟨i,j⟩ | (⟨j,k⟩ | ⟨i,j⟩) <;> simp [slots,side,slot,Finset.mem_map]

theorem board_masks {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (e : Host n ≃ V)
    (X Y : Finset (V×V)) (π : Equiv.Perm (I n)) :
    (∀ v, (v,lifted e π v) ∈ (if v ∈ slots e then X else Y)) ↔
    ∀ i, (i,π i) ∈ allowL e (X ∩ (board e).filter (fun a => a.1 ∈ slots e)) ∩
      allowR e (Y ∩ (board e).filter (fun a => a.1 ∉ slots e)) := by
  let X' := X ∩ (board e).filter (fun a => a.1 ∈ slots e)
  let Y' := Y ∩ (board e).filter (fun a => a.1 ∉ slots e)
  have allchange (P : V → Prop) : (∀ v, P v) ↔ ∀ x, P (e x) :=
    ⟨fun h x => h _,fun h v => by obtain ⟨x,rfl⟩ := e.surjective v; exact h x⟩
  rw [allchange (fun v => (v,lifted e π v) ∈ (if v ∈ slots e then X else Y))]
  simp only [lifted_at]
  have h (x : Host n) :
      ((e x,e (wire π x)) ∈ (if e x ∈ slots e then X else Y)) ↔
      ((e x,e (wire π x)) ∈ (if side x = true then X' else Y')) := by
    have hb : (e x,e (wire π x)) ∈ board e := (board_mem e ..).mpr (by simp [wire_edge])
    have hs := slot_mem e (e x)
    rw [e.symm_apply_apply] at hs
    by_cases hh : side x = true <;> simp [hh,hs,X',Y',hb]
  simp_rw [h]
  rw [local_masks]
  simp [allowL,allowR,X',Y']

theorem board_perms {n : ℕ} {V : Type*} [Fintype V] (e : Host n ≃ V) (σ : Equiv.Perm V) :
    (∀ v, (v,σ v) ∈ board e) ↔ ∃ π, lifted e π = σ := by
  constructor
  · intro h
    let t := e.permCongr.symm σ
    have ht (x) : edge x (t x) := by
      simpa [t,Equiv.permCongr_symm_apply] using (board_mem e ..).mp (h (e x))
    obtain ⟨π,hπ⟩ := decode t ht
    exact ⟨π, by change e.permCongr (lift π) = σ; rw [hπ]; exact e.permCongr.apply_symm_apply σ⟩
  · rintro ⟨π,rfl⟩ v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [lifted_at,board_mem]; simpa using wire_edge π x


theorem left_degree {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (e : Host n ≃ V) (i : V) :
    (Finset.univ.filter (fun j => (i,j) ∈ board e)).card ≤ 3 := by
  apply count3 _ (fun j => color (e.symm i) (e.symm j))
  intro a ha b hb hc
  exact e.symm.injective (color_inj _ _ _ ((board_mem e ..).mp ha) ((board_mem e ..).mp hb) hc)

theorem right_degree {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (e : Host n ≃ V) (j : V) :
    (Finset.univ.filter (fun i => (i,j) ∈ board e)).card ≤ 3 := by
  apply count3 _ (fun i => color (e.symm i) (e.symm j))
  intro a ha b hb hc
  exact e.symm.injective (color_inj_right _ _ _ ((board_mem e ..).mp ha) ((board_mem e ..).mp hb) hc)

theorem ports {n : ℕ} {V : Type*} [Fintype V] (e : Host n ≃ V) (a : I n×I n) :
    pinL e a ∈ board e ∧ pinR e a ∈ board e ∧ (pinL e a).1 ∈ slots e ∧ (pinR e a).1 ∉ slots e := by
  obtain ⟨i,j⟩ := a
  change (e (slot i j),e (mid i j)) ∈ _ ∧ (e (mid i j),e (slot j i)) ∈ _ ∧ e (slot i j) ∈ slots e ∧ e (mid i j) ∉ slots e
  simp [board_mem,slot_mem,side,edge]

theorem port_hits {n : ℕ} {V : Type*} (e : Host n ≃ V) (π : Equiv.Perm (I n)) (a : I n×I n) :
    (lifted e π (pinL e a).1 = (pinL e a).2 ↔ π a.1 = a.2) ∧
    (lifted e π (pinR e a).1 = (pinR e a).2 ↔ π a.1 = a.2) := by
  rcases a with ⟨i,j⟩
  change (lifted e π (e (slot i j)) = e (mid i j) ↔ π i=j) ∧ (lifted e π (e (mid i j)) = e (slot j i) ↔ π i=j)
  simp [lifted_at,slot_hit,mid_hit]

open scoped Classical in
theorem port_inj {n : ℕ} {V : Type*} (e : Host n ≃ V) (a : (I n×I n) ↪ (V×V))
    (ha : a ∈ ({pinL e,pinR e} : Finset ((I n×I n) ↪ (V×V)))) :
    Function.Injective (fun x => (a x).1) ∧ Function.Injective (fun x => (a x).2) := by
  classical
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact (pins_unique e).1
  · exact (pins_unique e).2

end PEqualNP.Outside.L_pcx_512

open PEqualNP.Outside.L_pcx_512 in
theorem PEqualNP.Outside.L_pcx_512 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let N := 3*n*n-n
  let E := Fin n × Fin n
  let H := Fin N × Fin N
  ∃ (B : Finset H) (A : Finset (Fin N)) (p q : E ↪ H)
    (lift : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin N))
    (allowL allowR : Finset H → Finset E),
    let forest := fun S : Finset (Fin N) =>
      (SimpleGraph.fromRel (fun v w : Fin N ⊕ Fin N =>
        ∃ i j, v = Sum.inl i ∧ w = Sum.inr j ∧ i ∈ S ∧ (i,j) ∈ B)).IsAcyclic
    let hit := fun (σ : Equiv.Perm (Fin N)) (e : H) => σ e.1 = e.2
    A.card = n*n ∧ forest A ∧ forest (Finset.univ \ A) ∧
    (∀ i : Fin N, (Finset.univ.filter (fun j => (i,j) ∈ B)).card ≤ 3) ∧
    (∀ j : Fin N, (Finset.univ.filter (fun i => (i,j) ∈ B)).card ≤ 3) ∧
    (∀ e, p e ∈ B ∧ q e ∈ B ∧ (p e).1 ∈ A ∧ (q e).1 ∉ A) ∧
    (∀ a ∈ ({p,q} : Finset (E ↪ H)),
      Function.Injective (fun e => (a e).1) ∧ Function.Injective (fun e => (a e).2)) ∧
    (∀ σ, (∀ i, (i,σ i) ∈ B) ↔ ∃ π, lift π = σ) ∧
    (∀ π e, (hit (lift π) (p e) ↔ π e.1 = e.2) ∧
      (hit (lift π) (q e) ↔ π e.1 = e.2)) ∧
    ∀ (X Y : Finset H) π,
      (∀ i, (i,lift π i) ∈ (if i ∈ A then X else Y)) ↔
      ∀ i, (i,π i) ∈ allowL (X ∩ B.filter (fun e => e.1 ∈ A)) ∩
        allowR (Y ∩ B.filter (fun e => e.1 ∉ A)) := by
  classical
  intro n
  cases n with
  | zero =>
    let idp := Function.Embedding.refl (Fin 0 × Fin 0)
    let idl := Function.Embedding.refl (Equiv.Perm (Fin 0))
    refine ⟨∅,∅,idp,idp,idl,fun _ => ∅,fun _ => ∅,?_⟩
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro v; cases v with
      | inl i => exact Fin.elim0 i
      | inr i => exact Fin.elim0 i
    · intro v; cases v with
      | inl i => exact Fin.elim0 i
      | inr i => exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro j; exact Fin.elim0 j
    · intro x; exact Fin.elim0 x.1
    · intro a _; exact ⟨fun i _ _ => Fin.elim0 i.1,fun i _ _ => Fin.elim0 i.1⟩
    · intro σ; exact ⟨fun _ => ⟨σ,rfl⟩,fun _ i => Fin.elim0 i⟩
    · intro π x; exact Fin.elim0 x.1
    · intro X Y π; exact ⟨fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ n =>
    let N := 3*(n+1)*(n+1)-(n+1)
    have card : Fintype.card (Host n) = N := by
      simp [Host,I,Fintype.card_prod,N]
      apply Nat.eq_sub_of_add_eq
      ring
    let e : Host n ≃ Fin N := Fintype.equivFinOfCardEq card
    refine ⟨board e, slots e, pinL e, pinR e, lifted e, allowL e, allowR e, ?_⟩
    refine ⟨?_,?_,?_,?_,?_,ports e,?_,board_perms e,port_hits e,?_⟩
    · simp [slots,I,Fintype.card_prod]
    · exact forest_labeled e true _ _ (slot_mem e) (board_mem e)
    · apply forest_labeled e false _ _ _ (board_mem e)
      intro i; simp [slot_mem]
    · intro i; convert left_degree e i using 1; congr!
    · intro j; convert right_degree e j using 1; congr!
    · intro a ha; apply port_inj e a; simpa only [Finset.mem_insert,Finset.mem_singleton] using ha
    · intro X Y π; convert board_masks e X Y π using 1 <;> congr!

