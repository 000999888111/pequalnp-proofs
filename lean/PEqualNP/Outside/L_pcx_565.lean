import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace PEqualNP.Outside.L_pcx_565

namespace RoundTwo.SignedPatterns
open Finset
open scoped BigOperators

section Mixing
variable {α : Type*} [Fintype α] [DecidableEq α]

def mix (s a b : Finset α) : Finset α :=
  ((a ∩ b) ∩ s) ∪ ((a ∪ b) \ s)

theorem mem_mix {s a b : Finset α} {u : α} :
    u ∈ mix s a b ↔ (if u ∈ s then u ∈ a ∧ u ∈ b else u ∈ a ∨ u ∈ b) := by
  by_cases h : u ∈ s <;> simp [mix,h]

theorem fixed_mem {s a b : Finset α} {u : α} (h : u ∈ a ↔ u ∈ b) :
    u ∈ mix s a b ↔ u ∈ a := by
  by_cases hs : u ∈ s <;> simp [mem_mix,hs,h]

def Covers (g : Finset (α × α)) (c : Finset α) : Prop :=
  ∀ e ∈ g, e.1 ∈ c ∨ e.2 ∈ c

theorem mix_covers (g : Finset (α × α)) (d s a b : Finset α)
    (bip : ∀ e ∈ g, e.1 ∉ d → e.2 ∉ d → (e.1 ∈ s ↔ e.2 ∉ s))
    (fixed : ∀ u ∈ d, u ∈ a ↔ u ∈ b) (ha : Covers g a) (hb : Covers g b) :
    Covers g (mix s a b) := by
  intro e he
  have aa := ha e he
  have bb := hb e he
  rw [mem_mix,mem_mix]
  by_cases hx : e.1 ∈ d
  · have h := fixed _ hx
    split_ifs <;> tauto
  by_cases hy : e.2 ∈ d
  · have h := fixed _ hy
    split_ifs <;> tauto
  have h := bip e he hx hy
  split_ifs <;> tauto

theorem mix_weight (s a b : Finset α) (w : α → Nat) :
    (mix s a b).sum w + (mix (univ \ s) a b).sum w = a.sum w + b.sum w := by
  classical
  have expand (t : Finset α) : t.sum w = ∑ i : α, (if i ∈ t then w i else 0) := by
    simp [← Finset.sum_filter]
  rw [expand (mix s a b),expand (mix (univ \ s) a b),expand a,expand b]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [mem_mix,hs,ha,hb]

def Selected (g : Finset (α × α)) (w : α → Nat) (inc exc c : Finset α) : Prop :=
  Covers g c ∧ (∀ b, Covers g b → c.sum w ≤ b.sum w) ∧ inc ⊆ c ∧ Disjoint exc c

theorem selected_mix (g : Finset (α × α)) (w : α → Nat) (d s inc exc a b : Finset α)
    (bip : ∀ e ∈ g, e.1 ∉ d → e.2 ∉ d → (e.1 ∈ s ↔ e.2 ∉ s))
    (fixed : a ∩ d = b ∩ d) (ha : Selected g w inc exc a) (hb : Selected g w inc exc b) :
    Selected g w inc exc (mix s a b) ∧ mix s a b ∩ d = a ∩ d := by
  classical
  have eq (u) (hu : u ∈ d) : u ∈ a ↔ u ∈ b := by
    simpa [hu] using Finset.ext_iff.mp fixed u
  have hc := mix_covers g d s a b bip eq ha.1 hb.1
  have hd := mix_covers g d (univ \ s) a b (by
    intro e he hx hy
    have h := bip e he hx hy
    simp only [mem_sdiff,mem_univ,true_and,not_not]
    tauto) eq ha.1 hb.1
  have sum := mix_weight s a b w
  have ma := ha.2.1 _ hc
  have mb := hb.2.1 _ hd
  refine ⟨⟨hc,?_,?_,?_⟩,?_⟩
  · intro c h
    have bound := ha.2.1 c h
    omega
  · intro u hu
    have x := ha.2.2.1 hu
    have y := hb.2.2.1 hu
    rw [mem_mix]
    split_ifs <;> tauto
  · rw [Finset.disjoint_left]
    intro u hu
    have x := Finset.disjoint_left.mp ha.2.2.2 hu
    have y := Finset.disjoint_left.mp hb.2.2.2 hu
    rw [mem_mix]
    split_ifs <;> tauto
  · ext u
    by_cases hu : u ∈ d
    · simp [hu,fixed_mem (s := s) (eq u hu)]
    · simp [hu]
end Mixing

theorem pattern_total {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (pats : Finset α) (v : α → Finset β) (charged : Finset α) (small large : Nat)
    (hsub : charged ⊆ pats)
    (hs : ∀ z ∈ pats, z ∉ charged → (v z).card ≤ small)
    (hl : ∀ z ∈ charged, (v z).card ≤ large) :
    (∑ t : β, (pats.filter (fun z => t ∈ v z)).card) ≤
      (pats.card-charged.card)*small + charged.card*large := by
  classical
  calc
    _ = ∑ t : β, ∑ z ∈ pats, (if t ∈ v z then 1 else 0) := by
      simp [← Finset.sum_filter]
    _ = ∑ z ∈ pats, ∑ t : β, (if t ∈ v z then 1 else 0) := Finset.sum_comm
    _ = ∑ z ∈ pats, (v z).card := by simp [← Finset.sum_filter]
    _ = (∑ z ∈ pats \ charged, (v z).card) + (∑ z ∈ charged, (v z).card) :=
      (Finset.sum_sdiff hsub).symm
    _ ≤ (∑ _z ∈ pats \ charged, small) + ∑ _z ∈ charged, large :=
      Nat.add_le_add (Finset.sum_le_sum (fun i hi =>
        hs i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)) (Finset.sum_le_sum hl)
    _ = _ := by simp [Finset.card_sdiff_of_subset hsub]

theorem changed_ports {α V : Type*} [DecidableEq α] (s d a b : Finset α)
    (ports : V × V → α) (f g : V → V)
    (fa : ∀ i j, ports (i,j) ∈ a ↔ f i = j)
    (gb : ∀ i j, ports (i,j) ∈ b ↔ g i = j)
    (frozen : ∀ u ∈ d, u ∈ a ↔ u ∈ b)
    (up : ∀ u ∈ s, u ∈ a → u ∈ b)
    (down : ∀ u ∉ s, u ∈ b → u ∈ a) :
    ∀ i, f i ≠ g i → ports (i,f i) ∉ s \ d ∧ ports (i,g i) ∈ s \ d := by
  intro i diff
  have oldA := (fa i (f i)).mpr rfl
  have newB := (gb i (g i)).mpr rfl
  have oldB : ports (i,f i) ∉ b := fun h => diff ((gb _ _).mp h).symm
  have newA : ports (i,g i) ∉ a := fun h => diff ((fa _ _).mp h)
  refine ⟨fun h => oldB (up _ (Finset.mem_sdiff.mp h).1 oldA),Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
  · by_contra h
    exact newA (down _ h newB)
  · intro h
    exact newA ((frozen _ h).mpr newB)

theorem variable_rows_bound {n x : Nat} (p m : Finset (Fin n × Fin n))
    (f g : Fin n → Fin n) (hm : m = p ∨ m = univ \ p)
    (h : ∀ i, f i ≠ g i → (i,f i) ∉ p ∧ (i,g i) ∈ p)
    (hf : x < (univ.filter fun i => (i,f i) ∉ m).card)
    (hg : x < (univ.filter fun i => (i,g i) ∉ m).card) :
    (univ.filter (fun i => f i ≠ g i)).card < n-x := by
  classical
  let moved := univ.filter (fun i => f i ≠ g i)
  have count (v : Fin n → Fin n) (hx : x < (univ.filter fun i => (i,v i) ∉ m).card)
      (always : ∀ i ∈ moved, (i,v i) ∈ m) : moved.card < n-x := by
    let missed := univ.filter (fun i => (i,v i) ∉ m)
    have hd : Disjoint moved missed := by
      rw [Finset.disjoint_left]
      exact fun i hi hj => (Finset.mem_filter.mp hj).2 (always i hi)
    have hc : (moved ∪ missed).card ≤ n := by
      simpa using Finset.card_le_univ (moved ∪ missed)
    rw [Finset.card_union_of_disjoint hd] at hc
    change x < missed.card at hx
    omega
  rcases hm with rfl | rfl
  · exact count g hg (fun i hi => (h i (Finset.mem_filter.mp hi).2).2)
  · exact count f hf (fun i hi => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,(h i (Finset.mem_filter.mp hi).2).1⟩)

end RoundTwo.SignedPatterns

namespace RoundTwo.LatticeCoordinates
open Finset

theorem isolate {α : Type*} [DecidableEq α] (family : Finset (Finset α)) (i : α)
    (join : ∀ a ∈ family, ∀ b ∈ family, a ∪ b ∈ family)
    (meet : ∀ a ∈ family, ∀ b ∈ family, a ∩ b ∈ family)
    (zero : ∃ s ∈ family, i ∉ s) (one : ∃ s ∈ family, i ∈ s) :
    ∃ a ∈ family, ∃ b ∈ family, a ⊆ b ∧
      ∀ j, j ∈ b \ a ↔ ∀ s ∈ family, (j ∈ s ↔ i ∈ s) := by
  classical
  let no := family.filter (fun s => i ∉ s)
  let yes := family.filter (fun s => i ∈ s)
  have hn : no.Nonempty := by simpa [no,Finset.filter_nonempty_iff] using zero
  have hy : yes.Nonempty := by simpa [yes,Finset.filter_nonempty_iff] using one
  let a := no.sup' hn id
  let c := yes.inf' hy id
  have ha : a ∈ family := Finset.sup'_mem (↑family) join no hn id
    (fun s hs => (Finset.mem_filter.mp hs).1)
  have hc : c ∈ family := Finset.inf'_mem (↑family) meet yes hy id
    (fun s hs => (Finset.mem_filter.mp hs).1)
  refine ⟨a,ha,a ∪ c,join _ ha _ hc,Finset.subset_union_left,?_⟩
  intro j
  have ma : j ∈ a ↔ ∃ s ∈ family, i ∉ s ∧ j ∈ s := by
    simp [a,no,Finset.mem_sup',and_assoc]
  have mc : j ∈ c ↔ ∀ s ∈ family, i ∈ s → j ∈ s := by
    simp [c,yes,Finset.mem_inf']
  rw [Finset.mem_sdiff,Finset.mem_union,ma,mc]
  constructor
  · rintro ⟨poss,hno⟩ s hs
    have hyes := poss.resolve_left hno
    exact ⟨fun h => by_contra (fun hn => hno ⟨s,hs,hn,h⟩),hyes s hs⟩
  · intro eq
    refine ⟨Or.inr (fun s hs => (eq s hs).mpr),?_⟩
    rintro ⟨s,hs,no,yes⟩
    exact no ((eq s hs).mp yes)

def signature {α : Type*} [DecidableEq α] (f : Finset (Finset α)) (i : α) :
    Finset (Finset α) := f.filter (fun s => i ∈ s)

def types {α : Type*} [Fintype α] [DecidableEq α] (f : Finset (Finset α)) :
    Finset (Finset (Finset α)) :=
  (univ.image (signature f)).filter (fun t => t.Nonempty ∧ t ≠ f)

theorem cardinal_of_types {α : Type*} [Fintype α] [DecidableEq α] (f : Finset (Finset α)) :
    f.card ≤ 2^(types f).card := by
  classical
  let enc (s : Finset α) := (types f).filter (fun t => s ∈ t)
  have inj : Set.InjOn enc (↑f : Set (Finset α)) := by
    intro a ha b hb eq
    ext i
    by_cases ht : signature f i ∈ types f
    · have imp (s : Finset α) (hs : s ∈ f) : signature f i ∈ enc s ↔ i ∈ s := by
        change (signature f i ∈ (types f).filter (fun t => s ∈ t)) ↔ i ∈ s
        exact ⟨fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2,
          fun h => Finset.mem_filter.mpr ⟨ht,Finset.mem_filter.mpr ⟨hs,h⟩⟩⟩
      exact (imp a ha).symm.trans ((Finset.ext_iff.mp eq (signature f i)).trans (imp b hb))
    · have impossible (x y : Finset α) (hx : x ∈ f) (hy : y ∈ f) (xi : i ∈ x) (yi : i ∉ y) :
          False := by
        apply ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_,?_⟩
        · exact ⟨x,Finset.mem_filter.mpr ⟨hx,xi⟩⟩
        · intro same
          have ym : y ∈ signature f i := same.symm ▸ hy
          exact yi (Finset.mem_filter.mp ym).2
      exact ⟨fun x => by_contra (impossible a b ha hb x),
        fun y => by_contra (impossible b a hb ha y)⟩
  calc
    f.card = (f.image enc).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ (types f).powerset.card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    _ = _ := Finset.card_powerset _

theorem blocks_bound {α : Type*} [DecidableEq α] (t : Finset α) (exception : α)
    (cost : α → Nat) (v : Nat) (budget : t.sum cost ≤ v)
    (ordinary : ∀ j ∈ t, j ≠ exception → 3 ≤ cost j)
    (exceptional : exception ∈ t → 2 ≤ cost exception) : t.card ≤ (v+1)/3 := by
  classical
  by_cases h : exception ∈ t
  · have low : (t.erase exception).card * 3 ≤ (t.erase exception).sum cost := by
      calc _ = ∑ _i ∈ t.erase exception, 3 := by simp
           _ ≤ _ := Finset.sum_le_sum (fun i hi => ordinary i
              (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1)
    have total : (t.erase exception).sum cost + cost exception = t.sum cost :=
      Finset.sum_erase_add t cost h
    have size := Finset.card_erase_add_one h
    have extra := exceptional h
    omega
  · have low : t.card * 3 ≤ t.sum cost := by
      calc _ = ∑ _i ∈ t, 3 := by simp
           _ ≤ _ := Finset.sum_le_sum (fun i hi =>
             ordinary i hi (fun e => h (e ▸ hi)))
    omega

def changed {V : Type*} [Fintype V] [DecidableEq V] (f g : Equiv.Perm V) : Finset V :=
  univ.filter (fun i => f i ≠ g i)

theorem changed_eq_support {V : Type*} [Fintype V] [DecidableEq V] (f g : Equiv.Perm V) :
    changed f g = (f⁻¹ * g).support := by
  ext i
  simp only [changed,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.Perm.mem_support,
    Equiv.Perm.mul_apply]
  constructor
  · intro hn h
    exact hn (by simpa using (congrArg f h).symm)
  · intro hn h
    apply hn
    rw [← h]
    simp

theorem changed_at_least_two {V : Type*} [Fintype V] [DecidableEq V]
    (f g : Equiv.Perm V) (h : f ≠ g) : 2 ≤ (changed f g).card := by
  rw [changed_eq_support]
  apply Equiv.Perm.one_lt_card_support_of_ne_one
  intro eq
  apply h
  simpa using (congrArg (fun p => f*p) eq).symm

theorem changed_two_switches_sign {V : Type*} [Fintype V] [DecidableEq V]
    (f g : Equiv.Perm V) (h : (changed f g).card = 2) :
    Equiv.Perm.sign f ≠ Equiv.Perm.sign g := by
  rw [changed_eq_support] at h
  have sign := (Equiv.Perm.card_support_eq_two.mp h).sign_eq
  intro eq
  rw [map_mul,map_inv,eq,inv_mul_cancel] at sign
  exact (by decide : (1 : ℤˣ) ≠ -1) sign

theorem signature_eq_iff {α : Type*} [DecidableEq α] (f : Finset (Finset α)) (i j : α) :
    signature f i = signature f j ↔ ∀ s ∈ f, (i ∈ s ↔ j ∈ s) := by
  constructor
  · intro eq s hs
    simpa [signature,hs] using Finset.ext_iff.mp eq s
  · intro h
    ext s
    by_cases hs : s ∈ f <;> simp [signature,hs,h]

def variableRows {V : Type*} [Fintype V] [DecidableEq V] (f : Finset (Finset (Option V))) :=
  (univ : Finset V).filter (fun i => signature f (some i) ∈ types f)

theorem signed_family_bound {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset (Finset (Option V))) (perm : Finset (Option V) → Equiv.Perm V)
    (join : ∀ a ∈ f, ∀ b ∈ f, a ∪ b ∈ f)
    (meet : ∀ a ∈ f, ∀ b ∈ f, a ∩ b ∈ f)
    (faith : ∀ a ∈ f, ∀ b ∈ f, perm a = perm b → a = b)
    (rows : ∀ a ∈ f, ∀ b ∈ f, a ⊆ b → ∀ j, perm a j ≠ perm b j ↔ some j ∈ b \ a)
    (flag : ∀ a ∈ f, ∀ b ∈ f, a ⊆ b →
      Equiv.Perm.sign (perm a) ≠ Equiv.Perm.sign (perm b) → none ∈ b \ a) :
    f.card ≤ 2^(((variableRows f).card+1)/3) := by
  classical
  let cost (t : Finset (Finset (Option V))) := (univ.filter (fun j => signature f (some j) = t)).card
  have budget : (types f).sum cost = (variableRows f).card :=
    Finset.sum_card_fiberwise_eq_card_filter univ (types f) (fun j => signature f (some j))
  have info (t) (ht : t ∈ types f) : 2 ≤ cost t ∧ (cost t = 2 → signature f none = t) := by
    obtain ⟨im,ne,proper⟩ := Finset.mem_filter.mp ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp im
    have zero : ∃ s ∈ f, i ∉ s := by
      by_contra! h
      apply proper
      ext s
      exact ⟨fun hi => (Finset.mem_filter.mp hi).1,fun hs => Finset.mem_filter.mpr ⟨hs,h s hs⟩⟩
    obtain ⟨s,hs⟩ := ne
    obtain ⟨a,ha,b,hb,hab,single⟩ := isolate f i join meet zero
      ⟨s,(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp hs).2⟩
    have same (j) : j ∈ b \ a ↔ signature f j = signature f i :=
      (single j).trans (signature_eq_iff f j i).symm
    have neq : a ≠ b := by
      intro eq
      have inside := (same i).mpr rfl
      simp [eq] at inside
    have pdiff : perm a ≠ perm b := fun e => neq (faith a ha b hb e)
    have seteq : changed (perm a) (perm b) =
        univ.filter (fun j => signature f (some j) = signature f i) := by
      ext j
      simpa only [changed,Finset.mem_filter,Finset.mem_univ,true_and] using
        (rows a ha b hb hab j).trans (same (some j))
    have card : (changed (perm a) (perm b)).card = cost (signature f i) := congrArg Finset.card seteq
    refine ⟨card ▸ changed_at_least_two _ _ pdiff,?_⟩
    intro htwo
    exact (same none).mp (flag a ha b hb hab (changed_two_switches_sign _ _ (card.trans htwo)))
  have bound := blocks_bound (types f) (signature f none) cost (variableRows f).card budget.le
    (fun j hj hne => by
      obtain ⟨low,exactly⟩ := info j hj
      have hn : cost j ≠ 2 := fun h => hne (exactly h).symm
      omega) (fun he => (info _ he).1)
  exact (cardinal_of_types f).trans (Nat.pow_le_pow_right (by decide) bound)

end RoundTwo.LatticeCoordinates

namespace RoundTwo.SignedPatterns
open Finset RoundTwo.LatticeCoordinates

private theorem binary_equal {α : Type*} {a b lo hi : α} (left : a = lo ∨ a = hi)
    (right : b = lo ∨ b = hi) : (a = hi ↔ b = hi) ↔ a = b := by grind

private theorem forward_change {a b eq : Prop} (h : (a ↔ b) ↔ eq) (mono : a → b) :
    ¬eq ↔ b ∧ ¬a := by tauto

theorem lattice_extremes {α : Type*} [DecidableEq α] (f : Finset (Finset α))
    (nonempty : f.Nonempty) (join : ∀ a ∈ f, ∀ b ∈ f, a ∪ b ∈ f)
    (meet : ∀ a ∈ f, ∀ b ∈ f, a ∩ b ∈ f) :
    ∃ lo ∈ f, ∃ hi ∈ f, ∀ a ∈ f, lo ⊆ a ∧ a ⊆ hi := by
  let lo := f.inf' nonempty id
  let hi := f.sup' nonempty id
  refine ⟨lo,Finset.inf'_mem (↑f) meet f nonempty id (fun _ h => h),
    hi,Finset.sup'_mem (↑f) join f nonempty id (fun _ h => h),?_⟩
  intro a ha
  exact ⟨Finset.inf'_le id ha,Finset.le_sup' (id : Finset α → Finset α) ha⟩

theorem visible_bound {α V : Type*} [DecidableEq α] [Fintype V] [DecidableEq V]
    (f : Finset (Finset α)) (side : Finset α) (port : Option (V × V) → α)
    (sig : Finset α → Equiv.Perm V)
    (readCell : ∀ a ∈ f, ∀ i j, port (some (i,j)) ∈ a ↔
      (if port (some (i,j)) ∈ side then sig a i = j else sig a i ≠ j))
    (readFlag : ∀ a ∈ f, port none ∈ a ↔
      (if port none ∈ side then Equiv.Perm.sign (sig a) = -1 else Equiv.Perm.sign (sig a) ≠ -1))
    (join : ∀ a ∈ f, ∀ b ∈ f, a ∪ b ∈ f) (meet : ∀ a ∈ f, ∀ b ∈ f, a ∩ b ∈ f)
    (lo hi : Finset α) (hlo : lo ∈ f) (hhi : hi ∈ f)
    (limits : ∀ a ∈ f, lo ⊆ a ∧ a ⊆ hi) :
    (f.image sig).card ≤ 2^(((changed (sig lo) (sig hi)).card+1)/3) := by
  classical
  have two (a) (ha : a ∈ f) (i : V) : sig a i = sig lo i ∨ sig a i = sig hi i := by
    have own := readCell a ha i (sig a i)
    by_cases h : port (some (i,sig a i)) ∈ side
    · have on : port (some (i,sig a i)) ∈ a := own.mpr (by simp [h])
      have top := (readCell hi hhi i (sig a i)).mp ((limits a ha).2 on)
      exact Or.inr (Eq.symm (by simpa [h] using top))
    · have off : port (some (i,sig a i)) ∉ a := fun hm => by simpa [h] using own.mp hm
      have bottom : port (some (i,sig a i)) ∉ lo := fun hm => off ((limits a ha).1 hm)
      have r := (readCell lo hlo i (sig a i))
      have same : sig lo i = sig a i := by
        by_contra e
        exact bottom (r.mpr (by simpa [h] using e))
      exact Or.inl same.symm
  let name : Option V → α := fun k => match k with
    | none => port none
    | some i => port (some (i,sig hi i))
  let code (a : Finset α) := (univ : Finset (Option V)).filter (fun k => name k ∈ a)
  let words := f.image code
  have bit (a : Finset α) (k : Option V) : k ∈ code a ↔ name k ∈ a := by simp [code]
  have same_row (a b) (ha : a ∈ f) (hb : b ∈ f) (i : V) :
      (some i ∈ code a ↔ some i ∈ code b) ↔ sig a i = sig b i := by
    rw [bit,bit]
    change (port (some (i,sig hi i)) ∈ a ↔ port (some (i,sig hi i)) ∈ b) ↔ _
    rw [readCell a ha,readCell b hb]
    have aa := two a ha i
    have bb := two b hb i
    split_ifs
    · exact binary_equal aa bb
    · simpa only [not_iff_not] using binary_equal aa bb
  have same_flag (a b) (ha : a ∈ f) (hb : b ∈ f) :
      (none ∈ code a ↔ none ∈ code b) ↔ Equiv.Perm.sign (sig a) = Equiv.Perm.sign (sig b) := by
    rw [bit,bit]
    change (port none ∈ a ↔ port none ∈ b) ↔ _
    rw [readFlag a ha,readFlag b hb]
    have aa := Int.units_eq_one_or (Equiv.Perm.sign (sig a))
    have bb := Int.units_eq_one_or (Equiv.Perm.sign (sig b))
    split_ifs
    · exact binary_equal aa bb
    · simpa only [not_iff_not] using binary_equal aa bb
  have codes_equal (a b) (ha : a ∈ f) (hb : b ∈ f) : code a = code b ↔ sig a = sig b := by
    constructor
    · intro h
      ext i
      exact (same_row a b ha hb i).mp (by rw [h])
    · intro h
      ext k
      cases k with
      | none => exact (same_flag a b ha hb).mpr (by rw [h])
      | some i => exact (same_row a b ha hb i).mpr (by rw [h])
  let pick (q) := if h : ∃ a ∈ f, code a = q then h.choose else lo
  have rep (q) (hq : q ∈ words) : pick q ∈ f ∧ code (pick q) = q := by
    have h := Finset.mem_image.mp hq
    simpa only [pick,dite_eq_left h] using h.choose_spec
  let perm (q) := sig (pick q)
  have bound := signed_family_bound words perm (by
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_image.mpr
    exact ⟨u ∪ v,join _ hu _ hv,by ext k; simp [code]⟩) (by
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_image.mpr
    exact ⟨u ∩ v,meet _ hu _ hv,by ext k; simp [code]⟩) (by
    intro a ha b hb h
    obtain ⟨ua,ea⟩ := rep a ha
    obtain ⟨ub,eb⟩ := rep b hb
    exact ea.symm.trans (((codes_equal _ _ ua ub).mpr h).trans eb)) (by
    intro a ha b hb hab j
    obtain ⟨ua,ea⟩ := rep a ha
    obtain ⟨ub,eb⟩ := rep b hb
    have r := same_row _ _ ua ub j
    rw [ea,eb] at r
    have mono : some j ∈ a → some j ∈ b := fun h => hab h
    rw [Finset.mem_sdiff]
    change (sig (pick a) j ≠ sig (pick b) j) ↔ _
    exact forward_change r mono) (by
    intro a ha b hb hab hsign
    obtain ⟨ua,ea⟩ := rep a ha
    obtain ⟨ub,eb⟩ := rep b hb
    have r := same_flag _ _ ua ub
    rw [ea,eb] at r
    change Equiv.Perm.sign (sig (pick a)) ≠ Equiv.Perm.sign (sig (pick b)) at hsign
    have mono : none ∈ a → none ∈ b := fun h => hab h
    rw [Finset.mem_sdiff]
    exact (forward_change r mono).mp hsign)
  have vars : variableRows words ⊆ changed (sig lo) (sig hi) := by
    intro i h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro fixed
    have ht := (Finset.mem_filter.mp h).2
    obtain ⟨_,nonempty,proper⟩ := Finset.mem_filter.mp ht
    obtain ⟨q,hq⟩ := nonempty
    obtain ⟨qw,iq⟩ := Finset.mem_filter.mp hq
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp qw
    have set : signature words (some i) = words := by
      ext b
      refine ⟨fun hb => (Finset.mem_filter.mp hb).1,?_⟩
      intro bw
      obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp bw
      have aa := two a ha i
      have vv := two v hv i
      have eq := (aa.elim (fun h => h.trans fixed) id).trans
        (vv.elim (fun h => h.trans fixed) id).symm
      have bitEq := (same_row a v ha hv i).mpr eq
      rw [ea,ev] at bitEq
      exact Finset.mem_filter.mpr ⟨bw,bitEq.mp iq⟩
    exact proper set
  have sub : f.image sig ⊆ words.image perm := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    have hw : code a ∈ words := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    obtain ⟨ar,er⟩ := rep _ hw
    exact Finset.mem_image.mpr ⟨code a,hw,(codes_equal _ _ ar ha).mp er⟩
  have card := Finset.card_le_card vars
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (bound.trans
    (Nat.pow_le_pow_right (by decide) (by omega))))

end RoundTwo.SignedPatterns

namespace RoundTwo.SignedPatterns
open Finset RoundTwo.LatticeCoordinates

def orient {α : Type*} [Fintype α] [DecidableEq α] (side a : Finset α) :=
  (side ∩ a) ∪ ((univ \ side) \ a)

theorem mem_orient {α : Type*} [Fintype α] [DecidableEq α] (s a : Finset α) (u : α) :
    u ∈ orient s a ↔ (if u ∈ s then u ∈ a else u ∉ a) := by
  by_cases h : u ∈ s <;> simp [orient,h]

@[simp] theorem orient_twice {α : Type*} [Fintype α] [DecidableEq α] (s a : Finset α) :
    orient s (orient s a) = a := by
  ext u
  by_cases h : u ∈ s <;> simp [mem_orient,h]

theorem orient_meet {α : Type*} [Fintype α] [DecidableEq α] (s a b : Finset α) :
    orient s (mix s a b) = orient s a ∩ orient s b := by
  ext u
  by_cases h : u ∈ s <;> simp [mem_orient,mem_mix,h]

theorem orient_join {α : Type*} [Fintype α] [DecidableEq α] (s a b : Finset α) :
    orient s (mix (univ \ s) a b) = orient s a ∪ orient s b := by
  ext u
  by_cases h : u ∈ s <;> simp [mem_orient,mem_mix,h] <;> tauto

theorem raw_fiber_bound {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    (f : Finset (Finset α)) (side d : Finset α) (port : Option (V × V) → α)
    (perm : Finset α → Equiv.Perm V) (live : f.Nonempty)
    (readCell : ∀ a ∈ f, ∀ i j, port (some (i,j)) ∈ a ↔ perm a i = j)
    (readFlag : ∀ a ∈ f, port none ∈ a ↔ Equiv.Perm.sign (perm a) = -1)
    (fixed : ∀ a ∈ f, ∀ b ∈ f, ∀ u ∈ d, u ∈ a ↔ u ∈ b)
    (join : ∀ a ∈ f, ∀ b ∈ f, mix (univ \ side) a b ∈ f)
    (meet : ∀ a ∈ f, ∀ b ∈ f, mix side a b ∈ f) :
    ∃ a ∈ f, ∃ b ∈ f,
      (f.image perm).card ≤ 2^(((changed (perm a) (perm b)).card+1)/3) ∧
      ∀ i, perm a i ≠ perm b i →
        port (some (i,perm a i)) ∉ side \ d ∧ port (some (i,perm b i)) ∈ side \ d := by
  classical
  let g := f.image (orient side)
  let sig (w) := perm (orient side w)
  have invert (w) (hw : w ∈ g) : orient side w ∈ f := by
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hw
    simpa using hc
  have gj : ∀ a ∈ g, ∀ b ∈ g, a ∪ b ∈ g := by
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,join _ hc _ hv,orient_join _ _ _⟩
  have gm : ∀ a ∈ g, ∀ b ∈ g, a ∩ b ∈ g := by
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,meet _ hc _ hv,orient_meet _ _ _⟩
  have glive : g.Nonempty := by
    obtain ⟨a,ha⟩ := live
    exact ⟨orient side a,Finset.mem_image_of_mem _ ha⟩
  obtain ⟨lo,hlo,hi,hhi,lim⟩ := lattice_extremes g glive gj gm
  have bound := visible_bound g side port sig (by
    intro a ha i j
    have h := readCell _ (invert _ ha) i j
    rw [mem_orient] at h
    change _ ↔ (if _ then perm (orient side a) i = j else perm (orient side a) i ≠ j)
    split_ifs at * <;> tauto) (by
    intro a ha
    have h := readFlag _ (invert _ ha)
    rw [mem_orient] at h
    change _ ↔ (if _ then Equiv.Perm.sign (perm (orient side a)) = -1
      else Equiv.Perm.sign (perm (orient side a)) ≠ -1)
    split_ifs at * <;> tauto) gj gm lo hi hlo hhi lim
  have image_eq : g.image sig = f.image perm := by
    ext q
    simp [g,sig,Finset.mem_image]
  rw [image_eq] at bound
  refine ⟨orient side lo,invert _ hlo,orient side hi,invert _ hhi,bound,?_⟩
  apply changed_ports side d _ _ (fun e => port (some e)) _ _
    (readCell _ (invert _ hlo)) (readCell _ (invert _ hhi)) (fixed _ (invert _ hlo) _ (invert _ hhi))
  · intro u hu on
    have old : u ∈ lo := by simpa [mem_orient,hu] using on
    simpa [mem_orient,hu] using (lim _ hlo).2 old
  · intro u hu on
    have new : u ∉ hi := by simpa [mem_orient,hu] using on
    have old : u ∉ lo := fun h => new ((lim _ hlo).2 h)
    simpa [mem_orient,hu] using old

end RoundTwo.SignedPatterns

namespace RoundTwo.SignedPatterns
open Finset RoundTwo.LatticeCoordinates

def Reads {α V : Type*} [DecidableEq α] [Fintype V] [DecidableEq V]
    (p : Option (V × V) → α) (a : Finset α) (f : Equiv.Perm V) : Prop :=
  (∀ i j, p (some (i,j)) ∈ a ↔ f i = j) ∧ (p none ∈ a ↔ Equiv.Perm.sign f = -1)

theorem read_unique {α V : Type*} [DecidableEq α] [Fintype V] [DecidableEq V]
    {p : Option (V × V) → α} {a : Finset α} {f g : Equiv.Perm V}
    (hf : Reads p a f) (hg : Reads p a g) : f = g := by
  ext i
  exact (hf.1 i (g i)).mp ((hg.1 i (g i)).mpr rfl)

noncomputable def fiber {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    (g : Finset (α × α)) (w : α → Nat) (p : Option (V × V) → α)
    (inc exc d z : Finset α) : Finset (Equiv.Perm V) := by
  classical
  exact univ.filter (fun f => ∃ a, Selected g w inc exc a ∧ a ∩ d = z ∧ Reads p a f)

theorem host_endpoints {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    (g : Finset (α × α)) (w : α → Nat) (p : Option (V × V) → α)
    (inc exc d s z : Finset α)
    (bip : ∀ e ∈ g, e.1 ∉ d → e.2 ∉ d → (e.1 ∈ s ↔ e.2 ∉ s))
    (reads : ∀ a, Selected g w inc exc a → ∃ f, Reads p a f)
    (live : ∃ a, Selected g w inc exc a ∧ a ∩ d = z) :
    ∃ a ∈ fiber g w p inc exc d z, ∃ b ∈ fiber g w p inc exc d z,
      (fiber g w p inc exc d z).card ≤ 2^(((changed a b).card+1)/3) ∧
      ∀ i, a i ≠ b i → p (some (i,a i)) ∉ s \ d ∧ p (some (i,b i)) ∈ s \ d := by
  classical
  let covers := univ.filter (fun a => Selected g w inc exc a ∧ a ∩ d = z)
  let perm (a) := if h : Selected g w inc exc a then (reads a h).choose else 1
  have read (a) (ha : a ∈ covers) : Reads p a (perm a) := by
    have h := (Finset.mem_filter.mp ha).2.1
    simpa only [perm,dite_eq_left h] using (reads a h).choose_spec
  have closure (side : Finset α)
      (b : ∀ e ∈ g, e.1 ∉ d → e.2 ∉ d → (e.1 ∈ side ↔ e.2 ∉ side)) :
      ∀ a ∈ covers, ∀ c ∈ covers, mix side a c ∈ covers := by
    intro a ha c hc
    obtain ⟨sa,za⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨sc,zc⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨good,same⟩ := selected_mix g w d side inc exc a c b (za.trans zc.symm) sa sc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good,same.trans za⟩
  have both := raw_fiber_bound covers s d p perm (by
    obtain ⟨a,h⟩ := live
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    (fun a ha => (read a ha).1) (fun a ha => (read a ha).2) (by
    intro a ha c hc u hu
    have eq := ((Finset.mem_filter.mp ha).2.2).trans ((Finset.mem_filter.mp hc).2.2).symm
    simpa [hu] using Finset.ext_iff.mp eq u) (closure _ (by
    intro e he hx hy
    have h := bip e he hx hy
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
    tauto)) (closure s bip)
  have image_eq : fiber g w p inc exc d z = covers.image perm := by
    ext f
    constructor
    · intro hf
      obtain ⟨a,sa,za,ra⟩ := (Finset.mem_filter.mp hf).2
      have ac : a ∈ covers := Finset.mem_filter.mpr ⟨Finset.mem_univ _,sa,za⟩
      exact Finset.mem_image.mpr ⟨a,ac,read_unique (read a ac) ra⟩
    · intro hf
      obtain ⟨a,ac,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨sa,za⟩ := (Finset.mem_filter.mp ac).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,sa,za,read a ac⟩
  rw [image_eq]
  obtain ⟨a,ha,b,hb,size,ports⟩ := both
  exact ⟨perm a,Finset.mem_image_of_mem _ ha,perm b,Finset.mem_image_of_mem _ hb,size,ports⟩

theorem signed_tallies {α : Type*} [DecidableEq α] {n x : Nat}
    (pats : Finset α) (v : α → Finset (Equiv.Perm (Fin n)))
    (p m : Finset (Fin n × Fin n)) (hm : m = p ∨ m = univ \ p)
    (endpoints : ∀ z ∈ pats, ∃ a ∈ v z, ∃ b ∈ v z,
      (v z).card ≤ 2^(((changed a b).card+1)/3) ∧
      ∀ i, a i ≠ b i → (i,a i) ∉ p ∧ (i,b i) ∈ p) :
    let r := univ.filter (fun f : Equiv.Perm (Fin n) =>
      (univ.filter (fun i => (i,f i) ∉ m)).card ≤ x)
    let q := (pats.filter (fun z => ∃ f ∈ r, f ∈ v z)).card
    (∑ f : Equiv.Perm (Fin n), (pats.filter (fun z => f ∈ v z)).card) ≤
      (pats.card-q)*2^((n-x)/3) + q*2^((n+1)/3) := by
  classical
  intro r q
  let charged := pats.filter (fun z => ∃ f ∈ r, f ∈ v z)
  apply pattern_total pats v charged _ _ (Finset.filter_subset _ _)
  · intro z hz miss
    obtain ⟨a,ha,b,hb,bound,port⟩ := endpoints z hz
    have outside (f) (hf : f ∈ v z) : x < (univ.filter (fun i => (i,f i) ∉ m)).card := by
      by_contra! small
      exact miss (Finset.mem_filter.mpr ⟨hz,f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,small⟩,hf⟩)
    have card := variable_rows_bound p m a b hm port (outside a ha) (outside b hb)
    change (changed a b).card < n-x at card
    exact bound.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · intro z hz
    obtain ⟨a,_,b,_,bound,_⟩ := endpoints z (Finset.mem_filter.mp hz).1
    have c : (changed a b).card ≤ n := by simpa using Finset.card_le_univ (changed a b)
    exact bound.trans (Nat.pow_le_pow_right (by decide) (by omega))

end RoundTwo.SignedPatterns

namespace RoundTwo.Permanent
open Finset

theorem reciprocal_product {O I : Type*} [Fintype O] [Fintype I]
    (D : O → I → ℝ) (B : I → ℝ) (pos : ∀ o i, 0 < D o i) (rhs : ∀ i, 0 < B i)
    (mean : ∀ i, ∑ o, D o i ≤ Fintype.card O * B i) :
    (Fintype.card O : ℝ) ≤ ∑ o, ∏ i, B i / D o i := by
  classical
  let a (o : O) (i : I) := D o i / B i
  have apos (o i) : 0 < a o i := div_pos (pos o i) (rhs i)
  have column (i) : ∑ o, Real.log (a o i) ≤ 0 := calc
    _ ≤ ∑ o, (a o i-1) := Finset.sum_le_sum (fun o _ => Real.log_le_sub_one_of_pos (apos o i))
    _ = (∑ o, D o i)/B i - Fintype.card O := by simp [a,Finset.sum_sub_distrib,Finset.sum_div]
    _ ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ (rhs i)).mpr (mean i))
  have row (o) : -(∑ i, Real.log (a o i)) ≤ (∏ i, B i / D o i) - 1 := by
    have positive : 0 < ∏ i, (a o i)⁻¹ := Finset.prod_pos (fun i _ => inv_pos.mpr (apos o i))
    have t := Real.log_le_sub_one_of_pos positive
    rw [Real.log_prod (fun i _ => (inv_pos.mpr (apos o i)).ne')] at t
    have step : -(∑ i, Real.log (a o i)) ≤ (∏ i, (a o i)⁻¹) - 1 := by
      simpa only [Real.log_inv,Finset.sum_neg_distrib] using t
    exact step.trans_eq (by simp only [a,inv_div])
  have cols : (∑ i, ∑ o, Real.log (a o i)) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => column i)
  have rows := Finset.sum_le_sum (s := (univ : Finset O)) (fun o _ => row o)
  rw [Finset.sum_neg_distrib,Finset.sum_comm] at rows
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at rows
  linarith

end RoundTwo.Permanent

namespace RoundTwo.Permanent
open Finset Equiv

def suffix {n : Nat} (w : Fin n → Fin n → ℝ) (s : Perm (Fin n)) (i : Fin n) : ℝ :=
  ∑ k : Fin n, if i ≤ k then w i (s k) else 0

noncomputable def mass {n : Nat} (w : Fin n → Fin n → ℝ) (s : Perm (Fin n)) : ℝ :=
  ∏ i : Fin n, w i (s i) / suffix w s i

theorem suffix_pos {n : Nat} (w : Fin n → Fin n → ℝ) (pos : ∀ i j, 0 < w i j)
    (s : Perm (Fin n)) (i : Fin n) : 0 < suffix w s i := by
  apply Finset.sum_pos'
  · intro k _
    split_ifs
    · exact (pos _ _).le
    · exact le_rfl
  · exact ⟨i,Finset.mem_univ _,by simpa using pos i (s i)⟩

theorem mass_total (n : Nat) (w : Fin n → Fin n → ℝ) (pos : ∀ i j, 0 < w i j) :
    ∑ s : Perm (Fin n), mass w s = 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    let rest (p : Fin (n+1)) (i j : Fin n) := w i.succ (Equiv.swap 0 p j.succ)
    have tail_pos (p) : ∀ i j, 0 < rest p i j := fun _ _ => pos _ _
    have row_pos : 0 < ∑ j : Fin (n+1), w 0 j := Finset.sum_pos (fun j _ => pos _ j) univ_nonempty
    have split (p : Fin (n+1)) (s : Perm (Fin n)) :
        mass w (Equiv.Perm.decomposeFin.symm (p,s)) =
          (w 0 p / (∑ j, w 0 j)) * mass (rest p) s := by
      let q := Equiv.Perm.decomposeFin.symm (p,s)
      have start : suffix w q 0 = ∑ j, w 0 j := by
        simpa only [suffix,Fin.zero_le,ite_true] using Equiv.sum_comp q (w 0)
      have tail (i : Fin n) : suffix w q i.succ = suffix (rest p) s i := by
        unfold suffix
        rw [Fin.sum_univ_succ]
        simp [q,rest]
      change mass w q = _
      unfold mass
      rw [Fin.prod_univ_succ,start]
      simp only [q,Equiv.Perm.decomposeFin_symm_apply_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      change w i.succ (q i.succ) / suffix w q i.succ = _
      rw [tail]
      simp [q,rest]
    calc
      _ = ∑ v : Fin (n+1) × Perm (Fin n), mass w (Equiv.Perm.decomposeFin.symm v) :=
        (Equiv.Perm.decomposeFin.symm.sum_comp (mass w)).symm
      _ = ∑ p : Fin (n+1), ∑ s : Perm (Fin n),
          w 0 p / (∑ j, w 0 j) * mass (rest p) s := by
        rw [Fintype.sum_prod_type]; simp only [split]
      _ = ∑ p : Fin (n+1), w 0 p / (∑ j, w 0 j) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.mul_sum,ih _ (tail_pos p),mul_one]
      _ = 1 := by rw [← Finset.sum_div,div_self row_pos.ne']

end RoundTwo.Permanent

namespace RoundTwo.Permanent
open Finset Equiv

def rightPerm {V : Type*} (e : Perm V) : Perm (Perm V) where
  toFun t := t*e
  invFun t := t*e⁻¹
  left_inv t := by simp
  right_inv t := by simp

theorem two_points {V : Type*} [DecidableEq V] (i j u v : V) (hij : i ≠ j) (huv : u ≠ v) :
    ∃ e : Perm V, e i = u ∧ e j = v := by
  let r := Equiv.swap i u
  have old : r i = u := Equiv.swap_apply_left _ _
  have ne : r j ≠ u := fun eq => hij (r.injective (old.trans eq.symm))
  refine ⟨Equiv.swap (r j) v * r,?_,?_⟩
  · simp only [Equiv.Perm.mul_apply,old]
    exact Equiv.swap_apply_of_ne_of_ne ne.symm huv
  · simp

def pairSum {n : Nat} (h : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ t : Perm (Fin n), h (t i) (t j)

theorem pair_uniform {n : Nat} (h : Fin n → Fin n → ℝ)
    (i j u v : Fin n) (hij : i ≠ j) (huv : u ≠ v) : pairSum h i j = pairSum h u v := by
  obtain ⟨e,ei,ej⟩ := two_points i j u v hij huv
  rw [← ei,← ej]
  exact (Equiv.sum_comp (rightPerm e) (fun t => h (t i) (t j))).symm

theorem off_diagonal {n : Nat} (h : Fin n → Fin n → ℝ) (nonneg : ∀ i j, 0 ≤ h i j)
    (i j : Fin n) (hij : i ≠ j) :
    (n : ℝ) * (↑(n-1 : Nat) : ℝ) * pairSum h i j ≤
      (n.factorial : ℝ) * ∑ u, ∑ v, h u v := by
  classical
  let c := pairSum h i j
  have row (p : Fin n) : (↑(n-1 : Nat) : ℝ)*c ≤ ∑ q, pairSum h p q := calc
    _ = ∑ _q ∈ univ.erase p, c := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ p)]
    _ = ∑ q ∈ univ.erase p, pairSum h p q := Finset.sum_congr rfl (fun q hq =>
      pair_uniform h _ _ _ _ hij (Finset.mem_erase.mp hq).1.symm)
    _ ≤ ∑ q, pairSum h p q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => nonneg _ _))
  have all := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun p _ => row p)
  have total : (∑ p, ∑ q, pairSum h p q) = (n.factorial : ℝ)*∑ u, ∑ v, h u v := calc
    _ = ∑ p, ∑ t : Perm (Fin n), ∑ q, h (t p) (t q) := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_comm
    _ = ∑ t : Perm (Fin n), ∑ p, ∑ q, h (t p) (t q) := Finset.sum_comm
    _ = ∑ _t : Perm (Fin n), ∑ p, ∑ q, h p q := by
      apply Finset.sum_congr rfl
      intro t _
      calc
        _ = ∑ p, ∑ q, h (t p) q := Finset.sum_congr rfl (fun p _ => Equiv.sum_comp t (h (t p)))
        _ = _ := Equiv.sum_comp t (fun p => ∑ q, h p q)
    _ = _ := by simp [Fintype.card_perm]
  rw [total] at all
  simpa [c,mul_assoc] using all

end RoundTwo.Permanent

namespace RoundTwo.Permanent
open Finset Equiv

def remaining {n : Nat} (h : Fin n → Fin n → ℝ) (t : Perm (Fin n)) (i : Fin n) :=
  ∑ k : Fin n, if i ≤ k then h (t i) (t k) else 0

theorem remaining_mean {n : Nat} (hn : 2 ≤ n) (h : Fin n → Fin n → ℝ)
    (pos : ∀ i j, 0 ≤ h i j) (m : ℝ) (hm : 0 ≤ m)
    (diagonal : ∀ i, h i i ≤ 2*m) (total : ∑ p, ∑ q, h p q ≤ (n : ℝ)^2*m) (i : Fin n) :
    (∑ t : Perm (Fin n), remaining h t i) ≤
      Fintype.card (Perm (Fin n)) * (((Finset.Ioi i).card : ℝ)+3)*m := by
  classical
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have huv : u ≠ v := by intro e; have := congrArg Fin.val e; simp [u,v] at this
  let c := pairSum h u v
  let K : ℝ := n.factorial
  let k : ℝ := (Finset.Ioi i).card
  have kp : 0 ≤ k := by dsimp [k]; positivity
  have Kp : 0 ≤ K := by dsimp [K]; positivity
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : k ≤ (n : ℝ)-1 := by
    have natBound : (Finset.Ioi i).card ≤ n-1 := by rw [Fin.card_Ioi]; omega
    have castBound : k ≤ (↑(n-1 : Nat) : ℝ) := by
      dsimp only [k]
      exact_mod_cast natBound
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using castBound
  have off : ((n : ℝ)-1)*c ≤ K*n*m := by
    apply (mul_le_mul_iff_right₀ np).mp
    calc
      (n : ℝ)*(((n : ℝ)-1)*c) = (n : ℝ)*(↑(n-1 : Nat) : ℝ)*pairSum h u v := by
        simp [c,Nat.cast_sub (by omega : 1 ≤ n),mul_assoc]
      _ ≤ K * ∑ p, ∑ q, h p q := off_diagonal h pos u v huv
      _ ≤ K*((n : ℝ)^2*m) := mul_le_mul_of_nonneg_left total Kp
      _ = _ := by ring
  have saved : k*c ≤ (k+1)*(K*m) := by
    by_cases small : c ≤ K*m
    · nlinarith only [mul_le_mul_of_nonneg_left small kp,mul_nonneg Kp hm]
    · have z : 0 ≤ c-K*m := by linarith
      nlinarith only [off,mul_le_mul_of_nonneg_right hk z]
  have shape (t : Perm (Fin n)) : remaining h t i = h (t i) (t i) +
      ∑ j ∈ Finset.Ioi i, h (t i) (t j) := by
    unfold remaining
    rw [← Finset.sum_filter]
    have eq : univ.filter (fun j : Fin n => i ≤ j) = insert i (Finset.Ioi i) := by
      ext j
      simp
    rw [eq,Finset.sum_insert (by simp)]
  have diag : (∑ t : Perm (Fin n), h (t i) (t i)) ≤ K*(2*m) := by
    simpa [K,Fintype.card_perm] using Finset.sum_le_sum (s := (univ : Finset (Perm (Fin n))))
      (fun t _ => diagonal (t i))
  have others : (∑ t : Perm (Fin n), ∑ j ∈ Finset.Ioi i, h (t i) (t j)) = k*c := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _j ∈ Finset.Ioi i, c := Finset.sum_congr rfl (fun j hj =>
        pair_uniform h i j u v (Finset.mem_Ioi.mp hj).ne huv)
      _ = _ := by simp [k]
  simp_rw [shape]
  rw [Finset.sum_add_distrib,others]
  simp only [Fintype.card_perm,Fintype.card_fin]
  change _ ≤ K*(k+3)*m
  linarith only [diag,saved]

end RoundTwo.Permanent

namespace RoundTwo.Permanent
open Finset Equiv

def weight {n : Nat} (w : Fin n → Fin n → ℝ) (s : Perm (Fin n)) := ∏ i, w i (s i)

theorem remaining_product (n : Nat) :
    (∏ i : Fin n, ((Finset.Ioi i).card+3)) ≤ (n+1)^8*n.factorial := by
  have exactProduct (n : Nat) : 2*(∏ i : Fin n, ((Finset.Ioi i).card+3)) = (n+2).factorial := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Fin.prod_univ_succ]
      have head : ((Finset.Ioi (0 : Fin (n+1))).card+3) = n+3 := by simp [Fin.card_Ioi]
      have eq (i : Fin n) : (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
        simp only [Fin.card_Ioi,Fin.val_succ]; omega
      simp_rw [head,eq]
      calc
        _ = (n+3)*(2*∏ i : Fin n, ((Finset.Ioi i).card+3)) := by ring
        _ = _ := by rw [ih,Nat.factorial_succ (n+2)]
  have smaller : (∏ i : Fin n, ((Finset.Ioi i).card+3)) ≤ (n+1)^2*n.factorial := by
    have e := exactProduct n
    rw [Nat.factorial_succ (n+1),Nat.factorial_succ n] at e
    have le := Nat.mul_le_mul_right ((n+1)*n.factorial) (show n+2 ≤ 2*(n+1) by omega)
    nlinarith only [e,le]
  exact smaller.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))

theorem permanent_bound {n : Nat} (hn : 2 ≤ n) (w : Fin n → Fin n → ℝ)
    (pos : ∀ i j, 0 < w i j) (m : ℝ) (hm : 0 < m)
    (entry : ∀ i j, w i j ≤ 2*m) (total : ∑ i, ∑ j, w i j ≤ (n : ℝ)^2*m) :
    (∑ s : Perm (Fin n), weight w s) ≤ ((n+1 : Nat)^8*n.factorial : Nat)*m^n := by
  classical
  let B (i : Fin n) : ℝ := (((Finset.Ioi i).card : ℝ)+3)*m
  let K : ℝ := Fintype.card (Perm (Fin n))
  have kpos : 0 < K := by dsimp [K]; positivity
  have bp (i) : 0 < B i := by dsimp [B]; positivity
  let relabel (t : Perm (Fin n)) (i j : Fin n) := w (t i) j
  have one (s : Perm (Fin n)) : K*weight w s ≤
      ∑ t : Perm (Fin n), (∏ i, B i)*mass (relabel t) (s*t) := by
    let H (i j : Fin n) := w i (s j)
    let D (t : Perm (Fin n)) (i : Fin n) := remaining H t i
    have htotal : ∑ i, ∑ j, H i j ≤ (n : ℝ)^2*m := by
      have h (i : Fin n) : (∑ j, H i j) = ∑ j, w i j := Equiv.sum_comp s (w i)
      simpa only [h] using total
    have dp (t i) : 0 < D t i :=
      suffix_pos (relabel t) (fun a b => pos (t a) b) (s*t) i
    have gm := reciprocal_product D B dp bp (fun i => by
      simpa [D,B,mul_assoc] using remaining_mean hn H (fun a b => (pos a (s b)).le)
        m hm.le (fun a => entry a (s a)) htotal i)
    have wp : 0 ≤ weight w s := Finset.prod_nonneg (fun i _ => (pos i (s i)).le)
    calc
      _ ≤ (∑ t, ∏ i, B i / D t i)*weight w s := mul_le_mul_of_nonneg_right gm wp
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        have ord : (∏ i, w (t i) (s (t i))) = weight w s := Equiv.prod_comp t (fun i => w i (s i))
        rw [← ord]
        change _ = (∏ i, B i) * ∏ i, w (t i) (s (t i)) / D t i
        rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        ring
  have norm (t : Perm (Fin n)) : ∑ s : Perm (Fin n), mass (relabel t) (s*t) = 1 :=
    (Equiv.sum_comp (rightPerm t) (mass (relabel t))).trans
      (mass_total n (relabel t) (fun i j => pos (t i) j))
  have avg : K*(∑ s : Perm (Fin n), weight w s) ≤ K*∏ i, B i := calc
    _ = ∑ s, K*weight w s := Finset.mul_sum _ _ _
    _ ≤ ∑ s : Perm (Fin n), ∑ t : Perm (Fin n), (∏ i, B i)*mass (relabel t) (s*t) :=
      Finset.sum_le_sum (fun s _ => one s)
    _ = ∑ t : Perm (Fin n), (∏ i, B i)*∑ s : Perm (Fin n), mass (relabel t) (s*t) := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = _ := by simp only [norm,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,K]
  have estimate := (mul_le_mul_iff_right₀ kpos).mp avg
  apply estimate.trans
  simp only [B,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm.le _)
  exact_mod_cast remaining_product n

end RoundTwo.Permanent

namespace RoundTwo.Permanent
open Finset Equiv

theorem rare_mask {n x z : Nat} (hn : 2 ≤ n) (hz : 0 < z)
    (mask : Finset (Fin n × Fin n)) (small : 2*mask.card ≤ n^2) :
    let r := univ.filter (fun s : Perm (Fin n) => (univ.filter (fun i => (i,s i) ∉ mask)).card ≤ x)
    2^n*z^(n-x)*r.card ≤ (n+1)^8*n.factorial*(z+1)^n := by
  classical
  intro r
  let w (i j : Fin n) : ℝ := if (i,j) ∈ mask then z else 1
  let m : ℝ := (z+1)/2
  have z1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hm : 0 < m := by dsimp [m]; positivity
  have positive (i j) : 0 < w i j := by dsimp [w]; split <;> linarith
  have entry (i j) : w i j ≤ 2*m := by dsimp [w,m]; split <;> linarith
  have formula : (∑ i, ∑ j, w i j) = (mask.card : ℝ)*(z-1) + (n:ℝ)^2 := calc
    _ = ∑ e : Fin n × Fin n, ((if e ∈ mask then (z:ℝ)-1 else 0)+1) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (i,j) ∈ mask <;> simp [w,h]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp [pow_two]
      ring
  have half : 2*(mask.card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast small
  have total : ∑ i, ∑ j, w i j ≤ (n:ℝ)^2*m := by
    rw [formula]
    dsimp [m]
    nlinarith only [mul_le_mul_of_nonneg_right half (sub_nonneg.mpr z1)]
  have upper := permanent_bound hn w positive m hm entry total
  have zpower (s : Perm (Fin n)) :
      weight w s = (z:ℝ)^((univ.filter (fun i => (i,s i) ∈ mask)).card) := by
    unfold weight
    simp only [w,← Finset.prod_filter,Finset.prod_const]
  have point (s) (hs : s ∈ r) : (z:ℝ)^(n-x) ≤ weight w s := by
    have misses := (Finset.mem_filter.mp hs).2
    have counts := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun i => (i,s i) ∈ mask)
    rw [Finset.card_univ,Fintype.card_fin] at counts
    rw [zpower]
    exact pow_le_pow_right₀ z1 (by omega)
  have lower : (z:ℝ)^(n-x)*r.card ≤ ∑ s : Perm (Fin n), weight w s := calc
    _ = ∑ _s ∈ r, (z:ℝ)^(n-x) := by simp [mul_comm]
    _ ≤ ∑ s ∈ r, weight w s := Finset.sum_le_sum point
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => Finset.prod_nonneg (fun i _ => (positive i (s i)).le))
  have t := lower.trans upper
  rw [show m = ((z:ℝ)+1)/2 from rfl,div_pow,← mul_div_assoc] at t
  have final := (le_div_iff₀ (by positivity : (0:ℝ)<2^n)).mp t
  have casted : (2:ℝ)^n*(z:ℝ)^(n-x)*r.card ≤ ((n+1:Nat)^8*n.factorial : Nat)*((z:ℝ)+1)^n := by
    linarith only [final]
  exact_mod_cast casted

end RoundTwo.Permanent

namespace RoundTwo.SignedPatterns
open Finset

theorem equivalent_filters {T : Type*} (a b : T → Prop) (d : DecidablePred a) (e : DecidablePred b)
    (he : ∀ i, a i ↔ b i) : @Finset.filter T a d = @Finset.filter T b e := by
  have ab := funext (fun i => propext (he i))
  subst b
  rw [Subsingleton.elim d e]

theorem desk_second : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n N : Nat, 2 ≤ n →
  let V := Fin n
  let Port := Option (V × V)
  ∀ (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (p : Port → Fin N)
    (D S I O : Finset (Fin N)),
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
    (∀ C, sel C → ∃ σ, reads C σ) →
    let pats := D.powerset.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z)
    let sees := fun Z σ => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ
    let μ := fun (σ : Equiv.Perm V) => (pats.filter (fun Z => sees Z σ)).card
    let P := Finset.univ.filter (fun e : V × V => p (some e) ∈ S \ D)
    let M := if 2*P.card ≤ n^2 then P else Finset.univ \ P
    ∀ x z : Nat, x ≤ n → 0 < z →
      let R := Finset.univ.filter (fun σ : Equiv.Perm V =>
        (Finset.univ.filter (fun i : V => (i,σ i) ∉ M)).card ≤ x)
      let q := (pats.filter (fun Z => ∃ σ ∈ R, sees Z σ)).card
      Finset.univ.sum μ ≤ (pats.card-q)*2^((n-x)/3) + q*2^((n+1)/3) := by
  classical
  intro n N hn
  dsimp only
  intro G w p D S I O bip reads x z hx hz
  have decFin (k : Nat) : (fun a b : Fin k => Classical.propDecidable (a = b)) =
      instDecidableEqFin k := Subsingleton.elim _ _
  try rw [decFin n] at reads
  try rw [decFin N] at reads
  try rw [decFin n]
  try rw [decFin N]
  have normalized : ∀ C, Selected G w I O C → ∃ f, Reads p C f := by
    intro C hC
    obtain ⟨f,cell,flag⟩ := reads C (by convert! hC using 6 <;> first | rfl | apply Subsingleton.elim)
    refine ⟨f,cell,?_⟩
    convert! flag using 7 <;> first | rfl | apply Subsingleton.elim
  let pats := D.powerset.filter (fun Z => ∃ C, Selected G w I O C ∧ C ∩ D = Z)
  let P := univ.filter (fun e : Fin n × Fin n => p (some e) ∈ S \ D)
  let M := if 2*P.card ≤ n^2 then P else univ \ P
  have m : M = P ∨ M = univ \ P := by dsimp [M]; split <;> simp_all
  have h := signed_tallies (x := x) pats (fun Z => fiber G w p I O D Z) P M m (by
    intro Z hZ
    obtain ⟨a,ha,b,hb,sz,cell⟩ := host_endpoints G w p I O D S Z bip normalized
      (Finset.mem_filter.mp hZ).2
    refine ⟨a,ha,b,hb,sz,?_⟩
    intro i diff
    simpa only [P,Finset.mem_filter,Finset.mem_univ,true_and] using cell i diff)
  have hfib (Z) (f : Equiv.Perm (Fin n)) : f ∈ fiber G w p I O D Z ↔
      ∃ a, Selected G w I O a ∧ a ∩ D = Z ∧ Reads p a f := by
    exact ⟨fun e => (Finset.mem_filter.mp e).2,
      fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  simp only [pats,P,M,hfib,Selected,Covers,Reads,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
  convert! h using 35
  all_goals apply equivalent_filters <;> intro Z <;> rfl

end RoundTwo.SignedPatterns

end PEqualNP.Outside.L_pcx_565

open PEqualNP.Outside.L_pcx_565

theorem PEqualNP.Outside.L_pcx_565 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n N : Nat, 2 ≤ n →
  let V := Fin n
  let Port := Option (V × V)
  ∀ (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (p : Port → Fin N)
    (D S I O : Finset (Fin N)),
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
    (∀ C, sel C → ∃ σ, reads C σ) →
    let pats := D.powerset.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z)
    let sees := fun Z σ => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ
    let μ := fun (σ : Equiv.Perm V) => (pats.filter (fun Z => sees Z σ)).card
    let P := Finset.univ.filter (fun e : V × V => p (some e) ∈ S \ D)
    let M := if 2*P.card ≤ n^2 then P else Finset.univ \ P
    ∀ x z : Nat, x ≤ n → 0 < z →
      let R := Finset.univ.filter (fun σ : Equiv.Perm V =>
        (Finset.univ.filter (fun i : V => (i,σ i) ∉ M)).card ≤ x)
      let q := (pats.filter (fun Z => ∃ σ ∈ R, sees Z σ)).card
      2^n * z^(n-x) * R.card ≤ (n+1)^8 * n.factorial * (z+1)^n ∧
      Finset.univ.sum μ ≤ (pats.card-q)*2^((n-x)/3) + q*2^((n+1)/3)) := by
  classical
  intro n N hn
  dsimp only
  intro G w p D S I O bip reads x z hx hz
  constructor
  · let P := Finset.univ.filter (fun e : Fin n × Fin n => p (some e) ∈ S \ D)
    let M := if 2*P.card ≤ n^2 then P else Finset.univ \ P
    have size : 2*M.card ≤ n^2 := by
      dsimp only [M]
      split_ifs with h
      · exact h
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ P)]
        simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
        rw [← pow_two]
        have c : P.card ≤ n^2 := by simpa [pow_two] using Finset.card_le_univ P
        omega
    have decFin (k : Nat) : (fun a b : Fin k => Classical.propDecidable (a = b)) =
        instDecidableEqFin k := Subsingleton.elim _ _
    try rw [decFin n]
    try rw [decFin N]
    have h := RoundTwo.Permanent.rare_mask (x := x) hn hz M size
    dsimp only at h
    convert! h using 30 <;> first | rfl | exact Subsingleton.elim _ _ |
      (apply RoundTwo.SignedPatterns.equivalent_filters <;> intro t <;> rfl)
  · exact RoundTwo.SignedPatterns.desk_second n N hn G w p D S I O bip reads x z hx hz
