import Mathlib

namespace PEqualNP.Outside.L_meta_61203

abbrev Word (r : ℕ) := Fin r → Bool

def flip {r : ℕ} (a : Word r) : Word r := fun t => !(a t)

def Valid {n : ℕ} (f : Fin n → Fin n) : Prop :=
  (∀ i, f (f i) = i ∧ f i ≠ i) ∧
  ∀ i j, i < j → j < f i → ¬ f i < f j

def opens {n : ℕ} (f : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < f i

def inside {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) : Prop :=
  i < j ∧ f j < f i

def child {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) : Prop :=
  inside f i j ∧ ¬ ∃ h ∈ opens f, inside f i h ∧ inside f h j

def ancestors {n : ℕ} (f : Fin n → Fin n) (j : Fin n) : Finset (Fin n) :=
  (opens f).filter fun i => i < j ∧ f j < f i

def parent {n : ℕ} (f : Fin n → Fin n) (j : Fin n) : Option (Fin n) :=
  let s := ancestors f j
  if h : s.Nonempty then some (s.max' h) else none

def labels {n r : ℕ} (g : Fin r → Fin n → Bool) (i : Fin n) : Word r := fun t => g t i

def Pass {n r : ℕ} (g : Fin r → Fin n → Bool) (f : Fin n → Fin n) : Prop :=
  ∀ t i, g t i ≠ g t (f i)

def Local {n r : ℕ} (f : Fin n → Fin n) (a : Fin n → Word r) : Prop :=
  (∀ i ∈ opens f, ∀ j ∈ opens f, parent f i = parent f j → i ≠ j → a i ≠ a j) ∧
  ∀ i ∈ opens f, ∀ p, parent f i = some p → a i ≠ flip (a p)

def ForestLocal {α : Type} {r : ℕ} (p : α → Option α) (a : α → Word r) : Prop :=
  (∀ i j, p i = p j → i ≠ j → a i ≠ a j) ∧
  ∀ i j, p i = some j → a i ≠ flip (a j)

end PEqualNP.Outside.L_meta_61203

namespace PEqualNP.Outside.L_meta_61203

@[simp] theorem mem_opens_iff {n : ℕ} {f : Fin n → Fin n} {i : Fin n} :
    i ∈ opens f ↔ i < f i := by simp [opens]

@[simp] theorem mem_ancestors_iff {n : ℕ} {f : Fin n → Fin n} {i j : Fin n} :
    i ∈ ancestors f j ↔ i ∈ opens f ∧ inside f i j := by
  simp only [ancestors, Finset.mem_filter, inside]

theorem inside_trans {n : ℕ} {f : Fin n → Fin n} {i j k : Fin n}
    (a : inside f i j) (b : inside f j k) : inside f i k :=
  ⟨a.1.trans b.1, b.2.trans a.2⟩

theorem valid_inj {n : ℕ} {f : Fin n → Fin n} (hf : Valid f) : Function.Injective f :=
  Function.LeftInverse.injective (g := f) (fun i => (hf.1 i).1)

theorem ancestors_chain {n : ℕ} {f : Fin n → Fin n} (hf : Valid f) {a b j : Fin n}
    (hj : j ∈ opens f) (ha : inside f a j) (hb : inside f b j) (h : a < b) :
    inside f a b := by
  have hj' := mem_opens_iff.mp hj
  have bd := (hb.1.trans hj').trans ha.2
  have w := hf.2 a b h bd
  exact ⟨h, lt_of_le_of_ne (le_of_not_gt w) (fun e => h.ne ((valid_inj hf) e).symm)⟩

theorem parent_eq_none_iff {n : ℕ} {f : Fin n → Fin n} {j : Fin n} :
    parent f j = none ↔ ¬∃ i ∈ opens f, inside f i j := by
  unfold parent
  dsimp only
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    obtain ⟨hm,hj⟩ := mem_ancestors_iff.mp hi
    simp only [reduceCtorEq, false_iff, not_not]
    exact ⟨i,hm,hj⟩
  · rename_i h
    simp only [true_iff]
    rintro ⟨i,hi,hij⟩
    exact h ⟨i,mem_ancestors_iff.mpr ⟨hi,hij⟩⟩

theorem parent_max_iff {n : ℕ} {f : Fin n → Fin n} {i j : Fin n} :
    parent f j = some i ↔
      i ∈ ancestors f j ∧ ∀ k ∈ ancestors f j, k ≤ i := by
  unfold parent
  dsimp only
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Finset.max'_mem _ _,fun k hk => Finset.le_max' _ k hk⟩
    · rintro ⟨hi,hmax⟩
      exact le_antisymm (hmax _ (Finset.max'_mem _ _)) (Finset.le_max' _ _ hi)
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun hi => False.elim (h ⟨i,hi⟩)

theorem parent_eq_some_iff {n : ℕ} {f : Fin n → Fin n} (hf : Valid f) {i j : Fin n}
    (hi : i ∈ opens f) (hj : j ∈ opens f) :
    parent f j = some i ↔ child f i j := by
  rw [parent_max_iff]
  constructor
  · rintro ⟨hm,hmx⟩
    refine ⟨(mem_ancestors_iff.mp hm).2, ?_⟩
    rintro ⟨h,hh,hih,hhj⟩
    exact (not_lt_of_ge (hmx h (mem_ancestors_iff.mpr ⟨hh,hhj⟩))) hih.1
  · rintro ⟨hij,hn⟩
    refine ⟨mem_ancestors_iff.mpr ⟨hi,hij⟩,?_⟩
    intro k hk
    by_contra! h
    obtain ⟨ho,hk'⟩ := mem_ancestors_iff.mp hk
    exact hn ⟨k,ho,ancestors_chain hf hj hij hk' h,hk'⟩

theorem parent_same_iff {n : ℕ} {f : Fin n → Fin n} (hf : Valid f) {i j : Fin n}
    (hi : i ∈ opens f) (hj : j ∈ opens f) :
    parent f i = parent f j ↔ ancestors f i = ancestors f j := by
  constructor
  · intro h
    have aux {x y : Fin n} (hx : x ∈ opens f) (he : parent f x = parent f y) :
        ancestors f x ⊆ ancestors f y := by
      intro a ha
      obtain ⟨hao,hax⟩ := mem_ancestors_iff.mp ha
      cases hp : parent f x with
      | none => exact False.elim ((parent_eq_none_iff.mp hp) ⟨a,hao,hax⟩)
      | some p =>
        have hpx := parent_max_iff.mp hp
        have hpy := parent_max_iff.mp (he.symm.trans hp)
        rcases lt_or_eq_of_le (hpx.2 a ha) with hlt | rfl
        · have hap := ancestors_chain hf hx hax (mem_ancestors_iff.mp hpx.1).2 hlt
          exact mem_ancestors_iff.mpr ⟨hao,inside_trans hap (mem_ancestors_iff.mp hpy.1).2⟩
        · exact hpy.1
    exact Finset.Subset.antisymm (aux hi h) (aux hj h.symm)
  · intro h
    unfold parent
    simp only [h]

end PEqualNP.Outside.L_meta_61203

namespace PEqualNP.Outside.L_meta_61203

def nodeParent {n : ℕ} (f : Fin n → Fin n) (j : ↥(opens f)) : Option ↥(opens f) :=
  match e : parent f j.val with
  | none => none
  | some i => some ⟨i, (mem_ancestors_iff.mp (parent_max_iff.mp e).1).1⟩

theorem nodeParent_map {n : ℕ} (f : Fin n → Fin n) (j : ↥(opens f)) :
    Option.map Subtype.val (nodeParent f j) = parent f j.val := by
  unfold nodeParent
  split <;> simp_all

theorem nodeParent_none_iff {n : ℕ} (f : Fin n → Fin n) (j : ↥(opens f)) :
    nodeParent f j = none ↔ parent f j.val = none := by
  rw [← nodeParent_map f j]
  cases nodeParent f j <;> simp

theorem nodeParent_some_iff {n : ℕ} (f : Fin n → Fin n) (j i : ↥(opens f)) :
    nodeParent f j = some i ↔ parent f j.val = some i.val := by
  rw [← nodeParent_map f j]
  cases nodeParent f j <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_self]
  exact Subtype.ext_iff

theorem nodeParent_rank {n : ℕ} (f : Fin n → Fin n) (i j : ↥(opens f))
    (h : nodeParent f i = some j) : j.val.val < i.val.val :=
  (mem_ancestors_iff.mp (parent_max_iff.mp ((nodeParent_some_iff f i j).mp h)).1).2.1

theorem nodeParent_eq_iff {n : ℕ} (f : Fin n → Fin n) (i j : ↥(opens f)) :
    nodeParent f i = nodeParent f j ↔ parent f i.val = parent f j.val := by
  rw [← nodeParent_map f i, ← nodeParent_map f j]
  cases nodeParent f i <;> cases nodeParent f j <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_self]
  exact Subtype.ext_iff

end PEqualNP.Outside.L_meta_61203

namespace PEqualNP.Outside.L_meta_61203

private def switchPair {n : ℕ} (f : Fin n → Fin n) (b d : Fin n) : Fin n → Fin n :=
  fun x => Equiv.swap b d (f (Equiv.swap b d x))

private theorem switchPair_invol {n : ℕ} {f : Fin n → Fin n} (hf : Valid f)
    (b d : Fin n) : ∀ x, switchPair f b d (switchPair f b d x) = x ∧ switchPair f b d x ≠ x := by
  intro x
  constructor
  · simp [switchPair, hf.1]
  · intro hx
    exact hf.1 (Equiv.swap b d x) |>.2 (by simpa [switchPair] using congrArg (Equiv.swap b d) hx)

private theorem switchPair_pass {n r : ℕ} {f : Fin n → Fin n} {g : Fin r → Fin n → Bool}
    (hg : Pass g f) {b d : Fin n} (hb : labels g b = labels g d) :
    Pass g (switchPair f b d) := by
  have h t x : g t (Equiv.swap b d x) = g t x := by
    by_cases hxb : x = b
    · subst x
      simpa [labels] using congrFun hb.symm t
    by_cases hxd : x = d
    · subst x
      simpa [labels] using congrFun hb t
    · rw [Equiv.swap_apply_of_ne_of_ne hxb hxd]
  intro t x
  have hn := hg t (Equiv.swap b d x)
  rw [h t x] at hn
  simpa only [switchPair, h] using hn

private def SafeArc {n : ℕ} (x y u v : Fin n) : Prop :=
  ¬ (x < u ∧ u < y ∧ y < v) ∧ ¬ (u < x ∧ x < v ∧ v < y)

private theorem safeOld {n : ℕ} {f : Fin n → Fin n} (hf : Valid f)
    (x u : Fin n) : SafeArc x (f x) u (f u) :=
  ⟨fun h => hf.2 x u h.1 h.2.1 h.2.2, fun h => hf.2 u x h.1 h.2.1 h.2.2⟩

private theorem crossSibling {n : ℕ} {a b c d x y : Fin n}
    (hab : a < b) (_hbc : b < c) (hcd : c < d)
    (_hxy : x < y)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) (hy : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d)
    (s1 : SafeArc x y a b) (s2 : SafeArc x y c d)
    (same : (x < a ∧ b < y) ↔ (x < c ∧ d < y)) :
    SafeArc x y a d ∧ SafeArc x y b c := by
  unfold SafeArc at *
  constructor <;> constructor <;> intro h
  · have hl : b < y := by
      by_contra hn
      push Not at hn
      have : y < b := lt_of_le_of_ne hn hy.2.1
      exact s1.1 ⟨h.1,h.2.1,this⟩
    have hr := same.mp ⟨h.1, hl⟩
    have := h.2.2
    omega
  · have hr : x < c := by
      by_contra hn
      push Not at hn
      have : c < x := lt_of_le_of_ne hn (Ne.symm hx.2.2.1)
      exact s2.2 ⟨this,h.2.1,h.2.2⟩
    have hl := same.mpr ⟨hr,h.2.2⟩
    have := h.1
    omega
  · have ha : x < a := by
      by_contra hn
      push Not at hn
      have : a < x := lt_of_le_of_ne hn (Ne.symm hx.1)
      exact s1.2 ⟨this,h.1,h.2.1⟩
    have hr := same.mp ⟨ha,h.2.1⟩
    have := h.2.2
    omega
  · have hd : d < y := by
      by_contra hn
      push Not at hn
      have : y < d := lt_of_le_of_ne hn hy.2.2.2
      exact s2.1 ⟨h.2.1,h.2.2,this⟩
    have hl := same.mpr ⟨h.2.1,hd⟩
    have := h.1
    omega

private theorem crossChild {n : ℕ} {a b c d x y : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (_hxy : x < y)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) (hy : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d)
    (s1 : SafeArc x y a d) (s2 : SafeArc x y b c)
    (between : ¬ (a < x ∧ x < b ∧ c < y ∧ y < d)) :
    SafeArc x y a b ∧ SafeArc x y c d := by
  unfold SafeArc at *
  constructor <;> constructor <;> intro h
  · exact s1.1 ⟨h.1,h.2.1,h.2.2.trans (hbc.trans hcd)⟩
  · have hd : y < d := by
      by_contra hn
      push Not at hn
      exact s1.2 ⟨h.1,h.2.1.trans (hbc.trans hcd),lt_of_le_of_ne hn (Ne.symm hy.2.2.2)⟩
    have hc : c < y := by
      by_contra hn
      push Not at hn
      exact s2.1 ⟨h.2.1,h.2.2,lt_of_le_of_ne hn hy.2.2.1⟩
    exact between ⟨h.1,h.2.1,hc,hd⟩
  · have ha : a < x := by
      by_contra hn
      push Not at hn
      exact s1.1 ⟨lt_of_le_of_ne hn hx.1,(hab.trans hbc).trans h.2.1,h.2.2⟩
    have hb : x < b := by
      by_contra hn
      push Not at hn
      exact s2.2 ⟨lt_of_le_of_ne hn (Ne.symm hx.2.1),h.1,h.2.1⟩
    exact between ⟨ha,hb,h.2.1,h.2.2⟩
  · exact s1.2 ⟨(hab.trans hbc).trans h.1,h.2.1,h.2.2⟩


private def Away {n : ℕ} (a b c d x : Fin n) : Prop :=
  x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d

private theorem safeSymm {n : ℕ} {a b c d : Fin n} (h : SafeArc a b c d) :
    SafeArc c d a b := ⟨h.2,h.1⟩

private theorem validReconnect {n : ℕ} {f h : Fin n → Fin n} (hf : Valid f)
    (hinv : ∀ x, h (h x) = x ∧ h x ≠ x) {a b c d : Fin n}
    (hab : a < b) (hcd : c < d)
    (ha : h a = b) (hb : h b = a) (hc : h c = d) (hd : h d = c)
    (hAway : ∀ x, Away a b c d x → h x = f x)
    (hSafe : SafeArc a b c d)
    (hOther : ∀ x, Away a b c d x → x < f x →
      SafeArc x (f x) a b ∧ SafeArc x (f x) c d) : Valid h := by
  refine ⟨hinv, ?_⟩
  have classify (x : Fin n) (hx : x < h x) :
      (x = a ∧ h x = b) ∨ (x = c ∧ h x = d) ∨ (Away a b c d x ∧ h x = f x) := by
    by_cases hxa : x = a
    · exact Or.inl ⟨hxa,hxa ▸ ha⟩
    by_cases hxb : x = b
    · subst x
      rw [hb] at hx
      exact False.elim ((not_lt_of_ge hab.le) hx)
    by_cases hxc : x = c
    · exact Or.inr (Or.inl ⟨hxc,hxc ▸ hc⟩)
    by_cases hxd : x = d
    · subst x
      rw [hd] at hx
      exact False.elim ((not_lt_of_ge hcd.le) hx)
    exact Or.inr (Or.inr ⟨⟨hxa,hxb,hxc,hxd⟩,hAway x ⟨hxa,hxb,hxc,hxd⟩⟩)
  intro x u hxu huh hxhu
  have hxOpen : x < h x := hxu.trans huh
  have huOpen : u < h u := huh.trans hxhu
  rcases classify x hxOpen with ⟨rfl,hx⟩ | ⟨rfl,hx⟩ | ⟨hxa,hx⟩ <;>
    rcases classify u huOpen with ⟨rfl,hu⟩ | ⟨rfl,hu⟩ | ⟨hua,hu⟩
  · exact (lt_irrefl _ hxu).elim
  · exact hSafe.1 ⟨hxu,hx ▸ huh,hx ▸ hu ▸ hxhu⟩
  · exact (hOther u hua (hu ▸ huOpen)).1.2 ⟨hxu,hx ▸ huh,hx ▸ hu ▸ hxhu⟩
  · exact hSafe.2 ⟨hxu,hx ▸ huh,hx ▸ hu ▸ hxhu⟩
  · exact (lt_irrefl _ hxu).elim
  · exact (hOther u hua (hu ▸ huOpen)).2.2 ⟨hxu,hx ▸ huh,hx ▸ hu ▸ hxhu⟩
  · exact (hOther x hxa (hx ▸ hxOpen)).1.1 ⟨hxu,hx ▸ huh,hx ▸ hu ▸ hxhu⟩
  · exact (hOther x hxa (hx ▸ hxOpen)).2.1 ⟨hxu,hx ▸ huh,hx ▸ hu ▸ hxhu⟩
  · exact hf.2 x u hxu (hx ▸ huh) (hx ▸ hu ▸ hxhu)

private theorem reconnectData {n : ℕ} {f : Fin n → Fin n} (hf : Valid f)
    {a b c d : Fin n}
    (hab : a ≠ b) (_hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (_hbd : b ≠ d) (hcd : c ≠ d)
    (ha : f a = b) (hc : f c = d) :
    let h := switchPair f b d
    h a = d ∧ h d = a ∧ h c = b ∧ h b = c ∧
      (∀ x, Away a b c d x → Away a b c d (f x) ∧ h x = f x) := by
  have hb : f b = a := ha ▸ (hf.1 a).1
  have hd : f d = c := hc ▸ (hf.1 c).1
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [switchPair, Equiv.swap_apply_of_ne_of_ne hab had, ha]
  · simp [switchPair, hb, Equiv.swap_apply_of_ne_of_ne hab had]
  · simp [switchPair, Equiv.swap_apply_of_ne_of_ne hbc.symm hcd, hc]
  · simp [switchPair, hd, Equiv.swap_apply_of_ne_of_ne hbc.symm hcd]
  · intro x ⟨hxa,hxb,hxc,hxd⟩
    have e (z : Fin n) (he : f x = z) : x = f z := by rw [← he, (hf.1 x).1]
    have hfa : f x ≠ a := fun he => hxb ((e a he).trans ha)
    have hfb : f x ≠ b := fun he => hxa ((e b he).trans hb)
    have hfc : f x ≠ c := fun he => hxd ((e c he).trans hc)
    have hfd : f x ≠ d := fun he => hxc ((e d he).trans hd)
    exact ⟨⟨hfa,hfb,hfc,hfd⟩, by simp [switchPair,
      Equiv.swap_apply_of_ne_of_ne hxb hxd, Equiv.swap_apply_of_ne_of_ne hfb hfd]⟩

private theorem siblingFlip {n : ℕ} {f : Fin n → Fin n} (hf : Valid f)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : f a = b) (hc : f c = d)
    (same : ∀ x, x < f x →
      ((x < a ∧ b < f x) ↔ (x < c ∧ d < f x))) :
    Valid (switchPair f b d) ∧ switchPair f b d a = d := by
  obtain ⟨hA,hD,hC,hB,hOther⟩ := reconnectData hf hab.ne (hab.trans hbc).ne
    (hab.trans (hbc.trans hcd)).ne hbc.ne (hbc.trans hcd).ne hcd.ne ha hc
  refine ⟨validReconnect hf (switchPair_invol hf b d) (hab.trans (hbc.trans hcd)) hbc
    hA hD hB hC ?_ ?_ ?_, hA⟩
  · intro x hx
    exact (hOther x ⟨hx.1,hx.2.2.1,hx.2.2.2,hx.2.1⟩).2
  · exact ⟨fun h => (not_lt_of_ge hcd.le) h.2.2, fun h => (not_lt_of_ge hab.le) h.1⟩
  · intro x hx hxf
    have hx' : Away a b c d x := ⟨hx.1,hx.2.2.1,hx.2.2.2,hx.2.1⟩
    have ss1 : SafeArc x (f x) a b := ha ▸ safeOld hf x a
    have ss2 : SafeArc x (f x) c d := hc ▸ safeOld hf x c
    exact crossSibling hab hbc hcd hxf hx' (hOther x hx').1 ss1 ss2 (same x hxf)

private theorem childFlip {n : ℕ} {f : Fin n → Fin n} (hf : Valid f)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : f a = d) (hb : f b = c)
    (between : ∀ x, x < f x → ¬ (a < x ∧ x < b ∧ c < f x ∧ f x < d)) :
    Valid (switchPair f b d) ∧ switchPair f b d a = b := by
  have hc : f c = b := hb ▸ (hf.1 b).1
  have hsymm : switchPair f b d = switchPair f d b := by
    unfold switchPair
    rw [Equiv.swap_comm b d]
  rw [hsymm]
  obtain ⟨hA,hB,hC,hD,hOther⟩ := reconnectData hf (hab.trans (hbc.trans hcd)).ne
    (hab.trans hbc).ne hab.ne hcd.ne' (hbc.trans hcd).ne' hbc.ne' ha hc
  refine ⟨validReconnect hf (switchPair_invol hf d b) hab hcd hA hB hC hD ?_ ?_ ?_, hA⟩
  · intro x hx
    exact (hOther x ⟨hx.1,hx.2.2.2,hx.2.2.1,hx.2.1⟩).2
  · exact ⟨fun h => (not_lt_of_ge hbc.le) h.2.1, fun h => (not_lt_of_ge (hab.trans hbc).le) h.1⟩
  · intro x hx hxf
    have h' : Away a d c b x := ⟨hx.1,hx.2.2.2,hx.2.2.1,hx.2.1⟩
    have hfa := (hOther x h').1
    have ss1 : SafeArc x (f x) a d := ha ▸ safeOld hf x a
    have ss2 : SafeArc x (f x) b c := hb ▸ safeOld hf x b
    exact crossChild hab hbc hcd hxf hx ⟨hfa.1,hfa.2.2.2,hfa.2.2.1,hfa.2.1⟩ ss1 ss2 (between x hxf)


private theorem label_close {n r : ℕ} {f : Fin n → Fin n} {g : Fin r → Fin n → Bool}
    (hg : Pass g f) (x : Fin n) : labels g (f x) = flip (labels g x) := by
  funext t
  have hn := hg t x
  change g t (f x) = !(g t x)
  cases h₁ : g t x <;> cases h₂ : g t (f x) <;> simp_all

private theorem siblingOrdered {n r : ℕ} {f : Fin n → Fin n} (hf : Valid f)
    {g : Fin r → Fin n → Bool} (hg : Pass g f)
    (hu : ∀ h, Valid h → Pass g h → h = f)
    {a c : Fin n} (ha : a ∈ opens f) (hc : c ∈ opens f)
    (hac : a < c) (hp : parent f a = parent f c) :
    labels g a ≠ labels g c := by
  intro he
  have equalAnc := (parent_same_iff hf ha hc).mp hp
  have ha' := mem_opens_iff.mp ha
  have hc' := mem_opens_iff.mp hc
  have separated : f a < c := by
    by_contra! h
    have hne : c ≠ f a := by
      intro eq
      have hca : f c = a := eq.symm ▸ (hf.1 a).1
      exact (not_lt_of_ge hac.le) (hca ▸ hc')
    have hlt := lt_of_le_of_ne h hne
    have hr : f c < f a :=
      lt_of_le_of_ne (le_of_not_gt (hf.2 a c hac hlt))
        (fun hr => hac.ne ((valid_inj hf) hr).symm)
    have amb : a ∈ ancestors f c := mem_ancestors_iff.mpr ⟨ha, hac, hr⟩
    rw [← equalAnc] at amb
    exact (lt_irrefl a) (mem_ancestors_iff.mp amb).2.1
  have same (x : Fin n) (hx : x < f x) :
      (x < a ∧ f a < f x) ↔ (x < c ∧ f c < f x) := by
    have hh : x ∈ opens f := mem_opens_iff.mpr hx
    have eq : x ∈ ancestors f a ↔ x ∈ ancestors f c := by rw [equalAnc]
    simpa only [mem_ancestors_iff, hh, true_and, inside] using eq
  obtain ⟨hv, hw⟩ := siblingFlip hf ha' separated hc' rfl rfl same
  have sameClose : labels g (f a) = labels g (f c) := by rw [label_close hg, label_close hg, he]
  have equal := hu _ hv (switchPair_pass hg sameClose)
  have atA := congrFun equal a
  rw [hw] at atA
  exact hac.ne ((valid_inj hf) atA).symm

theorem unique_to_local {n r : ℕ} (f : Fin n → Fin n) (hf : Valid f)
    (g : Fin r → Fin n → Bool) (hg : Pass g f)
    (hu : ∀ h, Valid h → Pass g h → h = f) :
    Local f (labels g) := by
  constructor
  · intro a ha c hc hp hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact siblingOrdered hf hg hu ha hc hlt hp
    · exact (siblingOrdered hf hg hu hc ha hgt hp.symm).symm
  · intro b hb a hp
    have ha := (mem_ancestors_iff.mp (parent_max_iff.mp hp).1).1
    have ch := (parent_eq_some_iff hf ha hb).mp hp
    intro ht
    have sameClose : labels g b = labels g (f a) := ht.trans (label_close hg a).symm
    have forbids (x : Fin n) (hx : x < f x) :
        ¬ (a < x ∧ x < b ∧ f b < f x ∧ f x < f a) := by
      intro h
      exact ch.2 ⟨x,mem_opens_iff.mpr hx,⟨h.1,h.2.2.2⟩,⟨h.2.1,h.2.2.1⟩⟩
    obtain ⟨hv,hw⟩ := childFlip hf ch.1.1 (mem_opens_iff.mp hb) ch.1.2 rfl rfl forbids
    have equal := hu _ hv (switchPair_pass hg sameClose)
    have atA := congrFun equal a
    rw [hw] at atA
    exact (not_lt_of_ge (le_of_eq atA.symm)) ((mem_opens_iff.mp hb).trans ch.1.2)

end PEqualNP.Outside.L_meta_61203

namespace PEqualNP.Outside.L_meta_61203

section Sufficiency

variable {n : ℕ}

private theorem suffInjective {f : Fin n → Fin n} (hf : Valid f) : Function.Injective f :=
  Function.Involutive.injective fun i => (hf.1 i).1

private theorem suffInterior {f : Fin n → Fin n} (hf : Valid f)
    {i j : Fin n} (_hij : i < j) (hi : f i = j) :
    ∀ x, i < x → x < j → i < f x ∧ f x < j := by
  intro x hix hxj
  have hjx : ¬ j < f x := by
    simpa [hi] using hf.2 i x hix (by simpa [hi] using hxj)
  have hxne : f x ≠ j := fun he => (ne_of_gt hix) (suffInjective hf (he.trans hi.symm))
  refine ⟨?_, lt_of_le_of_ne (le_of_not_gt hjx) hxne⟩
  by_contra! hx
  rcases lt_or_eq_of_le hx with hlt | he
  · have hx' : i < f (f x) := by simpa [(hf.1 x).1] using hix
    have hj' : f (f x) < f i := by simpa [(hf.1 x).1, hi] using hxj
    exact hf.2 (f x) i hlt hx' hj'
  · have hx' : x = j := by rw [← (hf.1 x).1, he, hi]
    exact (ne_of_lt hxj) hx'

private theorem suffOrderedMismatch {f h : Fin n → Fin n}
    (hf : Valid f) (hh : Valid h) {x : Fin n} (hx : f x ≠ h x) :
    ∃ a, a < h a ∧ f a ≠ h a ∧ (a = x ∨ a = h x) := by
  rcases lt_or_gt_of_ne (hh.1 x).2 with ht | ht
  · refine ⟨h x, ?_, ?_, Or.inr rfl⟩
    · simpa [(hh.1 x).1] using ht
    · intro he
      apply hx
      rw [← (hf.1 (h x)).1, he, (hh.1 x).1]
  · exact ⟨x, ht, hx, Or.inl rfl⟩

private theorem suffSmallMismatch {f h : Fin n → Fin n}
    (hf : Valid f) (hh : Valid h) (hne : h ≠ f) :
    ∃ i j, i < j ∧ h i = j ∧ f i ≠ j ∧
      ∀ x, i < x → x < j → i < f x ∧ f x < j := by
  classical
  have diff : ∃ x, f x ≠ h x := by
    by_contra! e
    exact hne (funext fun x => (e x).symm)
  let Q (d : ℕ) := ∃ i : Fin n, i < h i ∧ f i ≠ h i ∧ (h i).val - i.val = d
  have hQ : ∃ d, Q d := by
    obtain ⟨x,hx⟩ := diff
    obtain ⟨a,ha,hfa,_⟩ := suffOrderedMismatch hf hh hx
    exact ⟨_,a,ha,hfa,rfl⟩
  obtain ⟨i,hi,hfi,hmin⟩ := Nat.find_spec hQ
  refine ⟨i,h i,hi,rfl,hfi,?_⟩
  intro x hix hxj
  obtain ⟨hix',hxj'⟩ := suffInterior hh hi rfl x hix hxj
  have he : f x = h x := by
    by_contra hne'
    obtain ⟨a,ha,hfa,he⟩ := suffOrderedMismatch hf hh hne'
    apply Nat.find_min hQ (m := (h a).val - a.val) ?_ ⟨a,ha,hfa,rfl⟩
    rw [← hmin]
    rcases he with rfl | rfl
    · omega
    · rw [(hh.1 x).1]
      omega
  simpa [he] using And.intro hix' hxj'

private theorem suffParentDisjoint {f : Fin n → Fin n} (hf : Valid f)
    {i j : Fin n} (hij : i < j) (hi : f i < i) (hj : j < f j)
    (hmid : ∀ x, i < x → x < j → i < f x ∧ f x < j) :
    ∀ p, inside f p (f i) ↔ inside f p j := by
  intro p
  have hfi := (hf.1 i).1
  constructor
  · rintro ⟨hp, hp'⟩
    rw [hfi] at hp'
    have hnot : ¬ f p < j := by
      intro he
      have hh := (hmid (f p) hp' he).1
      rw [(hf.1 p).1] at hh
      exact (not_lt_of_ge (le_of_lt (lt_trans hp hi))) hh
    have hne : f p ≠ j := by
      intro he
      have hh : f j = p := by rw [← he, (hf.1 p).1]
      omega
    have hjp : j < f p := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)
    have hpj : p < j := lt_trans hp (lt_trans hi hij)
    have hne' : f j ≠ f p := fun he => (ne_of_gt hpj) (suffInjective hf he)
    exact ⟨hpj,lt_of_le_of_ne (le_of_not_gt (hf.2 p j hpj hjp)) hne'⟩
  · rintro ⟨hp, hp'⟩
    have hpi : p < i := by
      by_contra! h
      rcases lt_or_eq_of_le h with hlt | rfl
      · have hh := (hmid p hlt hp).2
        omega
      · omega
    have hpa : p < f i := by
      by_contra! h
      rcases lt_or_eq_of_le h with hlt | he
      · have hnc := hf.2 (f i) p hlt (by simpa [hfi] using hpi)
        rw [hfi] at hnc
        omega
      · rw [← he, hfi] at hp'
        omega
    exact ⟨hpa, by rw [hfi]; omega⟩


private theorem suffParentEqDisjoint {f : Fin n → Fin n} (hf : Valid f)
    {i j : Fin n} (hij : i < j) (hi : f i < i) (hj : j < f j)
    (hmid : ∀ x, i < x → x < j → i < f x ∧ f x < j) :
    parent f (f i) = parent f j := by
  have heq : ancestors f (f i) = ancestors f j := by
    ext p
    simp only [ancestors, Finset.mem_filter]
    exact and_congr_right' (suffParentDisjoint hf hij hi hj hmid p)
  unfold parent
  rw [heq]

private theorem suffFarRight {f : Fin n → Fin n} (hf : Valid f)
    {i j : Fin n} (hi : i < f i) (hne : f i ≠ j)
    (hmid : ∀ x, i < x → x < j → i < f x ∧ f x < j) :
    j < f i := by
  by_contra! hle
  have hlt := lt_of_le_of_ne hle hne
  have hbad := (hmid (f i) hi hlt).1
  rw [(hf.1 i).1] at hbad
  exact (lt_irrefl i) hbad

private theorem suffFarLeft {f : Fin n → Fin n} (hf : Valid f)
    {i j : Fin n} (hj : f j < j) (hne : f i ≠ j)
    (hmid : ∀ x, i < x → x < j → i < f x ∧ f x < j) :
    f j < i := by
  by_contra! hle
  have hne' : f j ≠ i := by
    intro he
    apply hne
    rw [← he, (hf.1 j).1]
  have hbad := (hmid (f j) (lt_of_le_of_ne hle (Ne.symm hne')) hj).2
  rw [(hf.1 j).1] at hbad
  exact (lt_irrefl j) hbad

private theorem suffChildOpen {f : Fin n → Fin n} (hf : Valid f)
    {i j : Fin n} (hij : i < j) (hj : j < f j) (hfi : j < f i)
    (hmid : ∀ x, i < x → x < j → i < f x ∧ f x < j) :
    child f i j := by
  refine ⟨⟨hij, ?_⟩, ?_⟩
  · have hne : f j ≠ f i := fun h => (ne_of_gt hij) (suffInjective hf h)
    exact lt_of_le_of_ne (le_of_not_gt (hf.2 i j hij hfi)) hne
  · rintro ⟨p,_,⟨hip,_⟩,hpj,hfp⟩
    have hbad := (hmid p hip hpj).2
    omega

private theorem suffChildClose {f : Fin n → Fin n} (hf : Valid f)
    {i j : Fin n} (hij : i < j) (hi : f i < i) (hfj : f j < i)
    (hmid : ∀ x, i < x → x < j → i < f x ∧ f x < j) :
    child f (f j) (f i) := by
  have hji : f j < f i := by
    by_contra! h
    have hne : f i ≠ f j := fun e => (ne_of_lt hij) (suffInjective hf e)
    have hnc := hf.2 (f i) (f j) (lt_of_le_of_ne h hne)
      (by simpa [(hf.1 i).1] using hfj)
    apply hnc
    simpa [(hf.1 i).1,(hf.1 j).1] using hij
  refine ⟨⟨hji,by simpa [(hf.1 i).1,(hf.1 j).1] using hij⟩,?_⟩
  rintro ⟨p,_,⟨hjp,hpj⟩,⟨hpi,hip⟩⟩
  rw [(hf.1 j).1] at hpj
  rw [(hf.1 i).1] at hip
  have hbad := (hmid (f p) hip hpj).1
  rw [(hf.1 p).1] at hbad
  exact (not_lt_of_ge (le_of_lt (lt_trans hpi hi))) hbad

private theorem suffLabelsFlip {r : ℕ} {g : Fin r → Fin n → Bool}
    {i j : Fin n} (h : ∀ t, g t i ≠ g t j) :
    labels g i = flip (labels g j) := by
  funext t
  have H := h t
  simp only [labels,flip]
  cases hi : g t i <;> cases hj : g t j <;> simp_all

private theorem suffFlipFlip {r : ℕ} (w : Word r) : flip (flip w) = w := by
  funext t
  simp [flip]

theorem local_to_unique {n r : ℕ} (f : Fin n → Fin n) (hf : Valid f)
    (g : Fin r → Fin n → Bool) (hg : Pass g f) (hl : Local f (labels g))
    (h : Fin n → Fin n) (hh : Valid h) (hpass : Pass g h) : h = f := by
  classical
  by_contra hne
  obtain ⟨i,j,hij,hhij,hfij,hmid⟩ := suffSmallMismatch hf hh hne
  have hm : labels g i = flip (labels g j) :=
    suffLabelsFlip (fun t => by simpa [hhij] using hpass t i)
  have hli : labels g (f i) = flip (labels g i) := by
    apply suffLabelsFlip
    intro t
    exact (hg t i).symm
  have hlj : labels g (f j) = flip (labels g j) := by
    apply suffLabelsFlip
    intro t
    exact (hg t j).symm
  have openMem : ∀ {p : Fin n}, p < f p → p ∈ opens f := fun hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
  rcases lt_or_gt_of_ne (hf.1 i).2 with hi | hi <;>
    rcases lt_or_gt_of_ne (hf.1 j).2 with hj | hj
  · have hfj := suffFarLeft hf hj hfij hmid
    have hoa : f i < f (f i) := by simpa [(hf.1 i).1] using hi
    have hob : f j < f (f j) := by simpa [(hf.1 j).1] using hj
    have hc := suffChildClose hf hij hi hfj hmid
    exact hl.2 (f i) (openMem hoa) (f j) ((parent_eq_some_iff hf (openMem hob) (openMem hoa)).mpr hc)
      (by rw [hli,hlj,hm])
  · have hoi : f i < f (f i) := by simpa [(hf.1 i).1] using hi
    have hne' : f i ≠ j := hfij
    exact hl.1 (f i) (openMem hoi) j (openMem hj)
      (suffParentEqDisjoint hf hij hi hj hmid) hne'
      (by rw [hli,hm,suffFlipFlip])
  · have hfj := suffFarLeft hf hj hfij hmid
    have hfi : f (f j) = j := (hf.1 j).1
    have hnc := hf.2 (f j) i hfj (by simpa [hfi] using hij)
    exact hnc (by rw [hfi]; exact suffFarRight hf hi hfij hmid)
  · have hfi := suffFarRight hf hi hfij hmid
    have hc := suffChildOpen hf hij hj hfi hmid
    exact hl.2 j (openMem hj) i ((parent_eq_some_iff hf (openMem hi) (openMem hj)).mpr hc)
      (by rw [hm,suffFlipFlip])

end Sufficiency

end PEqualNP.Outside.L_meta_61203

namespace PEqualNP.Outside.L_meta_61203

open Classical

noncomputable section

def forestZero (r : ℕ) : Word r := fun _ => false

def forestXor {r : ℕ} (a b : Word r) : Word r :=
  fun t => Bool.xor (a t) (b t)

theorem forestXor_cancel {r : ℕ} (a b : Word r) :
    forestXor (forestXor a b) b = a := by
  funext t
  unfold forestXor
  cases a t <;> cases b t <;> rfl

theorem forestXor_injective {r : ℕ} (b : Word r) :
    Function.Injective (fun a => forestXor a b) := by
  intro a c eq
  have h := congrArg (fun w => forestXor w b) eq
  simpa only [forestXor_cancel] using h

theorem forestXor_self {r : ℕ} (a : Word r) :
    forestXor a a = forestZero r := by
  funext t
  unfold forestXor forestZero
  cases a t <;> rfl

theorem forestXor_zero_iff {r : ℕ} (a b : Word r) :
    forestXor a b = forestZero r ↔ a = b := by
  rw [← forestXor_self b]
  exact ⟨fun h => forestXor_injective b h, fun h => congrArg (fun w => forestXor w b) h⟩

abbrev ForestCodes {α : Type} (p : α → Option α) (r : ℕ) :=
  ({i // p i = none} ↪ Word r) ×
    ((j : α) → ({i // p i = some j} ↪ {w : Word r // w ≠ forestZero r}))

def forestEncode {α : Type} {p : α → Option α} {r : ℕ}
    (a : {a : α → Word r // ForestLocal p a}) : ForestCodes p r :=
  ⟨⟨fun i => a.val i, by
      intro i j eq
      apply Subtype.ext
      by_contra ne
      exact a.property.1 i j (i.property.trans j.property.symm) ne eq⟩,
    fun j => ⟨fun i => ⟨forestXor (a.val i) (flip (a.val j)),
      fun h => a.property.2 i j i.property ((forestXor_zero_iff _ _).mp h)⟩, by
      intro i i' eq
      apply Subtype.ext
      by_contra ne
      have h := forestXor_injective (flip (a.val j)) (congrArg Subtype.val eq)
      exact a.property.1 i i' (i.property.trans i'.property.symm) ne h⟩⟩

def forestDecodeWord {α : Type} {p : α → Option α} {r : ℕ}
    (rank : α → ℕ) (decr : ∀ i j, p i = some j → rank j < rank i)
    (d : ForestCodes p r) (i : α) : Word r :=
  match h : p i with
  | none => d.1 ⟨i, h⟩
  | some j =>
    forestXor (d.2 j ⟨i, h⟩).val (flip (forestDecodeWord rank decr d j))
termination_by rank i
decreasing_by exact decr i j h

theorem forestDecode_none {α : Type} {p : α → Option α} {r : ℕ}
    (rank : α → ℕ) (decr : ∀ i j, p i = some j → rank j < rank i)
    (d : ForestCodes p r) {i : α} (h : p i = none) :
    forestDecodeWord rank decr d i = d.1 ⟨i, h⟩ := by
  rw [forestDecodeWord]
  split
  · rfl
  · rename_i j heq
    have clash := h.symm.trans heq
    cases clash

theorem forestDecode_some {α : Type} {p : α → Option α} {r : ℕ}
    (rank : α → ℕ) (decr : ∀ i j, p i = some j → rank j < rank i)
    (d : ForestCodes p r) {i j : α} (h : p i = some j) :
    forestDecodeWord rank decr d i =
      forestXor (d.2 j ⟨i, h⟩).val (flip (forestDecodeWord rank decr d j)) := by
  rw [forestDecodeWord]
  split
  · rename_i heq
    have clash := h.symm.trans heq
    cases clash
  · rename_i j' heq
    have e := Option.some.inj (heq.symm.trans h)
    subst j'
    rfl

def forestDecode {α : Type} {p : α → Option α} {r : ℕ}
    (rank : α → ℕ) (decr : ∀ i j, p i = some j → rank j < rank i)
    (d : ForestCodes p r) : {a : α → Word r // ForestLocal p a} :=
  ⟨forestDecodeWord rank decr d, by
    constructor
    · intro i i' hp hne heq
      cases h : p i with
      | none =>
        have h' : p i' = none := hp.symm.trans h
        rw [forestDecode_none rank decr d h, forestDecode_none rank decr d h'] at heq
        exact hne (congrArg Subtype.val (d.1.injective heq))
      | some j =>
        have h' : p i' = some j := hp.symm.trans h
        rw [forestDecode_some rank decr d h, forestDecode_some rank decr d h'] at heq
        have key := forestXor_injective _ heq
        exact hne (congrArg Subtype.val ((d.2 j).injective (Subtype.ext key)))
    · intro i j h eq
      rw [forestDecode_some rank decr d h] at eq
      have same : forestXor (d.2 j ⟨i, h⟩).val (flip (forestDecodeWord rank decr d j)) =
          forestXor (forestZero r) (flip (forestDecodeWord rank decr d j)) := by
        rw [eq]
        funext t
        unfold forestXor forestZero
        cases flip (forestDecodeWord rank decr d j) t <;> rfl
      exact (d.2 j ⟨i, h⟩).property (forestXor_injective _ same)⟩

theorem forestDecode_encode_apply {α : Type} {p : α → Option α} {r : ℕ}
    (rank : α → ℕ) (decr : ∀ i j, p i = some j → rank j < rank i)
    (a : {a : α → Word r // ForestLocal p a}) (i : α) :
    forestDecodeWord rank decr (forestEncode a) i = a.val i := by
  cases h : p i with
  | none => rw [forestDecode_none rank decr (forestEncode a) h]; rfl
  | some j =>
    rw [forestDecode_some rank decr (forestEncode a) h,
      forestDecode_encode_apply rank decr a j]
    exact forestXor_cancel _ _
termination_by rank i
decreasing_by exact decr i j h

def forestCodeEquiv {α : Type} {p : α → Option α} {r : ℕ}
    (rank : α → ℕ) (decr : ∀ i j, p i = some j → rank j < rank i) :
    {a : α → Word r // ForestLocal p a} ≃ ForestCodes p r where
  toFun := forestEncode
  invFun := forestDecode rank decr
  left_inv a := Subtype.ext (funext (forestDecode_encode_apply rank decr a))
  right_inv d := by
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      exact forestDecode_none rank decr d i.property
    · funext j
      apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      change forestXor (forestDecodeWord rank decr d i)
        (flip (forestDecodeWord rank decr d j)) = (d.2 j i).val
      rw [forestDecode_some rank decr d i.property, forestXor_cancel]

theorem forest_count {α : Type} [Fintype α] [DecidableEq α]
    (p : α → Option α) (rank : α → ℕ)
    (decr : ∀ i j, p i = some j → rank j < rank i) (r : ℕ) :
    (Finset.univ.filter (fun a : α → Word r => ForestLocal p a)).card =
      (2^r).descFactorial ((Finset.univ.filter (fun i => p i = none)).card) *
      ∏ i : α, (2^r - 1).descFactorial ((Finset.univ.filter (fun j => p j = some i)).card) := by
  have hw : Fintype.card (Word r) = 2 ^ r := by simp [Word]
  have h0 : Fintype.card {w : Word r // w ≠ forestZero r} = 2 ^ r - 1 := by
    rw [Fintype.card_subtype_compl (fun w => w = forestZero r), hw]
    simp
  rw [← Fintype.card_subtype, Fintype.card_congr (forestCodeEquiv (p := p) (r := r) rank decr)]
  unfold ForestCodes
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_embedding_eq, hw, h0,
    Fintype.card_subtype]

end

end PEqualNP.Outside.L_meta_61203

namespace PEqualNP.Outside.L_meta_61203

open Classical

theorem card_open_fiber {n : ℕ} {f : Fin n → Fin n} (q : Fin n → Prop) [DecidablePred q] :
    (Finset.univ.filter (fun i : ↥(opens f) => q i.val)).card =
      ((opens f).filter q).card := by
  rw [Finset.univ_eq_attach, Finset.filter_attach q (opens f), Finset.card_map, Finset.card_attach]

theorem node_roots_count {n : ℕ} (f : Fin n → Fin n) :
    (Finset.univ.filter (fun j : ↥(opens f) => nodeParent f j = none)).card =
      ((opens f).filter (fun j => ¬∃ i ∈ opens f, inside f i j)).card := by
  rw [← card_open_fiber (f := f) (fun j => ¬∃ i ∈ opens f, inside f i j)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (nodeParent_none_iff f j).trans parent_eq_none_iff

theorem node_children_count {n : ℕ} {f : Fin n → Fin n} (hf : Valid f)
    (i : ↥(opens f)) :
    (Finset.univ.filter (fun j : ↥(opens f) => nodeParent f j = some i)).card =
      ((opens f).filter (child f i.val)).card := by
  rw [← card_open_fiber (f := f) (child f i.val)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (nodeParent_some_iff f j i).trans (parent_eq_some_iff hf i.property j.property)

theorem node_forest_count {n : ℕ} {f : Fin n → Fin n} (hf : Valid f) (r : ℕ) :
    (Finset.univ.filter (fun a : ↥(opens f) → Word r => ForestLocal (nodeParent f) a)).card =
      (2^r).descFactorial (((opens f).filter (fun j => ¬∃ i ∈ opens f, inside f i j)).card) *
      ∏ i ∈ opens f, (2^r - 1).descFactorial (((opens f).filter (child f i)).card) := by
  rw [forest_count (nodeParent f) (fun i => i.val.val) (nodeParent_rank f) r,
    node_roots_count f]
  congr 1
  simp_rw [node_children_count hf]
  exact Finset.prod_coe_sort (opens f)
    (fun i : Fin n => (2^r - 1).descFactorial (((opens f).filter (child f i)).card))

end PEqualNP.Outside.L_meta_61203

namespace PEqualNP.Outside.L_meta_61203

variable {n r : ℕ} {f : Fin n → Fin n}

private theorem bridgeClosing (hf : Valid f) {i : Fin n} (hi : i ∈ opens f) :
    f i ∉ opens f := by
  intro h
  have hfi : f i < i := by simpa [(hf.1 i).1] using mem_opens_iff.mp h
  exact (not_lt_of_ge (le_of_lt (mem_opens_iff.mp hi))) hfi

private theorem bridgeOpening (hf : Valid f) {i : Fin n} (hi : i ∉ opens f) :
    f i ∈ opens f := by
  have hlt : f i < i := lt_of_le_of_ne (le_of_not_gt (fun h => hi (mem_opens_iff.mpr h)))
    (hf.1 i).2
  exact mem_opens_iff.mpr (by simpa [(hf.1 i).1] using hlt)

private noncomputable def bridgeComplete (hf : Valid f) (a : ↥(opens f) → Word r)
    (i : Fin n) : Word r := by
  classical
  exact if hi : i ∈ opens f then a ⟨i,hi⟩ else flip (a ⟨f i, bridgeOpening hf hi⟩)

private theorem bridgeComplete_open (hf : Valid f) (a : ↥(opens f) → Word r)
    {i : Fin n} (hi : i ∈ opens f) : bridgeComplete hf a i = a ⟨i,hi⟩ := by
  classical
  simp [bridgeComplete,hi]

private theorem bridgeComplete_closed (hf : Valid f) (a : ↥(opens f) → Word r)
    {i : Fin n} (hi : i ∉ opens f) :
    bridgeComplete hf a i = flip (a ⟨f i,bridgeOpening hf hi⟩) := by
  classical
  simp [bridgeComplete,hi]

private theorem bridgeBool_not_ne (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

private theorem bridgeBool_eq_not {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem bridgeComplete_pass (hf : Valid f) (a : ↥(opens f) → Word r) :
    Pass (fun t i => bridgeComplete hf a i t) f := by
  classical
  intro t i
  change bridgeComplete hf a i t ≠ bridgeComplete hf a (f i) t
  by_cases hi : i ∈ opens f
  · rw [bridgeComplete_open hf a hi, bridgeComplete_closed hf a (bridgeClosing hf hi)]
    have e : (⟨f (f i), bridgeOpening hf (bridgeClosing hf hi)⟩ : ↥(opens f)) = ⟨i,hi⟩ :=
      Subtype.ext (hf.1 i).1
    rw [e]
    exact (bridgeBool_not_ne _).symm
  · rw [bridgeComplete_closed hf a hi, bridgeComplete_open hf a (bridgeOpening hf hi)]
    exact bridgeBool_not_ne _

private theorem bridgeRestrict_local {a : Fin n → Word r} (ha : Local f a) :
    ForestLocal (nodeParent f) (fun i => a i.1) := by
  constructor
  · intro i j hpar hne
    have hval : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    exact ha.1 i.1 i.2 j.1 j.2 ((nodeParent_eq_iff f i j).mp hpar) hval
  · intro i j hpar
    exact ha.2 i.1 i.2 j.1 ((nodeParent_some_iff f i j).mp hpar)

private theorem bridgeComplete_local (hf : Valid f)
    {a : ↥(opens f) → Word r} (ha : ForestLocal (nodeParent f) a) :
    Local f (bridgeComplete hf a) := by
  constructor
  · intro i hi j hj hpar hne
    rw [bridgeComplete_open hf a hi,bridgeComplete_open hf a hj]
    exact ha.1 _ _ ((nodeParent_eq_iff f ⟨i,hi⟩ ⟨j,hj⟩).mpr hpar)
      (fun h => hne (congrArg Subtype.val h))
  · intro i hi j hpar
    have hj := (mem_ancestors_iff.mp ((parent_max_iff.mp hpar).1)).1
    rw [bridgeComplete_open hf a hi,bridgeComplete_open hf a hj]
    exact ha.2 _ _ ((nodeParent_some_iff f ⟨i,hi⟩ ⟨j,hj⟩).mpr hpar)

noncomputable def probeEquiv (f : Fin n → Fin n) (hf : Valid f) (r : ℕ) :
    {g : Fin r → Fin n → Bool // Pass g f ∧ Local f (labels g)} ≃
      {a : ↥(opens f) → Word r // ForestLocal (nodeParent f) a} where
  toFun g := ⟨fun i => labels g.1 i, bridgeRestrict_local g.2.2⟩
  invFun a := ⟨fun t i => bridgeComplete hf a.1 i t,
    bridgeComplete_pass hf a.1, bridgeComplete_local hf a.2⟩
  left_inv g := by
    classical
    apply Subtype.ext
    funext t i
    change bridgeComplete hf (fun j => labels g.1 j) i t = g.1 t i
    by_cases hi : i ∈ opens f
    · rw [bridgeComplete_open hf _ hi]
      rfl
    · rw [bridgeComplete_closed hf _ hi]
      exact (bridgeBool_eq_not (g.2.1 t i)).symm
  right_inv a := by
    apply Subtype.ext
    funext i
    change bridgeComplete hf a.1 i = a.1 i
    exact bridgeComplete_open hf a.1 i.property

end PEqualNP.Outside.L_meta_61203

namespace PEqualNP.Outside.L_meta_61203

theorem isolate_exists_of_count {α β : Type} [Fintype α] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] (S : Finset β) (r roots : ℕ)
    (sons : β → ℕ)
    (hcount : (Finset.univ.filter P).card =
      (2 ^ r : ℕ).descFactorial roots * ∏ i ∈ S, (2 ^ r - 1 : ℕ).descFactorial (sons i)) :
    (∃ g, P g) ↔ roots ≤ 2 ^ r ∧ ∀ i ∈ S, sons i + 1 ≤ 2 ^ r := by
  classical
  have mulPos (x y : ℕ) : 0 < x * y ↔ 0 < x ∧ 0 < y := by
    simp [Nat.pos_iff_ne_zero]
  have hword : 0 < (2 ^ r : ℕ) := pow_pos (by decide) _
  have hprod : ∀ T : Finset β,
      0 < (∏ i ∈ T, (2 ^ r - 1 : ℕ).descFactorial (sons i)) ↔
        ∀ i ∈ T, sons i + 1 ≤ 2 ^ r := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi, mulPos, Nat.descFactorial_pos, ih]
      have step : sons i ≤ 2 ^ r - 1 ↔ sons i + 1 ≤ 2 ^ r := by omega
      simp [step]
  calc
    (∃ g, P g) ↔ (Finset.univ.filter P).Nonempty := by simp [Finset.Nonempty]
    _ ↔ 0 < (Finset.univ.filter P).card := Finset.card_pos.symm
    _ ↔ roots ≤ 2 ^ r ∧ ∀ i ∈ S, sons i + 1 ≤ 2 ^ r := by
      rw [hcount, mulPos, Nat.descFactorial_pos, hprod]

end PEqualNP.Outside.L_meta_61203

namespace PEqualNP.Outside.L_meta_61203

open Classical

def singlesOut {n r : ℕ} (f : Fin n → Fin n) (g : Fin r → Fin n → Bool) : Prop :=
  Pass g f ∧ ∀ h, Valid h → Pass g h → h = f

theorem isolate_count_eq {n r : ℕ} (f : Fin n → Fin n) (hf : Valid f)
    (e : {g : Fin r → Fin n → Bool // Pass g f ∧ Local f (labels g)} ≃
      {a : ↥(opens f) → Word r // ForestLocal (nodeParent f) a}) :
    (Finset.univ.filter (singlesOut (r := r) f)).card =
      (Finset.univ.filter (fun a : ↥(opens f) → Word r => ForestLocal (nodeParent f) a)).card := by
  classical
  have same (g : Fin r → Fin n → Bool) :
      singlesOut f g ↔ Pass g f ∧ Local f (labels g) := by
    constructor
    · rintro ⟨hg,hu⟩
      exact ⟨hg,unique_to_local f hf g hg hu⟩
    · rintro ⟨hg,hl⟩
      exact ⟨hg,local_to_unique f hf g hg hl⟩
  calc
    _ = (Finset.univ.filter (fun g : Fin r → Fin n → Bool => Pass g f ∧ Local f (labels g))).card := by
      congr 1
      exact Finset.filter_congr fun g _ => same g
    _ = _ := by
      simpa only [Fintype.card_subtype] using Fintype.card_congr e

end PEqualNP.Outside.L_meta_61203

open PEqualNP.Outside.L_meta_61203 in
theorem PEqualNP.Outside.L_meta_61203 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ k r : Nat,
  let I := Fin (2*k)
  let valid := fun f : I → I => (∀ i, f (f i) = i ∧ f i ≠ i) ∧
    ∀ i j, i < j → j < f i → ¬ f i < f j
  ∀ f : I → I, valid f →
    let L := Finset.univ.filter (fun i : I => i < f i)
    let inside := fun i j : I => i < j ∧ f j < f i
    let child := fun i j : I => inside i j ∧ ¬ ∃ h ∈ L, inside i h ∧ inside h j
    let roots := (L.filter (fun j => ¬ ∃ i ∈ L, inside i j)).card
    let sons := fun i : I => (L.filter (child i)).card
    let pass := fun (g : Fin r → I → Bool) (h : I → I) =>
      ∀ t i, g t i ≠ g t (h i)
    let isolate := fun g => pass g f ∧ ∀ h, valid h → pass g h → h = f
    let words := 2^r
    (Finset.univ.filter isolate).card =
      Nat.descFactorial words roots * ∏ i ∈ L, Nat.descFactorial (words - 1) (sons i) ∧
    ((∃ g, isolate g) ↔ roots ≤ words ∧ ∀ i ∈ L, sons i + 1 ≤ words)) := by
  intro k r I valid f hf L inn ch roots sons pass iso words
  classical
  have hL : L = opens f := by
    ext i
    simp [L, opens]
  have hCh (i j : I) : ch i j ↔ child f i j := by
    dsimp only [ch, inn, child, inside]
    rw [hL]
  let R := ((opens f).filter (fun j => ¬∃ i ∈ opens f, inside f i j)).card
  let S := fun i => ((opens f).filter (child f i)).card
  have hr : roots = R := by
    dsimp only [roots, R]
    congr 1
    ext j
    constructor
    · intro h
      obtain ⟨hm, ho⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h
      apply Finset.mem_filter.mpr
      exact ⟨hL ▸ hm, by simpa only [hL, inn, inside] using ho⟩
    · intro h
      obtain ⟨hm, ho⟩ := Finset.mem_filter.mp h
      apply (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
      exact ⟨hL.symm ▸ hm, by simpa only [hL, inn, inside] using ho⟩
  have hs (i : I) : sons i = S i := by
    dsimp only [sons, S]
    congr 1
    ext j
    simp only [Finset.mem_filter, hCh, hL]
  have count := (isolate_count_eq f hf (probeEquiv f hf r)).trans (node_forest_count hf r)
  have actual : (Finset.univ.filter iso).card = (2 ^ r).descFactorial R *
      ∏ i ∈ opens f, (2 ^ r - 1).descFactorial (S i) := by
    refine Eq.trans ?_ count
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hc : (Finset.univ.filter iso).card = words.descFactorial roots *
      ∏ i ∈ L, (words - 1).descFactorial (sons i) := by
    simpa only [words, hL, hr, hs] using actual
  constructor
  · refine Eq.trans ?_ hc
    apply congrArg Finset.card
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · exact isolate_exists_of_count iso L r roots sons hc
