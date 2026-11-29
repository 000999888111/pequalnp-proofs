import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3308

variable {q k : ℕ}
abbrev Word (q k : ℕ) := Fin k → Fin q

noncomputable def cell (x : Word q k) (a : Fin q) : Finset (Fin k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun i => x i = a)

noncomputable def eligible (x : Word q k) (s : ℕ) : Finset (Fin q) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun a => q+1-s ≤ (cell x a).card)

noncomputable def good (x : Word q k) : Finset ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.range (q+1)).filter (fun s => s ≤ (eligible x s).card)

noncomputable def width (x : Word q k) : ℕ := (good x).sup id
noncomputable def active (x : Word q k) := eligible x (width x)
noncomputable def coreOf (x : Word q k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (active x).image (cell x)
def Fits (x y : Word q k) := ∃ p : Equiv.Perm (Fin q), ∀ i, p (x i) ≠ y i
def Ren (x z : Word q k) := ∃ p : Equiv.Perm (Fin q), ∀ i, x i ∈ active x → z i = p (x i)

lemma mem_cell {x : Word q k} {i a} : i ∈ cell x a ↔ x i = a := by simp [cell]
lemma mem_eligible {x : Word q k} {a s} :
    a ∈ eligible x s ↔ q+1-s ≤ (cell x a).card := by simp [eligible]
lemma mem_good {x : Word q k} {s} :
    s ∈ good x ↔ s ≤ q ∧ s ≤ (eligible x s).card := by
  simp [good, Nat.lt_succ_iff]

lemma width_good (x : Word q k) : width x ∈ good x := by
  have hz : 0 ∈ good x := mem_good.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_sup (good x) ⟨0,hz⟩ id
  exact (show width x = b from he) ▸ hb

lemma le_width {x : Word q k} {s} (h : s ∈ good x) : s ≤ width x :=
  Finset.le_sup (f := id) h

lemma elig_mono (x : Word q k) {r s : ℕ} (h : r ≤ s) : eligible x r ⊆ eligible x s := by
  intro a ha
  exact mem_eligible.mpr ((Nat.sub_le_sub_left h _).trans (mem_eligible.mp ha))

lemma active_card (x : Word q k) : (active x).card = width x := by
  have hw := mem_good.mp (width_good x)
  apply Nat.le_antisymm _ hw.2
  by_contra h
  change ¬ (active x).card ≤ width x at h
  have ht : width x + 1 ≤ (active x).card := by omega
  have hu := Finset.card_le_univ (active x)
  simp only [Fintype.card_fin] at hu
  have hg : width x + 1 ∈ good x := mem_good.mpr ⟨ht.trans hu, ht.trans
    (Finset.card_le_card (elig_mono x (Nat.le_succ _)))⟩
  have := le_width hg
  omega

lemma active_cell_pos {x : Word q k} {a} (ha : a ∈ active x) : (cell x a).Nonempty := by
  have h := mem_eligible.mp ha
  have hw := (mem_good.mp (width_good x)).1
  exact Finset.card_pos.mp (by omega)

lemma extend_map (A : Finset (Fin q)) (h : Fin q → Fin q) (inj : Set.InjOn h A) :
    ∃ p : Equiv.Perm (Fin q), ∀ a ∈ A, p a = h a := by
  classical
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun a : A => a.val)
    (fun a : A => h a.val) Subtype.val_injective
    (fun a b hab => Subtype.ext (inj a.property b.property hab))
  exact ⟨p,fun a ha => hp ⟨a,ha⟩⟩

def Rect (x y : Word q k) (A B : Finset (Fin q)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∃ i, x i = a ∧ y i = b

lemma nofit_rect {x y : Word q k} (hn : ¬ Fits x y) :
    ∃ A B : Finset (Fin q), q < A.card+B.card ∧ Rect x y A B := by
  classical
  let t (a : Fin q) := Finset.univ.filter (fun b => ∀ i, x i = a → b ≠ y i)
  have hhall : ¬ ∀ A : Finset (Fin q), A.card ≤ (A.biUnion t).card := by
    intro h
    obtain ⟨f,hf,hv⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
    refine hn ⟨Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩, ?_⟩
    intro i
    exact (Finset.mem_filter.mp (hv (x i))).2 i rfl
  obtain ⟨A,ha⟩ := Classical.not_forall.mp hhall
  refine ⟨A,(A.biUnion t)ᶜ,?_,?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]
    have hu := Finset.card_le_univ (A.biUnion t)
    simp only [Fintype.card_fin] at hu
    omega
  · intro a ha b hb
    by_contra h
    apply (Finset.mem_compl.mp hb)
    refine Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro i hi he
    exact h ⟨i,hi,he.symm⟩

lemma rect_nofit {x y : Word q k} {A B : Finset (Fin q)}
    (sz : q < A.card+B.card) (rect : Rect x y A B) : ¬ Fits x y := by
  classical
  rintro ⟨p,hp⟩
  have sub : A.image p ⊆ Bᶜ := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_compl.mpr
    intro h
    obtain ⟨i,hx,hy⟩ := rect a ha (p a) h
    exact hp i (by rw [hx,hy])
  have hc := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ p.injective, Finset.card_compl, Fintype.card_fin] at hc
  have hu := Finset.card_le_univ B
  simp only [Fintype.card_fin] at hu
  omega

lemma rows_active {x y : Word q k} {A B : Finset (Fin q)}
    (sz : q < A.card+B.card) (rect : Rect x y A B) : A ⊆ active x := by
  have ha : A ⊆ eligible x A.card := by
    intro a h
    have hb : B ⊆ (cell x a).image y := by
      intro b h'
      obtain ⟨i,hx,hy⟩ := rect a h b h'
      exact Finset.mem_image.mpr ⟨i,mem_cell.mpr hx,hy⟩
    have hcard := (Finset.card_le_card hb).trans Finset.card_image_le
    exact mem_eligible.mpr (by omega)
  have hu : A.card ≤ q := by simpa using Finset.card_le_univ A
  exact ha.trans (elig_mono x (le_width (mem_good.mpr ⟨hu,Finset.card_le_card ha⟩)))

lemma ren_transfer {x z : Word q k} (r : Ren x z) : ∀ y, Fits z y → Fits x y := by
  classical
  obtain ⟨p,hp⟩ := r
  intro y hz
  by_contra hn
  obtain ⟨A,B,hs,hr⟩ := nofit_rect hn
  apply rect_nofit (A := A.image p) (B := B) (by simpa [Finset.card_image_of_injective _ p.injective] using hs) _ hz
  intro c hc b hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨i,hx,hy⟩ := hr a ha b hb
  exact ⟨i,by rw [←hx]; exact hp i (hx ▸ rows_active hs hr ha),hy⟩

lemma spare_labels {x z : Word q k} (fail : ¬ Ren x z) :
    ∃ B : Finset (Fin q), B.card = q+1-width x ∧
      ∀ a ∈ active x, ∀ b ∈ B, ∃ i ∈ cell x a, z i ≠ b := by
  classical
  let label (a : Fin q) : Fin q := if h : (cell x a).Nonempty then z h.choose else a
  let M := (active x).filter (fun a => ∀ i ∈ cell x a, z i = label a)
  let H := M.image label
  have hm : M ⊆ active x := Finset.filter_subset _ _
  have small : H.card < (active x).card := by
    by_contra! hn
    have hi : H.card ≤ M.card := Finset.card_image_le
    have eqM := Finset.eq_of_subset_of_card_le hm (hn.trans hi)
    have hinj : Set.InjOn label M := Finset.card_image_iff.mp
      (show H.card = M.card from le_antisymm hi ((Finset.card_le_card hm).trans hn))
    obtain ⟨p,hp⟩ := extend_map M label hinj
    apply fail
    refine ⟨p,fun i ha => ?_⟩
    have hmem : x i ∈ M := eqM.symm ▸ ha
    exact ((Finset.mem_filter.mp hmem).2 i (mem_cell.mpr rfl)).trans (hp _ hmem).symm
  rw [active_card] at small
  have cap : q+1-width x ≤ Hᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨B,hsub,hsize⟩ := Finset.exists_subset_card_eq cap
  refine ⟨B,hsize,?_⟩
  intro a ha b hb
  by_contra no
  have same : ∀ i ∈ cell x a, z i = b := fun i hi => by
    by_contra bad
    exact no ⟨i,hi,bad⟩
  have hpos := active_cell_pos ha
  have lab : label a = b := by
    simpa only [label,dite_eq_left hpos] using same hpos.choose hpos.choose_spec
  have am : a ∈ M := Finset.mem_filter.mpr ⟨ha,fun i hi => (same i hi).trans lab.symm⟩
  exact Finset.mem_compl.mp (hsub hb) (Finset.mem_image.mpr ⟨a,am,lab⟩)

lemma distinct_positions (P : Finset (Fin k)) (B : Finset (Fin q)) (z : Word q k)
    (size : B.card ≤ P.card) (hpos : ∀ b ∈ B, ∃ i ∈ P, z i ≠ b) :
    ∃ f : (b : ↥B) → Fin k, Function.Injective f ∧ ∀ b, f b ∈ P ∧ z (f b) ≠ b.val := by
  classical
  let t (b : ↥B) := P.filter (fun i => z i ≠ b.val)
  have hall (S : Finset ↥B) : S.card ≤ (S.biUnion t).card := by
    by_cases he : S.Nonempty
    · obtain ⟨a,ha⟩ := he
      by_cases hh : ∃ b ∈ S, b ≠ a
      · obtain ⟨b,hb,hn⟩ := hh
        have incl : P ⊆ S.biUnion t := by
          intro i hi
          by_cases eq : z i = a.val
          · exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr
              ⟨hi,fun h => hn (Subtype.ext (h.symm.trans eq))⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hi,eq⟩⟩
        have bound : S.card ≤ B.card := by simpa only [Fintype.card_coe] using Finset.card_le_univ S
        exact bound.trans (size.trans (Finset.card_le_card incl))
      · have sub : S ⊆ {a} := fun b hb => Finset.mem_singleton.mpr (by
          by_contra h
          exact hh ⟨b,hb,h⟩)
        have one : S.card ≤ 1 := by simpa using Finset.card_le_card sub
        obtain ⟨i,hi,hz⟩ := hpos a a.property
        have hi' : i ∈ S.biUnion t := Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hi,hz⟩⟩
        exact one.trans (Finset.card_pos.mpr ⟨i,hi'⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp
  obtain ⟨f,hf,hv⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,hf,fun b => Finset.mem_filter.mp (hv b)⟩

lemma separates {x z : Word q k} (hq : 2 ≤ q) (nren : ¬ Ren x z) :
    ∃ y, Fits z y ∧ ¬ Fits x y := by
  classical
  obtain ⟨B,hB,spare⟩ := spare_labels nren
  let A := active x
  have each (a : ↥A) := distinct_positions (cell x a.val) B z
    (hB ▸ mem_eligible.mp a.property) (spare a a.property)
  choose f hinj hmem using each
  let wire (j : ↥A × ↥B) : Fin k := f j.1 j.2
  have unique : Function.Injective wire := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change f a b = f c d at h
    have h₁ := mem_cell.mp (hmem a b).1
    have h₂ := mem_cell.mp (hmem c d).1
    have eq : a = c := Subtype.ext (h₁.symm.trans ((congrArg x h).trans h₂))
    subst c
    exact Prod.ext rfl (hinj a h)
  let _ : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  let other (i : Fin k) := Classical.choose (exists_ne (z i))
  let y : Word q k := fun i => if h : ∃ j, wire j = i then h.choose.2.val else other i
  have setAt (j : ↥A × ↥B) : y (wire j) = j.2.val := by
    have ex : ∃ t, wire t = wire j := ⟨j,rfl⟩
    simp only [y,dite_eq_left ex]
    exact congrArg (fun u : ↥A × ↥B => u.2.val) (unique ex.choose_spec)
  refine ⟨y,⟨Equiv.refl _,fun i => ?_⟩,?_⟩
  · change z i ≠ y i
    by_cases h : ∃ j, wire j = i
    · rw [← h.choose_spec, setAt]
      exact (hmem _ _).2
    · simpa only [y,dite_eq_right h] using (Ne.symm (Classical.choose_spec (exists_ne (z i))))
  · apply rect_nofit (A := A) (B := B)
    · have hw := (mem_good.mp (width_good x)).1
      rw [show A.card = width x from active_card x,hB]
      omega
    · intro a ha b hb
      let j : ↥A × ↥B := (⟨a,ha⟩,⟨b,hb⟩)
      exact ⟨wire j,mem_cell.mp (hmem j.1 j.2).1,setAt j⟩

lemma transfer_iff {x z : Word q k} (hq : 2 ≤ q) :
    (∀ y, Fits z y → Fits x y) ↔ Ren x z := by
  refine ⟨fun h => ?_,ren_transfer⟩
  by_contra hn
  obtain ⟨y,hy,hx⟩ := separates hq hn
  exact hx (h y hy)

lemma map_cell {x z : Word q k} {p : Equiv.Perm (Fin q)}
    (hp : ∀ i, x i ∈ active x → z i = p (x i))
    {a} (ha : a ∈ active x) : cell x a ⊆ cell z (p a) := by
  intro i hi
  have h := mem_cell.mp hi
  exact mem_cell.mpr ((hp i (h ▸ ha)).trans (congrArg p h))

lemma map_active {x z : Word q k} {p : Equiv.Perm (Fin q)}
    (hp : ∀ i, x i ∈ active x → z i = p (x i))
    {a} (ha : a ∈ active x) : p a ∈ active z := by
  classical
  have sub : (active x).image p ⊆ eligible z (width x) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    exact mem_eligible.mpr ((mem_eligible.mp hc).trans (Finset.card_le_card (map_cell hp hc)))
  have wle : width x ≤ width z := by
    apply le_width (mem_good.mpr ⟨(mem_good.mp (width_good x)).1,?_⟩)
    calc
      width x = ((active x).image p).card := by rw [Finset.card_image_of_injective _ p.injective,active_card]
      _ ≤ _ := Finset.card_le_card sub
  exact elig_mono z wle (sub (Finset.mem_image.mpr ⟨a,ha,rfl⟩))

lemma core_sub {x z : Word q k} (fwd : Ren x z) (back : Ren z x) : coreOf x ⊆ coreOf z := by
  classical
  let _ : DecidableEq (Finset (Fin k)) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨p,hp⟩ := fwd
  obtain ⟨t,ht⟩ := back
  intro S hS
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hS
  have hb := map_active hp ha
  obtain ⟨j,hj⟩ := active_cell_pos ha
  have hjz := mem_cell.mp (map_cell hp ha hj)
  have ret : t (p a) = a :=
    (congrArg t hjz).symm.trans ((ht j (hjz ▸ hb)).symm.trans (mem_cell.mp hj))
  refine Finset.mem_image.mpr ⟨p a,hb,Finset.Subset.antisymm ?_ (map_cell hp ha)⟩
  intro i hi
  have eq := mem_cell.mp hi
  exact mem_cell.mpr ((ht i (eq ▸ hb)).trans ((congrArg t eq).trans ret))

lemma ren_of_sub {x z : Word q k} (sub : coreOf x ⊆ coreOf z) : Ren x z := by
  classical
  let _ : DecidableEq (Finset (Fin k)) := fun a b => Classical.propDecidable (a = b)
  have ex (a : ↥(active x)) : ∃ b : Fin q, cell x a.val = cell z b := by
    obtain ⟨b,_,eq⟩ := Finset.mem_image.mp (sub (Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩))
    exact ⟨b,eq.symm⟩
  choose b hb using ex
  have inj : Function.Injective b := by
    intro a c eq
    obtain ⟨i,hi⟩ := active_cell_pos a.property
    have other : i ∈ cell x c.val := ((hb a).trans ((congrArg (cell z) eq).trans (hb c).symm)) ▸ hi
    exact Subtype.ext ((mem_cell.mp hi).symm.trans (mem_cell.mp other))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun a : ↥(active x) => a.val) b Subtype.val_injective inj
  refine ⟨p,fun i hi => ?_⟩
  let a : ↥(active x) := ⟨x i,hi⟩
  have hin : i ∈ cell x a.val := mem_cell.mpr rfl
  have hzb := mem_cell.mp (show i ∈ cell z (b a) from hb a ▸ hin)
  exact hzb.trans (hp a).symm

lemma equivalence {x z : Word q k} (hq : 2 ≤ q) :
    (∀ y, Fits x y ↔ Fits z y) ↔ coreOf x = coreOf z := by
  constructor
  · intro h
    have a : Ren x z := (transfer_iff hq).mp (fun y => (h y).mpr)
    have b : Ren z x := (transfer_iff hq).mp (fun y => (h y).mp)
    exact Finset.Subset.antisymm (core_sub a b) (core_sub b a)
  · intro h y
    exact ⟨ren_transfer (ren_of_sub (x := z) (z := x) h.symm.subset) y,
      ren_transfer (ren_of_sub (x := x) (z := z) h.subset) y⟩

end PEqualNP.Outside.L_lib_3308

theorem PEqualNP.Outside.L_lib_3308 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q k : Nat), 2 ≤ q →
  let W := Fin k → Fin q
  let cell := fun (x : W) (a : Fin q) => Finset.univ.filter (fun i => x i = a)
  let eligible := fun (x : W) (s : Nat) =>
    Finset.univ.filter (fun a => q+1-s ≤ (cell x a).card)
  let width := fun (x : W) =>
    ((Finset.range (q+1)).filter (fun s => s ≤ (eligible x s).card)).sup id
  let active := fun (x : W) => eligible x (width x)
  let coreOf := fun (x : W) => (active x).image (cell x)
  let fits := fun (x y : W) => ∃ p : Equiv.Perm (Fin q), ∀ i, p (x i) ≠ y i
  ∀ x z : W, (active x).card = width x ∧
    ((∀ y, fits z y → fits x y) ↔
      ∃ p : Equiv.Perm (Fin q), ∀ i, x i ∈ active x → z i = p (x i)) ∧
    ((∀ y, fits x y ↔ fits z y) ↔ coreOf x = coreOf z)) := by
  dsimp only
  intro q k hq x z
  exact ⟨PEqualNP.Outside.L_lib_3308.active_card x,
    PEqualNP.Outside.L_lib_3308.transfer_iff hq,
    PEqualNP.Outside.L_lib_3308.equivalence (x := x) (z := z) hq⟩
