import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2729.Base

abbrev V (l r u : Nat) := Fin l ⊕ (Fin u ⊕ Fin r)
abbrev Edge (l r u : Nat) := V l r u × V l r u
abbrev Hid {l r u : Nat} (G : Finset (Edge l r u)) := Bool × (Fin u ⊕ ↥G)
abbrev World {l r u : Nat} (G : Finset (Edge l r u)) := (Fin l ⊕ Fin r) ⊕ Hid G

def src {l r u : Nat} (i : Fin l) : V l r u := Sum.inl i
def mid {l r u : Nat} (i : Fin u) : V l r u := Sum.inr (Sum.inl i)
def snk {l r u : Nat} (j : Fin r) : V l r u := Sum.inr (Sum.inr j)

def Boundary {l r u : Nat} (G : Finset (Edge l r u)) : Prop :=
  ∀ e ∈ G, (∀ i, e.2 ≠ src i) ∧ (∀ j, e.1 ≠ snk j)

def out {l r u : Nat} (F : Finset (Edge l r u)) (v : V l r u) : Nat :=
  (F.filter (fun e => e.1 = v)).card

def inc {l r u : Nat} (F : Finset (Edge l r u)) (v : V l r u) : Nat :=
  (F.filter (fun e => e.2 = v)).card

def Route {l r u : Nat} (F : Finset (Edge l r u)) (S : Finset (Fin l))
    (T : Finset (Fin r)) : Prop :=
  ∀ v : V l r u, inc F v ≤ 1 ∧ out F v ≤ 1 ∧
    out F v + (if v ∈ T.image snk then 1 else 0) =
      inc F v + (if v ∈ S.image src then 1 else 0)

def lift {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) : V l r u → World G
  | Sum.inl i => Sum.inl (Sum.inl i)
  | Sum.inr (Sum.inl i) => Sum.inr (b, Sum.inl i)
  | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j)

def arc {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G) : World G :=
  Sum.inr (b, Sum.inr e)

def start {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G) : World G :=
  if b then lift b e.val.2 else lift b e.val.1

def finish {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G) : World G :=
  if b then lift b e.val.1 else lift b e.val.2

def Adj {l r u : Nat} {G : Finset (Edge l r u)} (v w : World G) : Prop :=
  (∃ b e, v = start b e ∧ w = arc b e) ∨ (∃ b e, v = arc b e ∧ w = finish b e)

def Use {l r u : Nat} {G : Finset (Edge l r u)} (S : Finset (Fin l)) (T : Finset (Fin r))
    (H : Finset (Hid G)) : World G → Prop :=
  Sum.elim (Sum.elim (fun i => i ∈ S) (fun j => j ∈ T)) (fun h => h ∈ H)

theorem lift_ne_arc {l r u : Nat} {G : Finset (Edge l r u)} (a b : Bool)
    (v : V l r u) (e : ↥G) : (lift (G:=G) a v) ≠ arc b e := by
  rcases v with i | i | j <;> simp [lift,arc]

theorem lift_injective {l r u : Nat} {G : Finset (Edge l r u)} (a : Bool) :
    Function.Injective (lift (G:=G) a) := by
  rintro (i | i | i) (j | j | j) he <;> simp [lift] at he ⊢ <;> assumption

theorem arc_eq {l r u : Nat} {G : Finset (Edge l r u)} {a b : Bool} {e f : ↥G}
    (he : arc a e = arc b f) : a = b ∧ e = f := by
  simpa only [arc, Sum.inr.injEq, Prod.mk.injEq] using he

end PEqualNP.Outside.L_lib_2729.Base

namespace PEqualNP.Outside.L_lib_2729.Routes

open Base

variable {l r u : Nat}
variable {G F : Finset (Edge l r u)} {S : Finset (Fin l)} {T : Finset (Fin r)}

theorem source (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T) (i : Fin l) :
    inc F (src i) = 0 ∧ out F (src i) = if i ∈ S then 1 else 0 := by
  have hz : inc F (src i) = 0 := by
    rw [inc, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e hm
    obtain ⟨he,he'⟩ := Finset.mem_filter.mp hm
    exact (hB e (hF he)).1 i he'
  have eq := (hR (src i)).2.2
  rw [hz] at eq
  exact ⟨hz,by simpa [src,snk] using eq⟩

theorem sink (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T) (j : Fin r) :
    out F (snk j) = 0 ∧ inc F (snk j) = if j ∈ T then 1 else 0 := by
  have hz : out F (snk j) = 0 := by
    rw [out, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e hm
    obtain ⟨he,he'⟩ := Finset.mem_filter.mp hm
    exact (hB e (hF he)).2 j he'
  have eq := (hR (snk j)).2.2
  rw [hz] at eq
  exact ⟨hz,by simpa [src,snk] using eq.symm⟩

theorem middle (hR : Route F S T) (i : Fin u) : inc F (mid i) = out F (mid i) := by
  simpa [src,snk,mid,eq_comm] using (hR (mid i)).2.2

noncomputable def internal (F : Finset (Edge l r u)) : Finset (Fin u) := by
  classical
  exact Finset.univ.filter (fun i => ∃ e ∈ F, e.1 = mid i)

theorem mem_internal (i : Fin u) : i ∈ internal F ↔ ∃ e ∈ F, e.1 = mid i := by
  classical
  simp [internal]

theorem out_one (hR : Route F S T) (v : V l r u) :
    out F v = 1 ↔ ∃ e ∈ F, e.1 = v := by
  rw [show out F v = 1 ↔ 0 < out F v by have := (hR v).2.1; omega]
  simp [out,Finset.card_pos,Finset.Nonempty]

theorem inc_one (hR : Route F S T) (v : V l r u) :
    inc F v = 1 ↔ ∃ e ∈ F, e.2 = v := by
  rw [show inc F v = 1 ↔ 0 < inc F v by have := (hR v).1; omega]
  simp [inc,Finset.card_pos,Finset.Nonempty]

theorem fst_injOn (hR : Route F S T) : Set.InjOn (Prod.fst : Edge l r u → V l r u) (↑F) := by
  intro a ha b hb he
  have hcard : (F.filter (fun e => e.1 = a.1)).card ≤ 1 := (hR a.1).2.1
  exact (Finset.card_le_one.mp hcard) a (Finset.mem_filter.mpr ⟨ha,rfl⟩)
    b (Finset.mem_filter.mpr ⟨hb,he.symm⟩)

theorem snd_injOn (hR : Route F S T) : Set.InjOn (Prod.snd : Edge l r u → V l r u) (↑F) := by
  intro a ha b hb he
  have hcard : (F.filter (fun e => e.2 = a.2)).card ≤ 1 := (hR a.2).1
  exact (Finset.card_le_one.mp hcard) a (Finset.mem_filter.mpr ⟨ha,rfl⟩)
    b (Finset.mem_filter.mpr ⟨hb,he.symm⟩)

theorem card_route (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T) :
    F.card = S.card+(internal F).card := by
  classical
  have decomp : F.image Prod.fst = S.image src ∪ (internal F).image mid := by
    ext v
    rcases v with i | i | j
    · change src i ∈ F.image Prod.fst ↔ _
      rw [Finset.mem_image, ← out_one hR, (source hB hF hR i).2]
      by_cases hi : i ∈ S <;> simp [src,mid,hi]
    · change mid i ∈ F.image Prod.fst ↔ _
      rw [Finset.mem_image, ← mem_internal]
      simp [src,mid]
    · change snk j ∈ F.image Prod.fst ↔ _
      rw [Finset.mem_image, ← out_one hR, (sink hB hF hR j).1]
      simp [src,snk,mid]
  have hd : Disjoint (S.image (src (r:=r) (u:=u))) ((internal F).image mid) := by
    rw [Finset.disjoint_left]
    intro v h hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hs
    cases eq
  have hsrc : Function.Injective (@src l r u) := Sum.inl_injective
  have hmid : Function.Injective (@mid l r u) := Sum.inr_injective.comp Sum.inl_injective
  rw [← Finset.card_image_of_injOn (fst_injOn hR),decomp,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective S hsrc, Finset.card_image_of_injective (internal F) hmid]

end PEqualNP.Outside.L_lib_2729.Routes

namespace PEqualNP.Outside.L_lib_2729.Det

def Good {α : Type*} (use : α → Prop) (adj : α → α → Prop) (π : Equiv.Perm α) : Prop :=
  ∀ i, (use i → adj i (π i)) ∧ (¬use i → π i = i)

theorem preserves {α : Type*} {use : α → Prop} {adj : α → α → Prop} {π : Equiv.Perm α}
    (h : Good use adj π) (i : α) : use (π i) ↔ use i := by
  classical
  constructor
  · intro hi
    by_contra hn
    exact hn (by simpa only [(h i).2 hn] using hi)
  · intro hi
    by_contra hn
    have eq : π i = i := π.injective ((h (π i)).2 hn)
    exact hn (by simpa only [eq] using hi)

theorem good_unique_of_successor {α : Type*} {use : α → Prop} {adj : α → α → Prop}
    (hOut : ∀ i, use i → ∃! j, use j ∧ adj i j)
    {π σ : Equiv.Perm α} (hp : Good use adj π) (hs : Good use adj σ) : π = σ := by
  classical
  apply Equiv.ext
  intro i
  by_cases hi : use i
  · obtain ⟨j, _, unique⟩ := hOut i hi
    exact (unique _ ⟨(preserves hp i).mpr hi, (hp i).1 hi⟩).trans
      (unique _ ⟨(preserves hs i).mpr hi, (hs i).1 hi⟩).symm
  · exact ((hp i).2 hi).trans ((hs i).2 hi).symm

theorem exists_good_of_unique {α : Type*} {use : α → Prop} {adj : α → α → Prop}
    (hOut : ∀ i, use i → ∃! j, use j ∧ adj i j)
    (hIn : ∀ j, use j → ∃! i, use i ∧ adj i j) : ∃ π : Equiv.Perm α, Good use adj π := by
  classical
  let next (i : α) := if hi : use i then Classical.choose ((hOut i hi).exists) else i
  have nextOf (i : α) (hi : use i) : use (next i) ∧ adj i (next i) := by
    simpa only [next, dite_eq_left hi] using Classical.choose_spec ((hOut i hi).exists)
  have nextOfNot (i : α) (hi : ¬use i) : next i = i := by
    simp only [next, dite_eq_right hi]
  have nextUses (i : α) : use (next i) ↔ use i := by
    constructor
    · intro h
      by_contra hi
      exact hi (by simpa only [nextOfNot i hi] using h)
    · exact fun hi => (nextOf i hi).1
  have next_injective : Function.Injective next := by
    intro i j eq
    by_cases hi : use i
    · have hj : use j := (nextUses j).mp (eq ▸ (nextOf i hi).1)
      obtain ⟨k, _, unique⟩ := hIn (next j) (nextOf j hj).1
      exact (unique i ⟨hi, eq ▸ (nextOf i hi).2⟩).trans
        (unique j ⟨hj, (nextOf j hj).2⟩).symm
    · have hj : ¬use j := fun h => hi ((nextUses i).mp (eq.symm ▸ (nextOf j h).1))
      simpa only [nextOfNot i hi, nextOfNot j hj] using eq
  have next_surjective : Function.Surjective next := by
    intro j
    by_cases hj : use j
    · obtain ⟨i, ⟨hi, edge⟩, _⟩ := hIn j hj
      obtain ⟨k, _, unique⟩ := hOut i hi
      exact ⟨i, (unique _ (nextOf i hi)).trans (unique _ ⟨hj, edge⟩).symm⟩
    · exact ⟨j, nextOfNot j hj⟩
  exact ⟨Equiv.ofBijective next ⟨next_injective, next_surjective⟩,
    fun i => ⟨fun hi => (nextOf i hi).2, nextOfNot i⟩⟩

theorem nonzero_iff {α : Type*} [Fintype α] {K : Type*} [Field K]
    (use : α → Prop) (adj : α → α → Prop)
    (unique : ∀ π σ, Good use adj π → Good use adj σ → π = σ) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (Matrix.det fun i j : α => if use i then (if adj i j then (1 : K) else 0)
      else (if i = j then 1 else 0)) ≠ 0) ↔ ∃ π, Good use adj π := by
  classical
  let A : Matrix α α K := fun i j => if use i then (if adj i j then 1 else 0)
    else (if i = j then 1 else 0)
  let term (π : Equiv.Perm α) : K :=
    ((Equiv.Perm.sign π : ℤ) : K) * ∏ i, A i (π i)
  have expand : A.det = ∑ π : Equiv.Perm α, term π := calc
    A.det = A.transpose.det := (Matrix.det_transpose A).symm
    _ = _ := by simp only [Matrix.det_apply', Matrix.transpose_apply, term]
  have good_product (π : Equiv.Perm α) (hπ : Good use adj π) : ∏ i, A i (π i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : use i
    · simp [A, hi, (hπ i).1 hi]
    · simp [A, hi, (hπ i).2 hi]
  have bad_term (π : Equiv.Perm α) (hπ : ¬Good use adj π) : term π = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hπ
    have zero : A i (π i) = 0 := by
      by_cases h : use i
      · have edge : ¬adj i (π i) := fun a => hi ⟨fun _ => a, fun hn => (hn h).elim⟩
        simp [A, h, edge]
      · have fix : ¬i = π i := fun eq => hi ⟨fun hu => (h hu).elim, fun _ => eq.symm⟩
        simp [A, h, fix]
    have zero_prod : ∏ j, A j (π j) = 0 :=
      Finset.prod_eq_zero (f := fun j => A j (π j)) (Finset.mem_univ i) zero
    simp only [term, zero_prod, mul_zero]
  change A.det ≠ 0 ↔ ∃ π, Good use adj π
  constructor
  · intro h
    by_contra none
    apply h
    rw [expand]
    exact Finset.sum_eq_zero fun π _ => bad_term π (fun hπ => none ⟨π, hπ⟩)
  · rintro ⟨π, hπ⟩
    rw [expand, Finset.sum_eq_single_of_mem π (Finset.mem_univ π)]
    · change ((Equiv.Perm.sign π : ℤ) : K) * (∏ i, A i (π i)) ≠ 0
      rw [good_product _ hπ, mul_one]
      exact (Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign π)).ne_zero
    · intro σ _ hσ
      exact bad_term σ (fun hg => hσ (unique σ π hg hπ))

end PEqualNP.Outside.L_lib_2729.Det

namespace PEqualNP.Outside.L_lib_2729.Unique

open Base

private theorem start_ne_arc {l r u : Nat} {G : Finset (Edge l r u)}
    (b c : Bool) (e f : ↥G) : start b e ≠ arc c f := by
  cases b
  · simpa [start] using lift_ne_arc false c e.val.1 f
  · simpa [start] using lift_ne_arc true c e.val.2 f

private theorem finish_ne_arc {l r u : Nat} {G : Finset (Edge l r u)}
    (b c : Bool) (e f : ↥G) : finish b e ≠ arc c f := by
  cases b
  · simpa [finish] using lift_ne_arc false c e.val.2 f
  · simpa [finish] using lift_ne_arc true c e.val.1 f

theorem arc_next {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G)
    {w : World G} (h : Adj (arc b e) w) : w = finish b e := by
  rcases h with ⟨c, f, first, _⟩ | ⟨c, f, first, last⟩
  · exact (start_ne_arc c b f e first.symm).elim
  · obtain ⟨rfl, rfl⟩ := arc_eq first
    exact last

theorem arc_prev {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G)
    {v : World G} (h : Adj v (arc b e)) : v = start b e := by
  rcases h with ⟨c, f, first, last⟩ | ⟨c, f, _, last⟩
  · obtain ⟨rfl, rfl⟩ := arc_eq last
    exact first
  · exact (finish_ne_arc c b f e last.symm).elim

theorem arrives_arc {l r u : Nat} {G : Finset (Edge l r u)}
    {S : Finset (Fin l)} {T : Finset (Fin r)} {H : Finset (Hid G)}
    {π : Equiv.Perm (World G)} (good : Det.Good (Use S T H) Adj π)
    (b : Bool) (e : ↥G) (active : Use S T H (arc b e)) : π (start b e) = arc b e := by
  have hActive : Use S T H (π.symm (arc b e)) :=
    (Det.preserves good _).mp (by simpa only [Equiv.apply_symm_apply] using active)
  have edge : Adj (π.symm (arc b e)) (arc b e) := by
    simpa only [Equiv.apply_symm_apply] using (good (π.symm (arc b e))).1 hActive
  rw [← arc_prev b e edge, Equiv.apply_symm_apply]

theorem good_unique {l r u : Nat} {G : Finset (Edge l r u)} (S : Finset (Fin l))
    (T : Finset (Fin r)) (H : Finset (Hid G)) :
    ∀ π σ, Det.Good (Use S T H) Adj π → Det.Good (Use S T H) Adj σ → π = σ := by
  classical
  intro π σ hp hs
  apply Equiv.ext
  intro v
  by_cases active : Use S T H v
  · rcases (hp v).1 active with ⟨b, e, first, last⟩ | ⟨b, e, first, last⟩
    · subst v
      have outActive : Use S T H (arc b e) := last ▸ (Det.preserves hp _).mpr active
      exact last.trans (arrives_arc hs b e outActive).symm
    · subst v
      exact last.trans (arc_next b e ((hs (arc b e)).1 active)).symm
  · exact ((hp v).2 active).trans ((hs v).2 active).symm

end PEqualNP.Outside.L_lib_2729.Unique

namespace PEqualNP.Outside.L_lib_2729.Build

open Base
open Routes (internal)

noncomputable section

variable {l r u : Nat}
variable {G F : Finset (Edge l r u)} {S : Finset (Fin l)} {T : Finset (Fin r)}

private def edgePart (hF : F ⊆ G) : Finset ↥G :=
  F.attach.map ⟨fun e => ⟨e.val, hF e.property⟩, by
    intro e f h
    exact Subtype.ext (congrArg (fun a : ↥G => a.val) h)⟩

private theorem mem_edgePart (hF : F ⊆ G) (e : ↥G) :
    e ∈ edgePart hF ↔ e.val ∈ F := by
  rw [edgePart, Finset.mem_map]
  constructor
  · rintro ⟨f, _, hf⟩
    have he : f.val = e.val := congrArg Subtype.val hf
    exact he ▸ f.property
  · intro he
    exact ⟨⟨e.val, he⟩, Finset.mem_attach .., Subtype.ext rfl⟩

private def hidden (hF : F ⊆ G) : Finset (Hid G) :=
  (Finset.univ : Finset Bool).product ((internal F).disjSum (edgePart hF))

private theorem card_hidden (hF : F ⊆ G) :
    (hidden hF).card = 2 * ((internal F).card + F.card) := by
  simp [hidden, Finset.card_product, Finset.card_disjSum, edgePart]

private theorem use_arc (hF : F ⊆ G) (b : Bool) (e : ↥G) :
    Use S T (hidden hF) (arc b e) ↔ e.val ∈ F := by
  simp [Use, arc, hidden, mem_edgePart]

private theorem use_mid (hF : F ⊆ G) (b : Bool) (i : Fin u) :
    Use S T (hidden hF) (lift b (mid i)) ↔ i ∈ internal F := by
  simp [Use, lift, mid, hidden]

private theorem use_of_out (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (b : Bool) {v : V l r u} (hv : ∃ e ∈ F, e.1 = v) :
    Use S T (hidden hF) (lift b v) := by
  have ho := (Routes.out_one hR v).mpr hv
  rcases v with i | i | j
  · change i ∈ S
    change out F (src i) = 1 at ho
    rw [(Routes.source hB hF hR i).2] at ho
    by_contra hi
    simp [hi] at ho
  · exact (use_mid hF b i).mpr ((Routes.mem_internal i).mpr hv)
  · change out F (snk j) = 1 at ho
    rw [(Routes.sink hB hF hR j).1] at ho
    contradiction

private theorem use_of_inc (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (b : Bool) {v : V l r u} (hv : ∃ e ∈ F, e.2 = v) :
    Use S T (hidden hF) (lift b v) := by
  have hi := (Routes.inc_one hR v).mpr hv
  rcases v with i | i | j
  · change inc F (src i) = 1 at hi
    rw [(Routes.source hB hF hR i).1] at hi
    contradiction
  · apply use_of_out hB hF hR b
    exact (Routes.out_one hR (mid i)).mp ((Routes.middle hR i).symm.trans hi)
  · change j ∈ T
    change inc F (snk j) = 1 at hi
    rw [(Routes.sink hB hF hR j).2] at hi
    by_contra hj
    simp [hj] at hi

private theorem use_finish (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (b : Bool) (e : ↥G) (he : e.val ∈ F) :
    Use S T (hidden hF) (finish b e) := by
  cases b with
  | false => exact use_of_inc hB hF hR false ⟨e.val, he, rfl⟩
  | true => exact use_of_out hB hF hR true ⟨e.val, he, rfl⟩

private def outSide (b : Bool) : V l r u → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => b
  | Sum.inr (Sum.inr _) => true

private def tip (b : Bool) (e : Edge l r u) : V l r u :=
  if b then e.2 else e.1

private def forget : World G → Option (V l r u)
  | Sum.inl (Sum.inl i) => some (src i)
  | Sum.inl (Sum.inr j) => some (snk j)
  | Sum.inr (_, Sum.inl i) => some (mid i)
  | Sum.inr (_, Sum.inr _) => none

private theorem forget_lift (b : Bool) (v : V l r u) :
    forget (lift (G := G) b v) = some v := by
  rcases v with i | i | j <;> rfl

private theorem lift_eq_start (hB : Boundary G) (a : Bool) (v : V l r u)
    (b : Bool) (e : ↥G) :
    lift a v = start b e ↔ b = outSide a v ∧ tip b e.val = v := by
  have he : start b e = lift b (tip b e.val) := by cases b <;> rfl
  rw [he]
  constructor
  · intro h
    have hv : tip b e.val = v := Option.some.inj
      (by simpa only [forget_lift] using (congrArg forget h).symm)
    refine ⟨?_, hv⟩
    rw [hv] at h
    rcases v with i | i | j
    · cases b with
      | false => rfl
      | true => exact ((hB e.val e.property).1 i hv).elim
    · simpa [lift, outSide] using h.symm
    · cases b with
      | false => exact ((hB e.val e.property).2 j hv).elim
      | true => rfl
  · rintro ⟨rfl, hv⟩
    rw [hv]
    rcases v with i | i | j <;> rfl

private theorem exists_tip (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (b : Bool) (v : V l r u) (hv : Use S T (hidden hF) (lift b v)) :
    ∃ e ∈ F, tip (outSide b v) e = v := by
  rcases v with i | i | j
  · have hi : i ∈ S := hv
    apply (Routes.out_one hR (src i)).mp
    rw [(Routes.source hB hF hR i).2]
    simp [hi]
  · have hi := (Routes.mem_internal i).mp ((use_mid hF b i).mp hv)
    cases b with
    | false => exact hi
    | true =>
      apply (Routes.inc_one hR (mid i)).mp
      rw [Routes.middle hR i]
      exact (Routes.out_one hR (mid i)).mpr hi
  · have hj : j ∈ T := hv
    apply (Routes.inc_one hR (snk j)).mp
    rw [(Routes.sink hB hF hR j).2]
    simp [hj]

private theorem tip_injOn (hR : Route F S T) (b : Bool) :
    Set.InjOn (tip b) (F : Set (Edge l r u)) := by
  cases b with
  | false => exact Routes.fst_injOn hR
  | true => exact Routes.snd_injOn hR

private theorem world_cases (w : World G) :
    (∃ b v, w = lift b v) ∨ (∃ b e, w = arc b e) := by
  rcases w with (i | j) | ⟨b, i | e⟩
  · exact Or.inl ⟨false, src i, rfl⟩
  · exact Or.inl ⟨false, snk j, rfl⟩
  · exact Or.inl ⟨b, mid i, rfl⟩
  · exact Or.inr ⟨b, e, rfl⟩

private theorem unique_next (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (w : World G) (hw : Use S T (hidden hF) w) :
    ∃! w', Use S T (hidden hF) w' ∧ Adj w w' := by
  rcases world_cases w with ⟨b, v, rfl⟩ | ⟨b, e, rfl⟩
  · obtain ⟨e, he, htip⟩ := exists_tip hB hF hR b v hw
    let f : ↥G := ⟨e, hF he⟩
    refine ⟨arc (outSide b v) f,
      ⟨(use_arc hF _ _).mpr he, Or.inl ⟨outSide b v, f, ?_, rfl⟩⟩, ?_⟩
    · exact (lift_eq_start hB b v _ f).mpr ⟨rfl, htip⟩
    · intro w' h
      rcases h.2 with ⟨a, g, hvg, rfl⟩ | ⟨a, g, hvg, _⟩
      · obtain ⟨rfl, hg⟩ := (lift_eq_start hB b v a g).mp hvg
        have hgF := (use_arc hF _ _).mp h.1
        have hg' : g = f := Subtype.ext (tip_injOn hR _ hgF he (hg.trans htip.symm))
        rw [hg']
      · exact (lift_ne_arc b a v g hvg).elim
  · have he := (use_arc hF b e).mp hw
    refine ⟨finish b e, ⟨use_finish hB hF hR b e he, Or.inr ⟨b, e, rfl, rfl⟩⟩, ?_⟩
    intro w' h
    rcases h.2 with ⟨a, f, hef, _⟩ | ⟨a, f, hef, rfl⟩
    · have hs : start a f = lift a (tip a f.val) := by cases a <;> rfl
      rw [hs] at hef
      exact (lift_ne_arc a b _ e hef.symm).elim
    · obtain ⟨rfl, rfl⟩ := arc_eq hef
      rfl

private def flip : World G → World G
  | Sum.inl p => Sum.inl p
  | Sum.inr (b, h) => Sum.inr (!b, h)

private theorem flip_flip (w : World G) : flip (flip w) = w := by
  rcases w with p | ⟨b, h⟩
  · rfl
  · simp [flip]

private theorem flip_lift (b : Bool) (v : V l r u) :
    flip (lift (G := G) b v) = lift (!b) v := by
  rcases v with i | i | j <;> rfl

private theorem flip_arc (b : Bool) (e : ↥G) : flip (arc b e) = arc (!b) e := rfl

private theorem flip_start (b : Bool) (e : ↥G) :
    flip (start b e) = finish (!b) e := by
  cases b <;> simp [start, finish, flip_lift]

private theorem flip_finish (b : Bool) (e : ↥G) :
    flip (finish b e) = start (!b) e := by
  cases b <;> simp [start, finish, flip_lift]

private theorem flip_use (hF : F ⊆ G) (w : World G) :
    Use S T (hidden hF) (flip w) ↔ Use S T (hidden hF) w := by
  rcases w with p | ⟨b, x⟩
  · rfl
  · simp [flip, Use, hidden]

private theorem flip_adj {v w : World G} (h : Adj v w) : Adj (flip w) (flip v) := by
  rcases h with ⟨b, e, rfl, rfl⟩ | ⟨b, e, rfl, rfl⟩
  · exact Or.inr ⟨!b, e, flip_arc b e, flip_start b e⟩
  · exact Or.inl ⟨!b, e, flip_finish b e, flip_arc b e⟩

private theorem unique_prev (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (w : World G) (hw : Use S T (hidden hF) w) :
    ∃! w', Use S T (hidden hF) w' ∧ Adj w' w := by
  obtain ⟨s, hs, hu⟩ := unique_next hB hF hR (flip w) ((flip_use hF w).mpr hw)
  refine ⟨flip s, ⟨(flip_use hF s).mpr hs.1, ?_⟩, ?_⟩
  · simpa only [flip_flip] using flip_adj hs.2
  · intro y hy
    have he : flip y = s := hu _ ⟨(flip_use hF y).mpr hy.1, flip_adj hy.2⟩
    simpa only [flip_flip] using congrArg flip he

theorem witness (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T) {b : Nat}
    (hbudget : 4 * F.card ≤ b + 2 * S.card) :
    ∃ H : Finset (Hid G), H.card ≤ b ∧ ∃ π, Det.Good (Use S T H) Adj π := by
  refine ⟨hidden hF, ?_, Det.exists_good_of_unique (unique_next hB hF hR) (unique_prev hB hF hR)⟩
  rw [card_hidden]
  have hc := Routes.card_route hB hF hR
  omega

end

end PEqualNP.Outside.L_lib_2729.Build

namespace PEqualNP.Outside.L_lib_2729.Transport

open Base Det

variable {l r u : Nat}

abbrev Index (G : Finset (Edge l r u)) :=
  (Fin l ⊕ Fin r) ⊕ Fin (2*(u+G.card))

noncomputable def hidIndex (G : Finset (Edge l r u)) : Hid G ≃ Fin (2*(u+G.card)) :=
  (Fintype.equivFin (Hid G)).trans (finCongr (by
    simp [Hid,Fintype.card_prod,Fintype.card_sum]))

noncomputable def worldIndex (G : Finset (Edge l r u)) : World G ≃ Index G :=
  Equiv.sumCongr (Equiv.refl _) (hidIndex G)

noncomputable def matrix (G : Finset (Edge l r u)) : Matrix (Index G) (Index G) Bool :=
  fun i j => @decide (Adj ((worldIndex G).symm i) ((worldIndex G).symm j))
    (Classical.propDecidable _)

def Used {k : Nat} (S : Finset (Fin l)) (T : Finset (Fin r)) (H : Finset (Fin k)) :
    (Fin l ⊕ Fin r) ⊕ Fin k → Prop :=
  Sum.elim (Sum.elim (fun i => i ∈ S) (fun j => j ∈ T)) (fun h => h ∈ H)

theorem matrix_true (G : Finset (Edge l r u)) (i j : Index G) :
    matrix G i j = true ↔ Adj ((worldIndex G).symm i) ((worldIndex G).symm j) := by
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem used_index (G : Finset (Edge l r u)) (S : Finset (Fin l)) (T : Finset (Fin r))
    (H : Finset (Fin (2*(u+G.card)))) (w : World G) :
    Used S T H (worldIndex G w) ↔ Use S T (H.map (hidIndex G).symm.toEmbedding) w := by
  cases w with
  | inl w => cases w <;> rfl
  | inr h =>
      change hidIndex G h ∈ H ↔ h ∈ H.map (hidIndex G).symm.toEmbedding
      constructor
      · intro hh
        exact Finset.mem_map.mpr ⟨hidIndex G h,hh,(hidIndex G).symm_apply_apply h⟩
      · intro hh
        obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hh
        change (hidIndex G).symm i = h at he
        rw [← he,(hidIndex G).apply_symm_apply]
        exact hi

theorem good_index (G : Finset (Edge l r u)) (S : Finset (Fin l)) (T : Finset (Fin r))
    (H : Finset (Fin (2*(u+G.card)))) (π : Equiv.Perm (Index G)) :
    Good (Used S T H) (fun i j => matrix G i j = true) π ↔
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj
        ((worldIndex G).symm.permCongr π) := by
  let e := worldIndex G
  constructor
  · intro h w
    constructor
    · intro uw
      have mid := (h (e w)).1 ((used_index G S T H w).mpr uw)
      have hh := (matrix_true G (e w) (π (e w))).mp mid
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
    · intro uw
      have eq := (h (e w)).2 (fun hp => uw ((used_index G S T H w).mp hp))
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using
        congrArg e.symm eq
  · intro h i
    obtain ⟨w,rfl⟩ := e.surjective i
    constructor
    · intro uw
      apply (matrix_true G _ _).mpr
      have hh := (h w).1 ((used_index G S T H w).mp uw)
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
    · intro uw
      have eq := (h w).2 (fun hp => uw ((used_index G S T H w).mpr hp))
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply] using
        congrArg e eq

def accepts {K : Type*} [Field K] (G : Finset (Edge l r u)) (S : Finset (Fin l))
    (T : Finset (Fin r)) (H : Finset (Fin (2*(u+G.card)))) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Matrix.det (fun i j : Index G =>
    if Used S T H i then (if matrix G i j then (1 : K) else 0)
    else (if i = j then 1 else 0))) ≠ 0

theorem accepts_iff {K : Type*} [Field K] (G : Finset (Edge l r u))
    (S : Finset (Fin l)) (T : Finset (Fin r)) (H : Finset (Fin (2*(u+G.card))))
    (uniq : ∀ π σ,
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj π →
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj σ → π = σ) :
    accepts (K:=K) G S T H ↔ ∃ π : Equiv.Perm (World G),
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj π := by
  have eqcov : ∀ π σ, Good (Used S T H) (fun i j => matrix G i j = true) π →
      Good (Used S T H) (fun i j => matrix G i j = true) σ → π = σ := by
    intro π σ hp hs
    apply (worldIndex G).symm.permCongr.injective
    exact uniq _ _ ((good_index G S T H π).mp hp) ((good_index G S T H σ).mp hs)
  calc
    _ ↔ ∃ π : Equiv.Perm (Index G), Good (Used S T H) (fun i j => matrix G i j = true) π :=
      Det.nonzero_iff (K:=K) _ _ eqcov
    _ ↔ _ := by
      constructor
      · rintro ⟨π,hp⟩
        exact ⟨_,(good_index G S T H π).mp hp⟩
      · rintro ⟨π,hp⟩
        obtain ⟨σ,rfl⟩ := (worldIndex G).symm.permCongr.surjective π
        exact ⟨σ,(good_index G S T H σ).mpr hp⟩

theorem map_back (G : Finset (Edge l r u)) (H : Finset (Hid G)) :
    (H.map (hidIndex G).toEmbedding).map (hidIndex G).symm.toEmbedding = H := by
  ext x
  simp [Finset.mem_map]

end PEqualNP.Outside.L_lib_2729.Transport

namespace PEqualNP.Outside.L_lib_2729.Extract

open PEqualNP.Outside.L_lib_2729.Base

variable {l r u : Nat} {G : Finset (Edge l r u)}
variable {S : Finset (Fin l)} {T : Finset (Fin r)} {H : Finset (Hid G)}
variable {π : Equiv.Perm (World G)}

private noncomputable def picked (H : Finset (Hid G)) (b : Bool) : Finset (↥G) := by
  classical
  exact Finset.univ.filter (fun e => (b, Sum.inr e) ∈ H)

private theorem mem_picked {b : Bool} {e : ↥G} :
    e ∈ picked H b ↔ (b, Sum.inr e) ∈ H := by
  classical
  simp [picked]

private noncomputable def edges (H : Finset (Hid G)) (b : Bool) : Finset (Edge l r u) :=
  (picked H b).image Subtype.val

private theorem mem_edges {b : Bool} {e : Edge l r u} :
    e ∈ edges H b ↔ ∃ p ∈ picked H b, (p : Edge l r u) = e := Finset.mem_image

private theorem subset_graph (b : Bool) : edges H b ⊆ G := by
  intro e he
  obtain ⟨p,_,rfl⟩ := mem_edges.mp he
  exact p.property

private theorem start_ne_arc {b c : Bool} (e f : ↥G) : start b e ≠ arc c f := by
  cases b
  · exact lift_ne_arc false c e.val.1 f
  · exact lift_ne_arc true c e.val.2 f

private theorem finish_ne_arc {b c : Bool} (e f : ↥G) : finish b e ≠ arc c f := by
  cases b
  · exact lift_ne_arc false c e.val.2 f
  · exact lift_ne_arc true c e.val.1 f

private theorem trace (h : Det.Good (Use S T H) Adj π) {b : Bool} {e : ↥G}
    (he : e ∈ picked H b) :
    π (start b e) = arc b e ∧ π (arc b e) = finish b e ∧
      Use S T H (start b e) ∧ Use S T H (finish b e) := by
  have used : Use S T H (arc b e) := mem_picked.mp he
  have toFinish : π (arc b e) = finish b e := by
    rcases (h (arc b e)).1 used with ⟨c,f,hv,_⟩ | ⟨c,f,hv,hw⟩
    · exact (start_ne_arc f e hv.symm).elim
    · obtain ⟨rfl,rfl⟩ := arc_eq hv
      exact hw
  obtain ⟨w, hw⟩ := π.surjective (arc b e)
  have usedW : Use S T H w := (Det.preserves h w).mp (hw.symm ▸ used)
  have adjW := (h w).1 usedW
  rw [hw] at adjW
  rcases adjW with ⟨c,f,hv,ha⟩ | ⟨c,f,_,ha⟩
  · obtain ⟨rfl,rfl⟩ := arc_eq ha
    exact ⟨by simpa only [hv] using hw,toFinish,by simpa only [hv] using usedW,
      toFinish ▸ (Det.preserves h (arc b e)).mpr used⟩
  · exact (finish_ne_arc f e ha.symm).elim

private theorem endpoints (h : Det.Good (Use S T H) Adj π) {b : Bool} {e : ↥G}
    (he : e ∈ picked H b) : Use S T H (lift b e.val.1) ∧ Use S T H (lift b e.val.2) := by
  have hpair := (trace h he).2.2
  cases b
  · exact hpair
  · exact hpair.symm

private theorem unique_endpoint (h : Det.Good (Use S T H) Adj π) {b : Bool}
    {e f : ↥G} (he : e ∈ picked H b) (hf : f ∈ picked H b)
    (same : e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) : e = f := by
  obtain ⟨hstart,hfinish,_,_⟩ := trace h he
  obtain ⟨fstart,ffinish,_,_⟩ := trace h hf
  have byStart (eq : start b e = start b f) : e = f :=
    (arc_eq (hstart.symm.trans ((congrArg π eq).trans fstart))).2
  have byFinish (eq : finish b e = finish b f) : e = f :=
    (arc_eq (π.injective (hfinish.trans (eq.trans ffinish.symm)))).2
  cases b <;> rcases same with heq | heq
  · exact byStart (congrArg (lift false) heq)
  · exact byFinish (congrArg (lift false) heq)
  · exact byFinish (congrArg (lift true) heq)
  · exact byStart (congrArg (lift true) heq)

private theorem find_start (h : Det.Good (Use S T H) Adj π) (b : Bool) (v : V l r u)
    (hu : Use S T H (lift b v)) :
    ∃ (c : Bool) (e : ↥G), e ∈ picked H c ∧ lift (G := G) b v = start c e := by
  rcases (h (lift b v)).1 hu with ⟨c,e,hs,ha⟩ | ⟨c,e,hs,_⟩
  · have used := (Det.preserves h (lift b v)).mpr hu
    rw [ha] at used
    exact ⟨c,e,mem_picked.mpr used,hs⟩
  · exact (lift_ne_arc b c v e hs).elim

private theorem find_finish (h : Det.Good (Use S T H) Adj π) (b : Bool) (v : V l r u)
    (hu : Use S T H (lift b v)) :
    ∃ (c : Bool) (e : ↥G), e ∈ picked H c ∧ lift (G := G) b v = finish c e := by
  obtain ⟨w,hw⟩ := π.surjective (lift b v)
  have used := (Det.preserves h w).mp (hw.symm ▸ hu)
  have outW := (h w).1 used
  rw [hw] at outW
  rcases outW with ⟨c,e,_,ha⟩ | ⟨c,e,ha,hf⟩
  · exact (lift_ne_arc b c v e ha).elim
  · rw [ha] at used
    exact ⟨c,e,mem_picked.mpr used,hf⟩

private theorem source_tail (h : Det.Good (Use S T H) Adj π) (hB : Boundary G)
    (b : Bool) {i : Fin l} (hi : i ∈ S) :
    ∃ e ∈ picked H b, e.val.1 = src i := by
  cases b
  · obtain ⟨c,e,he,hs⟩ := find_start h false (src i) hi
    cases c
    · exact ⟨e,he,lift_injective (G := G) false hs.symm⟩
    · exact ((hB e.val e.property).1 i (lift_injective (G := G) true hs.symm)).elim
  · obtain ⟨c,e,he,hf⟩ := find_finish h true (src i) hi
    cases c
    · exact ((hB e.val e.property).1 i (lift_injective (G := G) false hf.symm)).elim
    · exact ⟨e,he,lift_injective (G := G) true hf.symm⟩

private theorem sink_head (h : Det.Good (Use S T H) Adj π) (hB : Boundary G)
    (b : Bool) {j : Fin r} (hj : j ∈ T) :
    ∃ e ∈ picked H b, e.val.2 = snk j := by
  cases b
  · obtain ⟨c,e,he,hf⟩ := find_finish h false (snk j) hj
    cases c
    · exact ⟨e,he,lift_injective (G := G) false hf.symm⟩
    · exact ((hB e.val e.property).2 j (lift_injective (G := G) true hf.symm)).elim
  · obtain ⟨c,e,he,hs⟩ := find_start h true (snk j) hj
    cases c
    · exact ((hB e.val e.property).2 j (lift_injective (G := G) false hs.symm)).elim
    · exact ⟨e,he,lift_injective (G := G) true hs.symm⟩

private theorem lift_eq_mid {b c : Bool} {v : V l r u} {i : Fin u}
    (eq : lift (G := G) c v = lift b (mid i)) : c = b ∧ v = mid i := by
  rcases v with a | j | k
  · simp [lift,mid] at eq
  · simpa [lift,mid] using eq
  · simp [lift,mid] at eq

private theorem middle_incident (h : Det.Good (Use S T H) Adj π) (b : Bool) (i : Fin u)
    (hi : (b, Sum.inl i) ∈ H) :
    (∃ e ∈ picked H b, e.val.1 = mid i) ∧ (∃ e ∈ picked H b, e.val.2 = mid i) := by
  obtain ⟨c,e,he,hs⟩ := find_start h b (mid i) hi
  obtain ⟨d,f,hf,ht⟩ := find_finish h b (mid i) hi
  obtain ⟨hc,hstart⟩ := lift_eq_mid (G := G) (show
    lift c (if c then e.val.2 else e.val.1) = lift b (mid i) by cases c <;> exact hs.symm)
  obtain ⟨hd,hfinish⟩ := lift_eq_mid (G := G) (show
    lift d (if d then f.val.1 else f.val.2) = lift b (mid i) by cases d <;> exact ht.symm)
  subst c d
  cases b
  · exact ⟨⟨e,he,hstart⟩,⟨f,hf,hfinish⟩⟩
  · exact ⟨⟨f,hf,hfinish⟩,⟨e,he,hstart⟩⟩

private theorem filter_edges (b : Bool) (p : Edge l r u → Prop) [DecidablePred p] :
    ((edges H b).filter p).card =
      ((picked H b).filter (fun e => p e.val)).card := by
  have same : (edges H b).filter p =
      ((picked H b).filter (fun e => p e.val)).image Subtype.val := by
    ext a
    simp only [Finset.mem_filter, mem_edges, Finset.mem_image]
    constructor
    · rintro ⟨⟨e,he,rfl⟩,ha⟩
      exact ⟨e,⟨he,ha⟩,rfl⟩
    · rintro ⟨e,⟨he,ha⟩,rfl⟩
      exact ⟨⟨e,he,rfl⟩,ha⟩
  rw [same, Finset.card_image_of_injective _ Subtype.val_injective]

private theorem at_most_one {α : Type*} (E : Finset α) (p : α → Prop) [DecidablePred p]
    (h : (E.filter p).card ≤ 1) :
    (E.filter p).card = if ∃ e ∈ E, p e then 1 else 0 := by
  classical
  have yes : 0 < (E.filter p).card ↔ ∃ e ∈ E, p e := by
    simp [Finset.card_pos,Finset.Nonempty]
  by_cases hit : ∃ e ∈ E, p e
  · rw [ite_eq_left hit]
    have pos := yes.mpr hit
    omega
  · rw [ite_eq_right hit]
    have pos := yes.not.mpr hit
    omega

private theorem local_counts (h : Det.Good (Use S T H) Adj π) (b : Bool) (v : V l r u) :
    inc (edges H b) v ≤ 1 ∧ out (edges H b) v ≤ 1 ∧
      inc (edges H b) v = (if ∃ e ∈ picked H b, e.val.2 = v then 1 else 0) ∧
      out (edges H b) v = (if ∃ e ∈ picked H b, e.val.1 = v then 1 else 0) := by
  classical
  have hIn := filter_edges (H := H) b (fun e => e.2 = v)
  have hOut := filter_edges (H := H) b (fun e => e.1 = v)
  have incBound : ((picked H b).filter (fun e => e.val.2 = v)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a c ha hc
    obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hc,ec⟩ := Finset.mem_filter.mp hc
    exact unique_endpoint h ha hc (Or.inr (ea.trans ec.symm))
  have outBound : ((picked H b).filter (fun e => e.val.1 = v)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a c ha hc
    obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hc,ec⟩ := Finset.mem_filter.mp hc
    exact unique_endpoint h ha hc (Or.inl (ea.trans ec.symm))
  refine ⟨?_,?_,hIn.trans (at_most_one _ _ incBound),
    hOut.trans (at_most_one _ _ outBound)⟩
  · change ((edges H b).filter (fun e => e.2 = v)).card ≤ 1
    rwa [hIn]
  · change ((edges H b).filter (fun e => e.1 = v)).card ≤ 1
    rwa [hOut]

private theorem route (h : Det.Good (Use S T H) Adj π) (hB : Boundary G) (b : Bool) :
    Route (edges H b) S T := by
  classical
  intro v
  obtain ⟨hi,ho,hinc,hout⟩ := local_counts h b v
  refine ⟨hi,ho,?_⟩
  rw [hinc,hout]
  rcases v with i | i | j
  · have noHead : ¬ ∃ e ∈ picked H b, e.val.2 = src i := by
      rintro ⟨e,_,eq⟩
      exact (hB e.val e.property).1 i eq
    have tail : (∃ e ∈ picked H b, e.val.1 = src i) ↔ i ∈ S := by
      constructor
      · rintro ⟨e,he,eq⟩
        have used := (endpoints h he).1
        rw [eq] at used
        exact used
      · exact source_tail h hB b
    change ¬ ∃ e ∈ picked H b, e.val.2 = Sum.inl i at noHead
    change (∃ e ∈ picked H b, e.val.1 = Sum.inl i) ↔ i ∈ S at tail
    simp only [noHead, tail, ite_false]
    simp [src,snk]
  · have tail : (∃ e ∈ picked H b, e.val.1 = mid i) ↔ (b, Sum.inl i) ∈ H := by
      constructor
      · rintro ⟨e,he,eq⟩
        have used := (endpoints h he).1
        rw [eq] at used
        exact used
      · exact fun hi => (middle_incident h b i hi).1
    have head : (∃ e ∈ picked H b, e.val.2 = mid i) ↔ (b, Sum.inl i) ∈ H := by
      constructor
      · rintro ⟨e,he,eq⟩
        have used := (endpoints h he).2
        rw [eq] at used
        exact used
      · exact fun hi => (middle_incident h b i hi).2
    change (∃ e ∈ picked H b, e.val.1 = Sum.inr (Sum.inl i)) ↔ _ at tail
    change (∃ e ∈ picked H b, e.val.2 = Sum.inr (Sum.inl i)) ↔ _ at head
    simp only [tail, head]
    simp [src,snk]
  · have noTail : ¬ ∃ e ∈ picked H b, e.val.1 = snk j := by
      rintro ⟨e,_,eq⟩
      exact (hB e.val e.property).2 j eq
    have head : (∃ e ∈ picked H b, e.val.2 = snk j) ↔ j ∈ T := by
      constructor
      · rintro ⟨e,he,eq⟩
        have used := (endpoints h he).2
        rw [eq] at used
        exact used
      · exact sink_head h hB b
    change ¬ ∃ e ∈ picked H b, e.val.1 = Sum.inr (Sum.inr j) at noTail
    change (∃ e ∈ picked H b, e.val.2 = Sum.inr (Sum.inr j)) ↔ j ∈ T at head
    simp only [noTail, head, ite_false]
    simp [src,snk]

private def side (H : Finset (Hid G)) (b : Bool) : Finset (Hid G) :=
  H.filter (fun x => x.1 = b)

private theorem bit_bound (h : Det.Good (Use S T H) Adj π) (hB : Boundary G) (b : Bool) :
    2 * (edges H b).card ≤ (side H b).card + S.card := by
  classical
  let F := edges H b
  let arcs := (picked H b).image (fun e : ↥G => ((b,Sum.inr e) : Hid G))
  let mids := (Routes.internal F).image (fun i : Fin u => ((b,Sum.inl i) : Hid G))
  have mark (i : Fin u) (hi : i ∈ Routes.internal F) : (b,Sum.inl i) ∈ H := by
    obtain ⟨e,he,ht⟩ := (Routes.mem_internal i).mp hi
    obtain ⟨p,hp,rfl⟩ := mem_edges.mp he
    have used := (endpoints h hp).1
    rw [ht] at used
    exact used
  have arcSub : arcs ⊆ side H b := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨mem_picked.mp he,rfl⟩
  have midSub : mids ⊆ side H b := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨mark i hi,rfl⟩
  have disj : Disjoint arcs mids := by
    apply Finset.disjoint_left.mpr
    intro a ha hm
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hm
    cases congrArg Prod.snd eq
  have cardArcs : arcs.card = F.card := by
    have inj : Function.Injective (fun e : ↥G => ((b,Sum.inr e) : Hid G)) := by
      intro e f eq
      exact Sum.inr.inj (congrArg Prod.snd eq)
    dsimp [arcs,F,edges]
    rw [Finset.card_image_of_injective _ inj,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have cardMids : mids.card = (Routes.internal F).card := by
    apply Finset.card_image_of_injective
    intro i j eq
    exact Sum.inl.inj (congrArg Prod.snd eq)
  have both := Finset.card_le_card (Finset.union_subset arcSub midSub)
  rw [Finset.card_union_of_disjoint disj, cardArcs, cardMids] at both
  have cardF : F.card = S.card + (Routes.internal F).card :=
    Routes.card_route hB (subset_graph b) (route h hB b)
  change 2 * F.card ≤ _
  omega

theorem extract (hB : Boundary G) (h : Det.Good (Use S T H) Adj π) :
    ∃ F ⊆ G, Route F S T ∧ 4 * F.card ≤ H.card + 2 * S.card := by
  classical
  have h0 := bit_bound h hB false
  have h1 := bit_bound h hB true
  have split : (side H false).card + (side H true).card = H.card := by
    have cardSplit := Finset.card_filter_add_card_filter_not (s := H) (fun x => x.1 = false)
    have complement : H.filter (fun x => ¬ x.1 = false) = H.filter (fun x => x.1 = true) := by
      ext x
      simp only [Finset.mem_filter]
      cases x.1 <;> simp
    rw [complement] at cardSplit
    simpa only [side] using cardSplit
  by_cases smaller : (edges H false).card ≤ (edges H true).card
  · exact ⟨edges H false,subset_graph false,route h hB false,by omega⟩
  · exact ⟨edges H true,subset_graph true,route h hB true,by omega⟩

end PEqualNP.Outside.L_lib_2729.Extract

namespace PEqualNP.Outside.L_lib_2729.Solve

open Base Transport

variable {l r u : Nat} {G : Finset (Edge l r u)} {S : Finset (Fin l)} {T : Finset (Fin r)}

theorem route_literal (F : Finset (Edge l r u)) (S : Finset (Fin l)) (T : Finset (Fin r)) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     ∀ v : V l r u,
      let ci := (F.filter (fun e => e.2 = v)).card
      let co := (F.filter (fun e => e.1 = v)).card
      ci ≤ 1 ∧ co ≤ 1 ∧
        co + (if v ∈ T.image snk then 1 else 0) = ci + (if v ∈ S.image src then 1 else 0)) ↔
    Route F S T := by
  unfold Route inc out
  dsimp only
  apply forall_congr'
  intro v
  apply iff_of_eq
  congr <;> exact Subsingleton.elim _ _

theorem optimum {K : Type*} [Field K] {b : Nat} (hB : Boundary G)
    (extract : ∀ (H : Finset (Hid G)) (π : Equiv.Perm (World G)),
      Det.Good (Use S T H) (Adj (G:=G)) π →
        ∃ F ⊆ G, Route F S T ∧ 4*F.card ≤ H.card+2*S.card) :
    (∃ H : Finset (Fin (2*(u+G.card))), H.card ≤ b ∧ accepts (K:=K) G S T H) ↔
      ∃ F ⊆ G, Route F S T ∧ 4*F.card ≤ b+2*S.card := by
  constructor
  · rintro ⟨H,hbudget,hacc⟩
    have equiv := accepts_iff (K:=K) G S T H (Unique.good_unique S T _)
    obtain ⟨π,hp⟩ := equiv.mp hacc
    obtain ⟨F,hF,hr,hcost⟩ := extract _ π hp
    rw [Finset.card_map] at hcost
    exact ⟨F,hF,hr,hcost.trans (Nat.add_le_add_right hbudget _)⟩
  · rintro ⟨F,hF,hr,hcost⟩
    obtain ⟨H,hbudget,π,hp⟩ := Build.witness hB hF hr hcost
    let H' := H.map (hidIndex G).toEmbedding
    have hb' : H'.card ≤ b := by simpa only [H',Finset.card_map] using hbudget
    refine ⟨H',hb',?_⟩
    apply (accepts_iff (K:=K) G S T H' (Unique.good_unique S T _)).2
    exact ⟨π,by simpa only [H',map_back] using hp⟩

end PEqualNP.Outside.L_lib_2729.Solve

theorem PEqualNP.Outside.L_lib_2729 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ l r u : Nat,
      let V := Sum (Fin l) (Sum (Fin u) (Fin r))
      let src : Fin l → V := Sum.inl
      let snk : Fin r → V := fun j => Sum.inr (Sum.inr j)
      let clean := fun (G : Finset (V × V)) =>
        (∀ e ∈ G, (∀ i, e.2 ≠ src i) ∧ (∀ j, e.1 ≠ snk j)) ∧
        ∃ ht : V → Nat, ∀ e ∈ G, ht e.1 < ht e.2
      let route := fun (F : Finset (V × V)) (S : Finset (Fin l)) (T : Finset (Fin r)) =>
        ∀ v : V,
          let inc := (F.filter (fun e => e.2 = v)).card
          let out := (F.filter (fun e => e.1 = v)).card
          inc ≤ 1 ∧ out ≤ 1 ∧
            out + (if v ∈ T.image snk then 1 else 0) =
            inc + (if v ∈ S.image src then 1 else 0)
      ∀ G : Finset (V × V), clean G →
        let k := 2*(u+G.card)
        let W := Sum (Sum (Fin l) (Fin r)) (Fin k)
        ∃ C : Matrix W W Bool, ∀ (K : Type) [Field K],
          let accepts := fun (S : Finset (Fin l)) (T : Finset (Fin r)) (H : Finset (Fin k)) =>
            let use := Sum.elim (Sum.elim (fun i => i ∈ S) (fun j => j ∈ T)) (fun h => h ∈ H)
            (Matrix.det (fun i j : W => if use i then (if C i j then (1 : K) else 0)
              else (if i = j then 1 else 0))) ≠ 0
          ∀ (S : Finset (Fin l)) (T : Finset (Fin r)) (b : Nat),
            (∃ H : Finset (Fin k), H.card ≤ b ∧ accepts S T H) ↔
            ∃ F : Finset (V × V), F ⊆ G ∧ route F S T ∧ 4*F.card ≤ b+2*S.card := by
  intro l r u
  dsimp only
  intro G hG
  refine ⟨PEqualNP.Outside.L_lib_2729.Transport.matrix G, ?_⟩
  intro K _ S T b
  refine Iff.trans (PEqualNP.Outside.L_lib_2729.Solve.optimum (K:=K) (G:=G)
    (S:=S) (T:=T) (b:=b) hG.1 (fun _ _ h => PEqualNP.Outside.L_lib_2729.Extract.extract hG.1 h)) ?_
  constructor
  · rintro ⟨F,hF,hR,hcost⟩
    exact ⟨F,hF,(PEqualNP.Outside.L_lib_2729.Solve.route_literal F S T).2 hR,hcost⟩
  · rintro ⟨F,hF,hR,hcost⟩
    exact ⟨F,hF,(PEqualNP.Outside.L_lib_2729.Solve.route_literal F S T).1 hR,hcost⟩
