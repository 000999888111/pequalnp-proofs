import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1508

variable {α : Type*} [DecidableEq α]

def tmeet (S X Y : Finset α) : Finset α := ((X ∩ Y) \ S) ∪ ((X ∪ Y) ∩ S)
def tjoin (S X Y : Finset α) : Finset α := ((X ∪ Y) \ S) ∪ ((X ∩ Y) ∩ S)

def Cover (G : Finset (α × α)) (C : Finset α) : Prop := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
def Opt (G : Finset (α × α)) (w : α → Nat) (C : Finset α) : Prop :=
  Cover G C ∧ ∀ B, Cover G B → C.sum w ≤ B.sum w
def Bip (G : Finset (α × α)) (D S : Finset α) : Prop :=
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)

theorem mem_tmeet {S X Y : Finset α} {v : α} :
    v ∈ tmeet S X Y ↔ (v ∈ X ∧ v ∈ Y ∧ v ∉ S) ∨ ((v ∈ X ∨ v ∈ Y) ∧ v ∈ S) := by
  simp only [tmeet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

theorem mem_tjoin {S X Y : Finset α} {v : α} :
    v ∈ tjoin S X Y ↔ ((v ∈ X ∨ v ∈ Y) ∧ v ∉ S) ∨ (v ∈ X ∧ v ∈ Y ∧ v ∈ S) := by
  simp only [tjoin, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

theorem cover_tmeet_tjoin {G : Finset (α × α)} {D S B C : Finset α}
    (hb : Bip G D S) (hB : Cover G B) (hC : Cover G C) (hD : B ∩ D = C ∩ D) :
    Cover G (tmeet S B C) ∧ Cover G (tjoin S B C) := by
  have key : ∀ v, v ∈ D → (v ∈ B ↔ v ∈ C) := by
    intro v hv
    have := congrArg (fun T => v ∈ T) hD
    simp only [Finset.mem_inter, eq_iff_iff] at this
    tauto
  constructor <;> intro e he
  all_goals
    have h1 := hB e he
    have h2 := hC e he
    have h3 := hb e he
    have k1 := key e.1
    have k2 := key e.2
    clear key hb hB hC hD
    simp only [mem_tmeet, mem_tjoin]
    by_cases hd1 : e.1 ∈ D <;> by_cases hd2 : e.2 ∈ D <;> by_cases hs1 : e.1 ∈ S <;>
      by_cases hs2 : e.2 ∈ S <;> simp only [hd1, hd2, hs1, hs2, not_true_eq_false,
        not_false_eq_true, true_implies, false_implies, and_true, and_false, or_false,
        false_or, iff_true, iff_false] at h3 k1 k2 ⊢ <;> tauto

theorem sum_tmeet_add_tjoin (S X Y : Finset α) (w : α → Nat) :
    (tmeet S X Y).sum w + (tjoin S X Y).sum w = X.sum w + Y.sum w := by
  have hu : tmeet S X Y ∪ tjoin S X Y = X ∪ Y := by
    ext v; simp only [Finset.mem_union, mem_tmeet, mem_tjoin]; tauto
  have hi : tmeet S X Y ∩ tjoin S X Y = X ∩ Y := by
    ext v; simp only [Finset.mem_inter, mem_tmeet, mem_tjoin]; tauto
  rw [← Finset.sum_union_inter, hu, hi, Finset.sum_union_inter]

theorem opt_tmeet_tjoin {G : Finset (α × α)} {w : α → Nat} {D S B C : Finset α}
    (hb : Bip G D S) (hB : Opt G w B) (hC : Opt G w C) (hD : B ∩ D = C ∩ D) :
    Opt G w (tmeet S B C) ∧ Opt G w (tjoin S B C) := by
  obtain ⟨cm, cj⟩ := cover_tmeet_tjoin hb hB.1 hC.1 hD
  have hs := sum_tmeet_add_tjoin S B C w
  have a1 := hB.2 _ cm
  have a2 := hC.2 _ cj
  have a3 := hB.2 _ hC.1
  have a4 := hC.2 _ hB.1
  refine ⟨⟨cm, fun T hT => ?_⟩, ⟨cj, fun T hT => ?_⟩⟩
  · have := hB.2 T hT; omega
  · have := hB.2 T hT; omega

theorem tmeet_inter_D {D S B C : Finset α} (hD : B ∩ D = C ∩ D) :
    tmeet S B C ∩ D = B ∩ D ∧ tjoin S B C ∩ D = B ∩ D := by
  have key : ∀ v, v ∈ D → (v ∈ B ↔ v ∈ C) := by
    intro v hv
    have := congrArg (fun T => v ∈ T) hD
    simp only [Finset.mem_inter, eq_iff_iff] at this
    tauto
  constructor <;> ext v <;> have := key v <;>
    simp only [Finset.mem_inter, mem_tmeet, mem_tjoin] <;> tauto

theorem subset_disjoint_tmeet_tjoin {S I O B C : Finset α}
    (hIB : I ⊆ B) (hIC : I ⊆ C) (hOB : Disjoint O B) (hOC : Disjoint O C) :
    (I ⊆ tmeet S B C ∧ Disjoint O (tmeet S B C)) ∧
    (I ⊆ tjoin S B C ∧ Disjoint O (tjoin S B C)) := by
  simp only [Finset.subset_iff, Finset.disjoint_left, mem_tmeet, mem_tjoin] at *
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, ⟨fun v hv => ?_, fun v hv => ?_⟩⟩ <;>
    first
    | (have := hIB hv; have := hIC hv; tauto)
    | (have := hOB hv; have := hOC hv; tauto)

theorem view_tmeet_tjoin {k : Nat} (p : Fin k → α) (S B C : Finset α) :
    let view := fun (T : Finset α) => Finset.univ.filter (fun i => p i ∈ T)
    view (tmeet S B C) = tmeet (view S) (view B) (view C) ∧
    view (tjoin S B C) = tjoin (view S) (view B) (view C) := by
  constructor <;> ext i <;> simp [mem_tmeet, mem_tjoin]

theorem cover_weight_ge (G : Finset (α × α)) (w : α → Nat) (y : α × α → Nat)
    (hy : ∀ v, (G.filter (fun e => e.1 = v ∨ e.2 = v)).sum y ≤ w v)
    (B : Finset α) (hB : Cover G B) : G.sum y ≤ B.sum w := by
  calc G.sum y ≤ ∑ e ∈ G, ∑ v ∈ B, (if e.1 = v ∨ e.2 = v then y e else 0) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        rcases hB e he with h | h
        · calc y e = (if e.1 = e.1 ∨ e.2 = e.1 then y e else 0) := by simp
            _ ≤ _ := Finset.single_le_sum
              (f := fun v => if e.1 = v ∨ e.2 = v then y e else 0) (fun _ _ => Nat.zero_le _) h
        · calc y e = (if e.1 = e.2 ∨ e.2 = e.2 then y e else 0) := by simp
            _ ≤ _ := Finset.single_le_sum
              (f := fun v => if e.1 = v ∨ e.2 = v then y e else 0) (fun _ _ => Nat.zero_le _) h
    _ = ∑ v ∈ B, ∑ e ∈ G, (if e.1 = v ∨ e.2 = v then y e else 0) := Finset.sum_comm
    _ = ∑ v ∈ B, (G.filter (fun e => e.1 = v ∨ e.2 = v)).sum y := by
        simp only [Finset.sum_filter]
    _ ≤ B.sum w := Finset.sum_le_sum (fun v _ => hy v)

theorem opt_of_packing (G : Finset (α × α)) (w : α → Nat) (y : α × α → Nat)
    (hy : ∀ v, (G.filter (fun e => e.1 = v ∨ e.2 = v)).sum y ≤ w v)
    (C : Finset α) (hC : Cover G C) (hCw : C.sum w ≤ G.sum y) : Opt G w C :=
  ⟨hC, fun B hB => hCw.trans (cover_weight_ge G w y hy B hB)⟩

theorem slack_edge (G : Finset (α × α)) (w : α → Nat) (y : α × α → Nat)
    (hy : ∀ v, (G.filter (fun e => e.1 = v ∨ e.2 = v)).sum y ≤ w v)
    (B : Finset α) (hB : Cover G B) (hBw : B.sum w ≤ G.sum y)
    (e0 : α × α) (he0 : e0 ∈ G) (h1 : e0.1 ∈ B) (h2 : e0.2 ∈ B) (hne : e0.1 ≠ e0.2) :
    y e0 = 0 := by
  have key : G.sum y + y e0 ≤ B.sum w := by
    calc G.sum y + y e0 = ∑ e ∈ G, (y e + if e = e0 then y e0 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' G e0, if_pos he0]
      _ ≤ ∑ e ∈ G, ∑ v ∈ B, (if e.1 = v ∨ e.2 = v then y e else 0) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        by_cases hee : e = e0
        · subst hee
          rw [if_pos rfl]
          have hsub : ({e.1, e.2} : Finset α) ⊆ B := by
            intro v hv
            rcases Finset.mem_insert.1 hv with h | h
            · exact h ▸ h1
            · exact (Finset.mem_singleton.1 h) ▸ h2
          calc y e + y e = ∑ v ∈ ({e.1, e.2} : Finset α),
                (if e.1 = v ∨ e.2 = v then y e else 0) := by
                rw [Finset.sum_pair hne]; simp
            _ ≤ _ := Finset.sum_le_sum_of_subset hsub
        · rw [if_neg hee, add_zero]
          rcases hB e he with h | h
          · calc y e = (if e.1 = e.1 ∨ e.2 = e.1 then y e else 0) := by simp
              _ ≤ _ := Finset.single_le_sum
                (f := fun v => if e.1 = v ∨ e.2 = v then y e else 0) (fun _ _ => Nat.zero_le _) h
          · calc y e = (if e.1 = e.2 ∨ e.2 = e.2 then y e else 0) := by simp
              _ ≤ _ := Finset.single_le_sum
                (f := fun v => if e.1 = v ∨ e.2 = v then y e else 0) (fun _ _ => Nat.zero_le _) h
      _ = ∑ v ∈ B, ∑ e ∈ G, (if e.1 = v ∨ e.2 = v then y e else 0) := Finset.sum_comm
      _ = ∑ v ∈ B, (G.filter (fun e => e.1 = v ∨ e.2 = v)).sum y := by
          simp only [Finset.sum_filter]
      _ ≤ B.sum w := Finset.sum_le_sum (fun v _ => hy v)
  omega

section Birkhoff
variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] in
theorem union_sup_mem {ι : Type*} [DecidableEq ι] {L : Finset (Finset β)}
    (hU : ∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L) {B : Finset β} (hB : B ∈ L) (s : Finset ι)
    (f : ι → Finset β) (hf : ∀ i ∈ s, f i ∈ L) : B ∪ s.sup f ∈ L := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    have h1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 := hU _ (hf a (Finset.mem_insert_self a s)) _ h1
    have : f a ⊔ s.sup f = f a ∪ s.sup f := rfl
    rw [this, Finset.union_left_comm]; exact h2

theorem inter_inf_mem {ι : Type*} [DecidableEq ι] {L : Finset (Finset β)}
    (hI : ∀ X ∈ L, ∀ Y ∈ L, X ∩ Y ∈ L) {T : Finset β} (hT : T ∈ L) (s : Finset ι)
    (f : ι → Finset β) (hf : ∀ i ∈ s, f i ∈ L) : T ∩ s.inf f ∈ L := by
  induction s using Finset.induction_on with
  | empty => simpa using hT
  | insert a s ha ih =>
    rw [Finset.inf_insert]
    have h1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 := hI _ (hf a (Finset.mem_insert_self a s)) _ h1
    have : f a ⊓ s.inf f = f a ∩ s.inf f := rfl
    rw [this, Finset.inter_left_comm]; exact h2

theorem ring_of_sets_repr {L : Finset (Finset β)}
    (hU : ∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L) (hI : ∀ X ∈ L, ∀ Y ∈ L, X ∩ Y ∈ L)
    (hne : L.Nonempty) (X : Finset β)
    (h1 : ∀ a ∈ X, ∃ Y ∈ L, a ∈ Y)
    (h2 : ∀ b, b ∉ X → ∃ Y ∈ L, b ∉ Y)
    (h3 : ∀ a ∈ X, ∀ b, b ∉ X → ∃ Y ∈ L, a ∈ Y ∧ b ∉ Y) : X ∈ L := by
  obtain ⟨Y0, hY0⟩ := hne
  have hT : Y0 ∪ L.sup id ∈ L := union_sup_mem hU hY0 L id (fun i hi => hi)
  have hBt : Y0 ∩ L.inf id ∈ L := inter_inf_mem hI hY0 L id (fun i hi => hi)
  have hM : ∀ a ∈ X, (Y0 ∪ L.sup id) ∩ (L.filter (fun Y => a ∈ Y)).inf id ∈ L :=
    fun a _ => inter_inf_mem hI hT _ id (fun Y hY => (Finset.mem_filter.1 hY).1)
  have hX := union_sup_mem hU hBt X
    (fun a => (Y0 ∪ L.sup id) ∩ (L.filter (fun Y => a ∈ Y)).inf id) hM
  convert hX using 1
  ext v
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sup, Finset.mem_inf, id,
    Finset.mem_filter]
  constructor
  · intro hv
    right
    refine ⟨v, hv, ?_, fun Y hY => hY.2⟩
    obtain ⟨Y, hY, hvY⟩ := h1 v hv
    exact Or.inr ⟨Y, hY, hvY⟩
  · rintro (⟨-, h⟩ | ⟨a, ha, -, h⟩)
    · by_contra hv
      obtain ⟨Y, hY, hvY⟩ := h2 v hv
      exact hvY (h Y hY)
    · by_contra hv
      obtain ⟨Y, hY, haY, hvY⟩ := h3 a ha v hv
      exact hvY (h Y ⟨hY, haY⟩)

omit [Fintype β] in
theorem symmDiff_tmeet (P X Y : Finset β) :
    symmDiff (tmeet P X Y) P = symmDiff X P ∩ symmDiff Y P := by
  ext v; simp only [Finset.mem_symmDiff, mem_tmeet, Finset.mem_inter]; tauto

omit [Fintype β] in
theorem symmDiff_tjoin (P X Y : Finset β) :
    symmDiff (tjoin P X Y) P = symmDiff X P ∪ symmDiff Y P := by
  ext v; simp only [Finset.mem_symmDiff, mem_tjoin, Finset.mem_union]; tauto

theorem twisted_repr {F : Finset (Finset β)} {P : Finset β}
    (hc : ∀ X ∈ F, ∀ Y ∈ F, tmeet P X Y ∈ F ∧ tjoin P X Y ∈ F) (hne : F.Nonempty)
    (X : Finset β)
    (h1 : ∀ a ∈ symmDiff X P, ∃ Y ∈ F, a ∈ symmDiff Y P)
    (h2 : ∀ b, b ∉ symmDiff X P → ∃ Y ∈ F, b ∉ symmDiff Y P)
    (h3 : ∀ a ∈ symmDiff X P, ∀ b, b ∉ symmDiff X P →
      ∃ Y ∈ F, a ∈ symmDiff Y P ∧ b ∉ symmDiff Y P) : X ∈ F := by
  have key := ring_of_sets_repr (L := F.image (fun Z => symmDiff Z P)) ?_ ?_ (hne.image _)
    (symmDiff X P) ?_ ?_ ?_
  · obtain ⟨Z, hZ, h⟩ := Finset.mem_image.1 key
    have hZX : Z = X := symmDiff_left_injective P h
    subst hZX; exact hZ
  · intro A hA B hB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hB
    exact Finset.mem_image.2 ⟨tjoin P A' B', (hc _ hA' _ hB').2, symmDiff_tjoin P A' B'⟩
  · intro A hA B hB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hB
    exact Finset.mem_image.2 ⟨tmeet P A' B', (hc _ hA' _ hB').1, symmDiff_tmeet P A' B'⟩
  · intro a ha
    obtain ⟨Y, hY, h⟩ := h1 a ha
    exact ⟨_, Finset.mem_image_of_mem _ hY, h⟩
  · intro b hb
    obtain ⟨Y, hY, h⟩ := h2 b hb
    exact ⟨_, Finset.mem_image_of_mem _ hY, h⟩
  · intro a ha b hb
    obtain ⟨Y, hY, h⟩ := h3 a ha b hb
    exact ⟨_, Finset.mem_image_of_mem _ hY, h⟩

end Birkhoff

theorem exists_code {N d : Nat} (D : Finset (Fin N)) (hD : D.card ≤ d) :
    ∃ c : Finset (Fin N) → Finset (Fin d), ∀ T U, T ⊆ D → U ⊆ D → c T = c U → T = U := by
  classical
  have hcard : Fintype.card {T // T ∈ D.powerset} ≤ Fintype.card (Finset (Fin d)) := by
    rw [Fintype.card_coe, Finset.card_powerset, Fintype.card_finset, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) hD
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun T => if h : T ∈ D.powerset then g ⟨T, h⟩ else ∅, fun T U hT hU h => ?_⟩
  have hT' := Finset.mem_powerset.2 hT
  have hU' := Finset.mem_powerset.2 hU
  simp only [hT', hU', dite_true] at h
  exact congrArg Subtype.val (g.injective h)

theorem host_imp_split : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let opt := fun {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (C : Finset (Fin N)) =>
  cover G C ∧ ∀ B, cover G B → C.sum w ≤ B.sum w
let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
let view := fun {k N : Nat} (p : Fin k → Fin N) (C : Finset (Fin N)) =>
  Finset.univ.filter (fun i => p i ∈ C)
let meet := fun {k : Nat} (P X Y : Finset (Fin k)) => ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)
let join := fun {k : Nat} (P X Y : Finset (Fin k)) => ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)
∀ (k d : Nat) (R : Finset (Finset (Fin k))) (unique : Bool), R.Nonempty →
let split := ∃ (P : Finset (Fin k)) (F : Finset (Fin d) → Finset (Finset (Fin k))),
  (∀ X, X ∈ R ↔ ∃ Z, X ∈ F Z) ∧
  (∀ Z, ∀ X ∈ F Z, ∀ Y ∈ F Z, meet P X Y ∈ F Z ∧ join P X Y ∈ F Z) ∧
  (unique=true → ∀ Z T, Z ≠ T → Disjoint (F Z) (F T))
let host := fun (bound : Bool) => ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
  (p : Fin k → Fin N) (D S I O : Finset (Fin N)),
  let sel := fun C => opt G w C ∧ I ⊆ C ∧ Disjoint O C
  (∀ e ∈ G, e.1<e.2) ∧
  D.card ≤ d ∧ bip G D S ∧
  (∀ X, X ∈ R ↔ ∃ C, sel C ∧ view p C=X) ∧
  (unique=true → ∀ B C, sel B → sel C → view p B=view p C → B=C) ∧
  (bound=true → I=∅ ∧ O=∅ ∧ Function.Injective p ∧ (∀ v, 0<w v) ∧
    N ≤ 5*d+2*k+2+(3*(k+1)^2+1)*2^d)
(host false → split)) := by
  classical
  intro cover opt bip view meet join k d R unique hR split host h
  obtain ⟨N, G, w, p, D, S, I, O, hlt, hDc, hbip, hRv, huniq, -⟩ := h
  obtain ⟨c, hc⟩ := exists_code D hDc
  have hcI : ∀ B C : Finset (Fin N), c (B ∩ D) = c (C ∩ D) → B ∩ D = C ∩ D :=
    fun B C => hc _ _ Finset.inter_subset_right Finset.inter_subset_right
  refine ⟨view p S, fun Z => Finset.univ.filter (fun X => ∃ C, (opt G w C ∧ I ⊆ C ∧ Disjoint O C)
    ∧ view p C = X ∧ c (C ∩ D) = Z), ?_, ?_, ?_⟩
  · intro X
    refine (hRv X).trans ⟨?_, ?_⟩
    · rintro ⟨C, hC, hX⟩
      exact ⟨c (C ∩ D), Finset.mem_filter.2 ⟨Finset.mem_univ _, C, hC, hX, rfl⟩⟩
    · rintro ⟨Z, hZ⟩
      obtain ⟨C, hC, hX, -⟩ := (Finset.mem_filter.1 hZ).2
      exact ⟨C, hC, hX⟩
  · intro Z X hX Y hY
    obtain ⟨B, hB, hXB, hgB⟩ := (Finset.mem_filter.1 hX).2
    obtain ⟨C, hC, hYC, hgC⟩ := (Finset.mem_filter.1 hY).2
    have hBD : B ∩ D = C ∩ D := hcI B C (hgB.trans hgC.symm)
    have ho := opt_tmeet_tjoin (S := S) hbip hB.1 hC.1 hBD
    have hio := subset_disjoint_tmeet_tjoin (S := S) hB.2.1 hC.2.1 hB.2.2 hC.2.2
    have hd := tmeet_inter_D (S := S) hBD
    subst hXB hYC
    constructor
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, tmeet S B C, ⟨ho.1, hio.1.1, hio.1.2⟩, ?_, ?_⟩
      · ext i
        simp only [view, meet, mem_tmeet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      · rw [hd.1]; exact hgB
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, tjoin S B C, ⟨ho.2, hio.2.1, hio.2.2⟩, ?_, ?_⟩
      · ext i
        simp only [view, join, mem_tjoin, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      · rw [hd.2]; exact hgB
  · intro hu Z T hZT
    refine Finset.disjoint_left.2 fun X hX hX' => ?_
    obtain ⟨B, hB, hXB, hgB⟩ := (Finset.mem_filter.1 hX).2
    obtain ⟨C, hC, hXC, hgC⟩ := (Finset.mem_filter.1 hX').2
    have hBC : B = C := huniq hu B C hB hC (hXB.trans hXC.symm)
    subst hBC
    exact hZT (hgB.symm.trans hgC)

theorem host_of_type : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let opt := fun {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (C : Finset (Fin N)) =>
  cover G C ∧ ∀ B, cover G B → C.sum w ≤ B.sum w
let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
let view := fun {k N : Nat} (p : Fin k → Fin N) (C : Finset (Fin N)) =>
  Finset.univ.filter (fun i => p i ∈ C)
∀ (k d : Nat) (R : Finset (Finset (Fin k))) (unique : Bool),
let host := fun (bound : Bool) => ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
  (p : Fin k → Fin N) (D S I O : Finset (Fin N)),
  let sel := fun C => opt G w C ∧ I ⊆ C ∧ Disjoint O C
  (∀ e ∈ G, e.1<e.2) ∧
  D.card ≤ d ∧ bip G D S ∧
  (∀ X, X ∈ R ↔ ∃ C, sel C ∧ view p C=X) ∧
  (unique=true → ∀ B C, sel B → sel C → view p B=view p C → B=C) ∧
  (bound=true → I=∅ ∧ O=∅ ∧ Function.Injective p ∧ (∀ v, 0<w v) ∧
    N ≤ 5*d+2*k+2+(3*(k+1)^2+1)*2^d)
∀ (V : Type) (_ : Fintype V) (adj : V → V → Prop) (w : V → Nat) (p : Fin k → V)
  (Dv Sv : Finset V),
  let covV := fun (A : Finset V) => ∀ a b, adj a b → a ∈ A ∨ b ∈ A
  let optV := fun (A : Finset V) => covV A ∧ ∀ B, covV B → A.sum w ≤ B.sum w
  (∀ a, ¬ adj a a) → Dv.card ≤ d →
  (∀ a b, adj a b → a ∉ Dv → b ∉ Dv → (a ∈ Sv ↔ b ∉ Sv)) →
  (∀ X, X ∈ R ↔ ∃ A, optV A ∧ Finset.univ.filter (fun i => p i ∈ A) = X) →
  (unique = true → ∀ A B, optV A → optV B →
    Finset.univ.filter (fun i => p i ∈ A) = Finset.univ.filter (fun i => p i ∈ B) → A = B) →
  Function.Injective p → (∀ v, 0 < w v) →
  Fintype.card V ≤ 5*d+2*k+2+(3*(k+1)^2+1)*2^d →
  host true) := by
  classical
  intro cover opt bip view k d R unique host V _ adj w p Dv Sv covV optV hirr hD hbip hRv huniq
    hinj hpos hcard
  let ε := Fintype.equivFin V
  let G : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) := Finset.univ.filter
    (fun e => e.1 < e.2 ∧ (adj (ε.symm e.1) (ε.symm e.2) ∨ adj (ε.symm e.2) (ε.symm e.1)))
  have hcov : ∀ C : Finset (Fin (Fintype.card V)),
      cover G C ↔ covV (C.map ε.symm.toEmbedding) := by
    intro C
    constructor
    · intro h a b hab
      have hne : ε a ≠ ε b := fun h' => hirr a (by
        have := ε.injective h'; subst this; exact hab)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := h (ε a, ε b) (by simp [G, hlt, hab])
        simpa [Finset.mem_map_equiv] using this
      · have := h (ε b, ε a) (by simp [G, hlt, hab])
        simpa [Finset.mem_map_equiv, or_comm] using this
    · intro h e he
      have he2 := (Finset.mem_filter.1 he).2.2
      rcases he2 with h' | h'
      · have := h _ _ h'; simpa [Finset.mem_map_equiv] using this
      · have := h _ _ h'; simpa [Finset.mem_map_equiv, or_comm] using this
  have hsum : ∀ C : Finset (Fin (Fintype.card V)),
      (C.map ε.symm.toEmbedding).sum w = C.sum (fun v => w (ε.symm v)) :=
    fun C => Finset.sum_map _ _ _
  have hback : ∀ B : Finset V, (B.map ε.toEmbedding).map ε.symm.toEmbedding = B := by
    intro B; ext v; simp [Finset.mem_map_equiv]
  have hopt : ∀ C : Finset (Fin (Fintype.card V)),
      opt G (fun v => w (ε.symm v)) C ↔ optV (C.map ε.symm.toEmbedding) := by
    intro C
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(hcov C).1 h1, fun B hB => ?_⟩
      have := h2 (B.map ε.toEmbedding) ((hcov _).2 (by rw [hback]; exact hB))
      rw [hsum, ← hback B, hsum]; exact this
    · rintro ⟨h1, h2⟩
      refine ⟨(hcov C).2 h1, fun B hB => ?_⟩
      have := h2 _ ((hcov B).1 hB)
      rw [hsum, hsum] at this; exact this
  have hmapinj : ∀ B C : Finset (Fin (Fintype.card V)),
      B.map ε.symm.toEmbedding = C.map ε.symm.toEmbedding → B = C :=
    fun B C h => Finset.map_injective _ h
  refine ⟨Fintype.card V, G, fun v => w (ε.symm v), fun i => ε (p i), Dv.map ε.toEmbedding,
    Sv.map ε.toEmbedding, ∅, ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; exact (Finset.mem_filter.1 he).2.1
  · rw [Finset.card_map]; exact hD
  · intro e he h1 h2
    have he2 := (Finset.mem_filter.1 he).2.2
    simp only [Finset.mem_map_equiv] at h1 h2 ⊢
    rcases he2 with h' | h'
    · exact hbip _ _ h' h1 h2
    · have := hbip _ _ h' h2 h1; tauto
  · intro X
    rw [hRv X]
    constructor
    · rintro ⟨A, hA, hX⟩
      refine ⟨A.map ε.toEmbedding, ⟨(hopt _).2 (by rw [hback]; exact hA),
        Finset.empty_subset _, Finset.disjoint_empty_left _⟩, ?_⟩
      rw [← hX]; ext i; simp [view, Finset.mem_map_equiv]
    · rintro ⟨C, ⟨hC, -, -⟩, hX⟩
      exact ⟨_, (hopt C).1 hC, by rw [← hX]; ext i; simp [view, Finset.mem_map_equiv]⟩
  · intro hu B C hB hC hv
    apply hmapinj
    refine huniq hu _ _ ((hopt B).1 hB.1) ((hopt C).1 hC.1) ?_
    ext i
    have := congrArg (fun T => i ∈ T) hv
    simpa [view, Finset.mem_map_equiv] using this
  · intro _
    exact ⟨rfl, rfl, fun a b h => hinj (ε.injective h), fun v => hpos _, hcard⟩

abbrev GV (k d : Nat) :=
  (Fin d ⊕ Fin d ⊕ Fin d) ⊕ (Fin k ⊕ Fin k) ⊕ (Finset (Fin d) × (Unit ⊕ Fin k ⊕ Fin k))

def gadj0 {k d : Nat} (imp : Finset (Fin d) → Fin k → Fin k → Prop) : GV k d → GV k d → Prop
  | .inl (.inl j), .inl (.inr (.inl j')) => j = j'
  | .inl (.inl j), .inl (.inr (.inr j')) => j = j'
  | .inr (.inl (.inl a)), .inr (.inl (.inr a')) => a = a'
  | .inr (.inr (Z, _)), .inl (.inl j) => j ∈ Z
  | .inr (.inr (Z, .inl _)), .inl (.inr (.inl j)) => j ∉ Z
  | .inr (.inr (Z, .inr (.inl _))), .inl (.inr (.inl j)) => j ∉ Z
  | .inr (.inr (Z, .inr (.inr _))), .inl (.inr (.inr j)) => j ∉ Z
  | .inr (.inr (_, .inr (.inl a))), .inr (.inl (.inr a')) => a = a'
  | .inr (.inr (Z, .inr (.inr a))), .inr (.inl (.inl b)) => imp Z a b
  | _, _ => False

def gsideA {k d : Nat} : GV k d → Prop
  | .inl (.inr (.inr _)) => True
  | .inr (.inl (.inl _)) => True
  | .inr (.inr (_, .inl _)) => True
  | .inr (.inr (_, .inr (.inl _))) => True
  | _ => False

def gisD {k d : Nat} : GV k d → Prop
  | .inl (.inl _) => True
  | _ => False

theorem gadj0_irrefl {k d : Nat} (imp : Finset (Fin d) → Fin k → Fin k → Prop) (a : GV k d) :
    ¬ gadj0 imp a a := by
  rcases a with ((j|j|j)|(a|a)|⟨Z,(u|a|a)⟩) <;> simp [gadj0]

theorem gadj0_bip {k d : Nat} (imp : Finset (Fin d) → Fin k → Fin k → Prop) (a b : GV k d)
    (h : gadj0 imp a b) (ha : ¬ gisD a) (hb : ¬ gisD b) : (gsideA a ↔ ¬ gsideA b) := by
  rcases a with ((j|j|j)|(a|a)|⟨Z,(u|a|a)⟩) <;> rcases b with ((j'|j'|j')|(b|b)|⟨T,(u'|b|b)⟩) <;>
    simp_all [gadj0, gisD, gsideA]

theorem card_GV_le (k d : Nat) :
    Fintype.card (GV k d) ≤ 5*d+2*k+2+(3*(k+1)^2+1)*2^d := by
  have h1 : Fintype.card (GV k d) = (d + (d + d)) + ((k + k) + 2 ^ d * (1 + (k + k))) := by
    simp [GV, Fintype.card_sum, Fintype.card_prod, Fintype.card_finset]
  have h2 : 2 ^ d * (1 + (k + k)) ≤ (3*(k+1)^2+1) * 2 ^ d := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by nlinarith)
  omega

theorem gisD_iff {k d : Nat} (a : GV k d) : gisD a ↔ ∃ j, a = .inl (.inl j) := by
  rcases a with ((j|j|j)|(a|a)|⟨Z,(u|a|a)⟩) <;> simp [gisD]

def gw {k d : Nat} (wx wy : Finset (Fin d) → Fin k → Nat) (ν : Nat) : GV k d → Nat
  | .inl (.inl _) => 2 * ν
  | .inl (.inr _) => ν
  | .inr (.inl _) => 2
  | .inr (.inr (Z, .inl _)) => 2 + ∑ a, (3 - (wx Z a + wy Z a))
  | .inr (.inr (Z, .inr (.inl a))) => wx Z a
  | .inr (.inr (Z, .inr (.inr a))) => wy Z a

theorem gw_pos {k d : Nat} (wx wy : Finset (Fin d) → Fin k → Nat) (ν : Nat) (hν : 0 < ν)
    (hx : ∀ Z a, 0 < wx Z a) (hy : ∀ Z a, 0 < wy Z a) (v : GV k d) : 0 < gw wx wy ν v := by
  rcases v with ((j|j|j)|(a|a)|⟨Z,(u|a|a)⟩) <;> simp [gw, hν, hx, hy]

def gport {k d : Nat} (P : Finset (Fin k)) (a : Fin k) : GV k d :=
  if a ∈ P then .inr (.inl (.inr a)) else .inr (.inl (.inl a))

theorem gport_injective {k d : Nat} (P : Finset (Fin k)) :
    Function.Injective (gport (d := d) P) := by
  intro a b h
  unfold gport at h
  split_ifs at h <;> simp at h <;> exact h

def gcanon {k d : Nat} (T : Finset (Fin d)) (Y : Finset (Fin k)) : GV k d → Prop
  | .inl (.inl j) => j ∈ T
  | .inl (.inr (.inl j)) => j ∉ T
  | .inl (.inr (.inr j)) => j ∉ T
  | .inr (.inl (.inl a)) => a ∈ Y
  | .inr (.inl (.inr a)) => a ∉ Y
  | .inr (.inr (Z, .inl _)) => Z ≠ T
  | .inr (.inr (Z, .inr (.inl a))) => Z ≠ T ∨ a ∈ Y
  | .inr (.inr (Z, .inr (.inr a))) => Z ≠ T ∨ a ∉ Y

theorem gcanon_cover {k d : Nat} (imp : Finset (Fin d) → Fin k → Fin k → Prop)
    (T : Finset (Fin d)) (Y : Finset (Fin k)) (h : ∀ a b, imp T a b → a ∈ Y → b ∈ Y)
    (a b : GV k d) (hab : gadj0 imp a b) : gcanon T Y a ∨ gcanon T Y b := by
  rcases a with ((j|j|j)|(a|a)|⟨Z,(u|a|a)⟩) <;> rcases b with ((j'|j'|j')|(b|b)|⟨T',(u'|b|b)⟩) <;>
    simp only [gadj0] at hab <;> simp only [gcanon] <;>
    first
    | (subst hab; tauto)
    | (by_cases hZ : Z = T
       · subst hZ
         first | tauto | (have := h _ _ hab; tauto)
       · tauto)

abbrev vdl (k : Nat) {d : Nat} (j : Fin d) : GV k d := .inl (.inl j)
abbrev vnB (k : Nat) {d : Nat} (j : Fin d) : GV k d := .inl (.inr (.inl j))
abbrev vnA (k : Nat) {d : Nat} (j : Fin d) : GV k d := .inl (.inr (.inr j))
abbrev vu {k : Nat} (d : Nat) (a : Fin k) : GV k d := .inr (.inl (.inl a))
abbrev vub {k : Nat} (d : Nat) (a : Fin k) : GV k d := .inr (.inl (.inr a))
abbrev vm (k : Nat) {d : Nat} (Z : Finset (Fin d)) : GV k d := .inr (.inr (Z, .inl ()))
abbrev vx {k d : Nat} (Z : Finset (Fin d)) (a : Fin k) : GV k d := .inr (.inr (Z, .inr (.inl a)))
abbrev vy {k d : Nat} (Z : Finset (Fin d)) (a : Fin k) : GV k d := .inr (.inr (Z, .inr (.inr a)))

def gwt {k d : Nat} (wx wy : Finset (Fin d) → Fin k → Nat) (sel : Finset (Fin d) → Nat)
    (ν : Nat) : GV k d → Nat
  | .inl (.inl _) => 2 * ν
  | .inl (.inr _) => ν
  | .inr (.inl _) => 2
  | .inr (.inr (Z, .inl _)) => sel Z
  | .inr (.inr (Z, .inr (.inl a))) => wx Z a
  | .inr (.inr (Z, .inr (.inr a))) => wy Z a

theorem gwt_pos {k d : Nat} (wx wy : Finset (Fin d) → Fin k → Nat) (sel : Finset (Fin d) → Nat)
    (ν : Nat) (hν : 0 < ν) (hx : ∀ Z a, 0 < wx Z a) (hy : ∀ Z a, 0 < wy Z a)
    (hs : ∀ Z, 0 < sel Z) (v : GV k d) : 0 < gwt wx wy sel ν v := by
  rcases v with ((j|j|j)|(a|a)|⟨Z,(u|a|a)⟩) <;> simp [gwt, hν, hx, hy, hs]

theorem sum_GV {k d : Nat} (f : GV k d → Nat) :
    ∑ v, f v = ∑ j, (f (vdl k j) + f (vnB k j) + f (vnA k j)) + ∑ a, (f (vu d a) + f (vub d a))
      + ∑ Z : Finset (Fin d), (f (vm k Z) + ∑ a, (f (vx Z a) + f (vy Z a))) := by
  simp only [GV, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib,
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

theorem gated_forced {k d : Nat} (imp : Finset (Fin d) → Fin k → Fin k → Prop)
    (A : Finset (GV k d)) (hA : ∀ a b, gadj0 imp a b → a ∈ A ∨ b ∈ A)
    (hclean : ∀ j, vdl k j ∈ A → vnB k j ∉ A ∧ vnA k j ∉ A) (Z : Finset (Fin d))
    (T : Finset (Fin d)) (hT : ∀ j, j ∈ T ↔ vdl k j ∈ A) (hZ : Z ≠ T)
    (g : Unit ⊕ Fin k ⊕ Fin k) :
    (.inr (.inr (Z, g)) : GV k d) ∈ A := by
  have : ∃ j, (j ∈ Z ∧ vdl k j ∉ A) ∨ (j ∉ Z ∧ vdl k j ∈ A) := by
    by_contra hcon
    push_neg at hcon
    apply hZ
    ext j
    rw [hT j]
    have := hcon j
    tauto
  obtain ⟨j, hj | hj⟩ := this
  · rcases g with (u|a|a)
    · have e := hA (vm k Z) (vdl k j) (show j ∈ Z from hj.1); tauto
    · have e := hA (vx Z a) (vdl k j) (show j ∈ Z from hj.1); tauto
    · have e := hA (vy Z a) (vdl k j) (show j ∈ Z from hj.1); tauto
  · obtain ⟨n1, n2⟩ := hclean j hj.2
    rcases g with (u|a|a)
    · have e := hA (vm k Z) (vnB k j) (show j ∉ Z from hj.1); tauto
    · have e := hA (vx Z a) (vnB k j) (show j ∉ Z from hj.1); tauto
    · have e := hA (vy Z a) (vnA k j) (show j ∉ Z from hj.1); tauto

theorem gadget_lb {k d : Nat} (imp : Finset (Fin d) → Fin k → Fin k → Prop)
    (wx wy : Finset (Fin d) → Fin k → Nat) (sel : Finset (Fin d) → Nat) (ν : Nat)
    (A : Finset (GV k d)) (hA : ∀ a b, gadj0 imp a b → a ∈ A ∨ b ∈ A)
    (hrefl : ∀ Z a, imp Z a a) (hx : ∀ Z a, 1 ≤ wx Z a) (hy : ∀ Z a, 1 ≤ wy Z a)
    (hsel : ∀ Z, sel Z + ∑ a, (wx Z a + wy Z a) ≤ 3 * k + 2)
    (hν : ν = ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a)) + 1) :
    d * (2 * ν) + ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a)) ≤ A.sum (gwt wx wy sel ν) + 2 := by
  classical
  let c : GV k d → Nat := fun v => if v ∈ A then gwt wx wy sel ν v else 0
  have hcost : A.sum (gwt wx wy sel ν) = ∑ v, c v := by
    simp [c, Finset.sum_ite_mem]
  rw [hcost, sum_GV c]
  have hD : ∀ j, 2 * ν ≤ c (vdl k j) + c (vnB k j) + c (vnA k j) := by
    intro j
    have e1 := hA (vdl k j) (vnB k j) (show j = j from rfl)
    have e2 := hA (vdl k j) (vnA k j) (show j = j from rfl)
    simp only [c]
    by_cases h0 : vdl k j ∈ A <;> by_cases h1 : vnB k j ∈ A <;> by_cases h2 : vnA k j ∈ A <;>
      simp [h0, h1, h2, gwt] at e1 e2 ⊢ <;> omega
  by_cases hclean : ∀ j, vdl k j ∈ A → vnB k j ∉ A ∧ vnA k j ∉ A
  · let T : Finset (Fin d) := Finset.univ.filter (fun j => vdl k j ∈ A)
    have hforced : ∀ Z, Z ≠ T → ∀ g, (.inr (.inr (Z, g)) : GV k d) ∈ A := fun Z hZ g =>
      gated_forced imp A hA hclean Z T (fun j => by simp [T]) hZ g
    have hB : ∀ Z, Z ≠ T → c (vm k Z) + ∑ a, (c (vx Z a) + c (vy Z a))
        = sel Z + ∑ a, (wx Z a + wy Z a) := by
      intro Z hZ
      simp [c, hforced Z hZ, gwt]
    have hT : ∀ a, 3 ≤ c (vu d a) + c (vub d a) + (c (vx T a) + c (vy T a)) := by
      intro a
      have e0 := hA (vu d a) (vub d a) (show a = a from rfl)
      have e1 := hA (vx T a) (vub d a) (show a = a from rfl)
      have e2 := hA (vy T a) (vu d a) (hrefl T a)
      have i1 := hx T a
      have i2 := hy T a
      simp only [c]
      by_cases h0 : vu d a ∈ A <;> by_cases h1 : vub d a ∈ A <;> by_cases h2 : vx T a ∈ A <;>
        by_cases h3 : vy T a ∈ A <;> simp [h0, h1, h2, h3, gwt] at e0 e1 e2 ⊢ <;> omega
    have s1 : d * (2 * ν) ≤ ∑ j, (c (vdl k j) + c (vnB k j) + c (vnA k j)) := by
      calc d * (2 * ν) = ∑ _j : Fin d, 2 * ν := by simp
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hD j)
    have s2 : 3 * k ≤ ∑ a, (c (vu d a) + c (vub d a)) + ∑ a, (c (vx T a) + c (vy T a)) := by
      rw [← Finset.sum_add_distrib]
      calc 3 * k = ∑ _a : Fin k, 3 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun a _ => hT a)
    have s3 : ∑ Z, (c (vm k Z) + ∑ a, (c (vx Z a) + c (vy Z a)))
        = (c (vm k T) + ∑ a, (c (vx T a) + c (vy T a)))
          + ∑ Z ∈ Finset.univ.erase T, (sel Z + ∑ a, (wx Z a + wy Z a)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T)]
      congr 1
      exact Finset.sum_congr rfl (fun Z hZ => hB Z (Finset.ne_of_mem_erase hZ))
    have s4 : ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a))
        = (sel T + ∑ a, (wx T a + wy T a))
          + ∑ Z ∈ Finset.univ.erase T, (sel Z + ∑ a, (wx Z a + wy Z a)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ T)).symm
    have s5 := hsel T
    omega
  · push_neg at hclean
    obtain ⟨j0, h0, h1⟩ := hclean
    have hD' : 3 * ν ≤ c (vdl k j0) + c (vnB k j0) + c (vnA k j0) := by
      simp only [c]
      by_cases h1' : vnB k j0 ∈ A <;> by_cases h2 : vnA k j0 ∈ A <;>
        simp [h0, h1', h2, gwt] at h1 ⊢ <;> omega
    have s1 : d * (2 * ν) + ν ≤ ∑ j, (c (vdl k j) + c (vnB k j) + c (vnA k j)) := by
      calc d * (2 * ν) + ν = ∑ j : Fin d, (2 * ν + if j = j0 then ν else 0) := by
            simp [Finset.sum_add_distrib]
        _ ≤ _ := Finset.sum_le_sum (fun j _ => by
            by_cases h : j = j0
            · subst h; simp only [if_true]; omega
            · simp only [h, if_false, add_zero]; exact hD j)
    omega

theorem gcanon_cost {k d : Nat}
    (wx wy : Finset (Fin d) → Fin k → Nat) (sel : Finset (Fin d) → Nat) (ν : Nat)
    (T : Finset (Fin d)) (Y : Finset (Fin k)) (C : Finset (GV k d))
    (hC : ∀ v, v ∈ C ↔ gcanon T Y v)
    (hT : sel T + ∑ a, (wx T a + wy T a) = 3 * k + 2)
    (hY1 : ∀ a, a ∈ Y → wx T a = 1) (hY0 : ∀ a, a ∉ Y → wy T a = 1) :
    C.sum (gwt wx wy sel ν) + 2 = d * (2 * ν) + ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a)) := by
  classical
  let c : GV k d → Nat := fun v => if v ∈ C then gwt wx wy sel ν v else 0
  have hcost : C.sum (gwt wx wy sel ν) = ∑ v, c v := by
    simp [c, Finset.sum_ite_mem]
  rw [hcost, sum_GV c]
  have hD : ∀ j, c (vdl k j) + c (vnB k j) + c (vnA k j) = 2 * ν := by
    intro j
    by_cases h : j ∈ T <;> simp [c, hC, gcanon, gwt, h] <;> omega
  have hP : ∀ a, c (vu d a) + c (vub d a) = 2 := by
    intro a
    by_cases h : a ∈ Y <;> simp [c, hC, gcanon, gwt, h]
  have hB : ∀ Z, Z ≠ T → c (vm k Z) + ∑ a, (c (vx Z a) + c (vy Z a))
      = sel Z + ∑ a, (wx Z a + wy Z a) := by
    intro Z hZ
    simp [c, hC, gcanon, gwt, hZ]
  have hxy : ∀ a, c (vx T a) + c (vy T a) = 1 := by
    intro a
    by_cases h : a ∈ Y
    · simp [c, hC, gcanon, gwt, h, hY1 a h]
    · simp [c, hC, gcanon, gwt, h, hY0 a h]
  have hm : c (vm k T) = 0 := by simp [c, hC, gcanon]
  have s1 : ∑ j, (c (vdl k j) + c (vnB k j) + c (vnA k j)) = d * (2 * ν) := by
    simp [hD]
  have s2 : ∑ a, (c (vu d a) + c (vub d a)) = k * 2 := by simp [hP]
  have s2' : ∑ a, (c (vx T a) + c (vy T a)) = k := by simp [hxy]
  have s3 : ∑ Z, (c (vm k Z) + ∑ a, (c (vx Z a) + c (vy Z a)))
      = (c (vm k T) + ∑ a, (c (vx T a) + c (vy T a)))
        + ∑ Z ∈ Finset.univ.erase T, (sel Z + ∑ a, (wx Z a + wy Z a)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T)]
    congr 1
    exact Finset.sum_congr rfl (fun Z hZ => hB Z (Finset.ne_of_mem_erase hZ))
  have s4 : ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a))
      = (sel T + ∑ a, (wx T a + wy T a))
        + ∑ Z ∈ Finset.univ.erase T, (sel Z + ∑ a, (wx Z a + wy Z a)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ T)).symm
  omega

theorem gadget_tight {k d : Nat} (imp : Finset (Fin d) → Fin k → Fin k → Prop)
    (wx wy : Finset (Fin d) → Fin k → Nat) (sel : Finset (Fin d) → Nat) (ν : Nat)
    (A : Finset (GV k d)) (hA : ∀ a b, gadj0 imp a b → a ∈ A ∨ b ∈ A)
    (hrefl : ∀ Z a, imp Z a a) (hx : ∀ Z a, 1 ≤ wx Z a) (hy : ∀ Z a, 1 ≤ wy Z a)
    (hs : ∀ Z, 1 ≤ sel Z)
    (hsel : ∀ Z, sel Z + ∑ a, (wx Z a + wy Z a) ≤ 3 * k + 2)
    (hν : ν = ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a)) + 1)
    (heq : A.sum (gwt wx wy sel ν) + 2 = d * (2 * ν) + ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a))) :
    ∃ (T : Finset (Fin d)) (Y : Finset (Fin k)),
      sel T + ∑ a, (wx T a + wy T a) = 3 * k + 2 ∧
      (∀ v, v ∈ A ↔ gcanon T Y v) ∧
      (∀ a, a ∈ Y → wx T a = 1 ∧ ∀ b, imp T a b → b ∈ Y) ∧
      (∀ a, a ∉ Y → wy T a = 1) := by
  classical
  let c : GV k d → Nat := fun v => if v ∈ A then gwt wx wy sel ν v else 0
  have hcost : A.sum (gwt wx wy sel ν) = ∑ v, c v := by
    simp [c, Finset.sum_ite_mem]
  rw [hcost, sum_GV c] at heq
  have hD : ∀ j, 2 * ν ≤ c (vdl k j) + c (vnB k j) + c (vnA k j) := by
    intro j
    have e1 := hA (vdl k j) (vnB k j) (show j = j from rfl)
    have e2 := hA (vdl k j) (vnA k j) (show j = j from rfl)
    simp only [c]
    by_cases h0 : vdl k j ∈ A <;> by_cases h1 : vnB k j ∈ A <;> by_cases h2 : vnA k j ∈ A <;>
      simp [h0, h1, h2, gwt] at e1 e2 ⊢ <;> omega
  by_cases hclean : ∀ j, vdl k j ∈ A → vnB k j ∉ A ∧ vnA k j ∉ A
  · let T : Finset (Fin d) := Finset.univ.filter (fun j => vdl k j ∈ A)
    let Y : Finset (Fin k) := Finset.univ.filter (fun a => vu d a ∈ A)
    have hTm : ∀ j, j ∈ T ↔ vdl k j ∈ A := fun j => by simp [T]
    have hYm : ∀ a, a ∈ Y ↔ vu d a ∈ A := fun a => by simp [Y]
    have hforced : ∀ Z, Z ≠ T → ∀ g, (.inr (.inr (Z, g)) : GV k d) ∈ A := fun Z hZ g =>
      gated_forced imp A hA hclean Z T hTm hZ g
    have hB : ∀ Z, Z ≠ T → c (vm k Z) + ∑ a, (c (vx Z a) + c (vy Z a))
        = sel Z + ∑ a, (wx Z a + wy Z a) := by
      intro Z hZ
      simp [c, hforced Z hZ, gwt]
    have hT : ∀ a, 3 ≤ c (vu d a) + c (vub d a) + (c (vx T a) + c (vy T a)) := by
      intro a
      have e0 := hA (vu d a) (vub d a) (show a = a from rfl)
      have e1 := hA (vx T a) (vub d a) (show a = a from rfl)
      have e2 := hA (vy T a) (vu d a) (hrefl T a)
      have i1 := hx T a
      have i2 := hy T a
      simp only [c]
      by_cases h0 : vu d a ∈ A <;> by_cases h1 : vub d a ∈ A <;> by_cases h2 : vx T a ∈ A <;>
        by_cases h3 : vy T a ∈ A <;> simp [h0, h1, h2, h3, gwt] at e0 e1 e2 ⊢ <;> omega
    have s1 : d * (2 * ν) ≤ ∑ j, (c (vdl k j) + c (vnB k j) + c (vnA k j)) := by
      calc d * (2 * ν) = ∑ _j : Fin d, 2 * ν := by simp
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hD j)
    have s2 : ∑ _a : Fin k, 3 ≤ ∑ a, (c (vu d a) + c (vub d a) + (c (vx T a) + c (vy T a))) :=
      Finset.sum_le_sum (fun a _ => hT a)
    have s2a : ∑ a, (c (vu d a) + c (vub d a) + (c (vx T a) + c (vy T a)))
        = ∑ a, (c (vu d a) + c (vub d a)) + ∑ a, (c (vx T a) + c (vy T a)) :=
      Finset.sum_add_distrib
    have s2b : ∑ _a : Fin k, 3 = 3 * k := by simp [mul_comm]
    have s3 : ∑ Z, (c (vm k Z) + ∑ a, (c (vx Z a) + c (vy Z a)))
        = (c (vm k T) + ∑ a, (c (vx T a) + c (vy T a)))
          + ∑ Z ∈ Finset.univ.erase T, (sel Z + ∑ a, (wx Z a + wy Z a)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T)]
      congr 1
      exact Finset.sum_congr rfl (fun Z hZ => hB Z (Finset.ne_of_mem_erase hZ))
    have s4 : ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a))
        = (sel T + ∑ a, (wx T a + wy T a))
          + ∑ Z ∈ Finset.univ.erase T, (sel Z + ∑ a, (wx Z a + wy Z a)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ T)).symm
    have s5 := hsel T
    have t1 : sel T + ∑ a, (wx T a + wy T a) = 3 * k + 2 := by omega
    have t2 : c (vm k T) = 0 := by omega
    have t3 : ∑ _a : Fin k, 3 = ∑ a, (c (vu d a) + c (vub d a) + (c (vx T a) + c (vy T a))) := by
      omega
    have t4 := (Finset.sum_eq_sum_iff_of_le (fun a _ => hT a)).1 t3
    have hmT : vm k T ∉ A := by
      intro hin
      have := hs T
      simp [c, hin, gwt] at t2
      omega
    have key : ∀ a, (vu d a ∈ A ∧ vub d a ∉ A ∧ vx T a ∈ A ∧ vy T a ∉ A ∧ wx T a = 1) ∨
        (vu d a ∉ A ∧ vub d a ∈ A ∧ vx T a ∉ A ∧ vy T a ∈ A ∧ wy T a = 1) := by
      intro a
      have e0 := hA (vu d a) (vub d a) (show a = a from rfl)
      have e1 := hA (vx T a) (vub d a) (show a = a from rfl)
      have e2 := hA (vy T a) (vu d a) (hrefl T a)
      have i1 := hx T a
      have i2 := hy T a
      have e3 := t4 a (Finset.mem_univ a)
      simp only [c] at e3
      by_cases h0 : vu d a ∈ A <;> by_cases h1 : vub d a ∈ A <;> by_cases h2 : vx T a ∈ A <;>
        by_cases h3 : vy T a ∈ A <;> simp [h0, h1, h2, h3, gwt] at e0 e1 e2 e3 ⊢ <;> omega
    refine ⟨T, Y, t1, ?_, ?_, ?_⟩
    · intro v
      rcases v with ((j|j|j)|(a|a)|⟨Z,(u|a|a)⟩)
      · exact (hTm j).symm
      · have e1 := hA (vdl k j) (vnB k j) (show j = j from rfl)
        have := hclean j
        have := hTm j
        show vnB k j ∈ A ↔ j ∉ T
        tauto
      · have e1 := hA (vdl k j) (vnA k j) (show j = j from rfl)
        have := hclean j
        have := hTm j
        show vnA k j ∈ A ↔ j ∉ T
        tauto
      · exact (hYm a).symm
      · have := key a
        have := hYm a
        show vub d a ∈ A ↔ a ∉ Y
        tauto
      · show vm k Z ∈ A ↔ Z ≠ T
        by_cases hZ : Z = T
        · subst hZ; tauto
        · have := hforced Z hZ (.inl ()); tauto
      · show vx Z a ∈ A ↔ (Z ≠ T ∨ a ∈ Y)
        by_cases hZ : Z = T
        · subst hZ
          have := key a
          have := hYm a
          tauto
        · have := hforced Z hZ (.inr (.inl a)); tauto
      · show vy Z a ∈ A ↔ (Z ≠ T ∨ a ∉ Y)
        by_cases hZ : Z = T
        · subst hZ
          have := key a
          have := hYm a
          tauto
        · have := hforced Z hZ (.inr (.inr a)); tauto
    · intro a ha
      have ka := key a
      have ya := hYm a
      refine ⟨by tauto, fun b hb => ?_⟩
      have e := hA (vy T a) (vu d b) hb
      have := hYm b
      tauto
    · intro a ha
      have ka := key a
      have ya := hYm a
      tauto
  · exfalso
    push_neg at hclean
    obtain ⟨j0, h0, h1⟩ := hclean
    have hD' : 3 * ν ≤ c (vdl k j0) + c (vnB k j0) + c (vnA k j0) := by
      simp only [c]
      by_cases h1' : vnB k j0 ∈ A <;> by_cases h2 : vnA k j0 ∈ A <;>
        simp [h0, h1', h2, gwt] at h1 ⊢ <;> omega
    have s1 : d * (2 * ν) + ν ≤ ∑ j, (c (vdl k j) + c (vnB k j) + c (vnA k j)) := by
      calc d * (2 * ν) + ν = ∑ j : Fin d, (2 * ν + if j = j0 then ν else 0) := by
            simp [Finset.sum_add_distrib]
        _ ≤ _ := Finset.sum_le_sum (fun j _ => by
            by_cases h : j = j0
            · subst h; simp only [if_true]; omega
            · simp only [h, if_false, add_zero]; exact hD j)
    omega

theorem gview {k d : Nat} (P : Finset (Fin k)) (T : Finset (Fin d)) (Y : Finset (Fin k))
    (A : Finset (GV k d)) (hA : ∀ v, v ∈ A ↔ gcanon T Y v) (i : Fin k) :
    gport P i ∈ A ↔ i ∈ symmDiff Y P := by
  rw [hA]
  unfold gport
  split_ifs with h <;> simp [gcanon, Finset.mem_symmDiff, h]

theorem gadget_core {k d : Nat} (P : Finset (Fin k))
    (F : Finset (Fin d) → Finset (Finset (Fin k)))
    (hcl : ∀ Z, ∀ X ∈ F Z, ∀ Y ∈ F Z, tmeet P X Y ∈ F Z ∧ tjoin P X Y ∈ F Z)
    (hne : ∃ Z X, X ∈ F Z) :
    ∃ (imp : Finset (Fin d) → Fin k → Fin k → Prop) (w : GV k d → Nat), (∀ v, 0 < w v) ∧
      (let cov := fun A : Finset (GV k d) =>
        ∀ a b, (gadj0 imp a b ∨ gadj0 imp b a) → a ∈ A ∨ b ∈ A
      let opt := fun A : Finset (GV k d) => cov A ∧ ∀ B, cov B → A.sum w ≤ B.sum w
      (∀ X, (∃ Z, X ∈ F Z) ↔ ∃ A, opt A ∧ ∀ i, (gport P i ∈ A ↔ i ∈ X)) ∧
      ((∀ Z T, Z ≠ T → Disjoint (F Z) (F T)) → ∀ A B, opt A → opt B →
        (∀ i, gport P i ∈ A ↔ gport P i ∈ B) → A = B)) := by
  classical
  let imp : Finset (Fin d) → Fin k → Fin k → Prop :=
    fun Z a b => ∀ Y ∈ F Z, a ∈ symmDiff Y P → b ∈ symmDiff Y P
  let wx : Finset (Fin d) → Fin k → Nat :=
    fun Z a => if (F Z).Nonempty ∧ ¬ ∃ Y ∈ F Z, a ∈ symmDiff Y P then 2 else 1
  let wy : Finset (Fin d) → Fin k → Nat :=
    fun Z a => if (F Z).Nonempty ∧ ¬ ∃ Y ∈ F Z, a ∉ symmDiff Y P then 2 else 1
  let sel : Finset (Fin d) → Nat :=
    fun Z => if (F Z).Nonempty then 2 + ∑ a, (3 - (wx Z a + wy Z a)) else k + 1
  let ν : Nat := ∑ Z : Finset (Fin d), (sel Z + ∑ a, (wx Z a + wy Z a)) + 1
  have hwx : ∀ Z a, 1 ≤ wx Z a := by intro Z a; simp only [wx]; split_ifs <;> omega
  have hwy : ∀ Z a, 1 ≤ wy Z a := by intro Z a; simp only [wy]; split_ifs <;> omega
  have hwx2 : ∀ Z a, wx Z a ≤ 2 := by intro Z a; simp only [wx]; split_ifs <;> omega
  have hwy2 : ∀ Z a, wy Z a ≤ 2 := by intro Z a; simp only [wy]; split_ifs <;> omega
  have hs : ∀ Z, 1 ≤ sel Z := by intro Z; simp only [sel]; split_ifs <;> omega
  have hx1 : ∀ Z a Y, Y ∈ F Z → a ∈ symmDiff Y P → wx Z a = 1 := by
    intro Z a Y hY ha
    simp only [wx]; rw [if_neg]; exact fun hh => hh.2 ⟨Y, hY, ha⟩
  have hy1 : ∀ Z a Y, Y ∈ F Z → a ∉ symmDiff Y P → wy Z a = 1 := by
    intro Z a Y hY ha
    simp only [wy]; rw [if_neg]; exact fun hh => hh.2 ⟨Y, hY, ha⟩
  have hxy3 : ∀ Z, (F Z).Nonempty → ∀ a, wx Z a + wy Z a ≤ 3 := by
    intro Z hZ a
    obtain ⟨Y0, hY0⟩ := hZ
    by_cases h : a ∈ symmDiff Y0 P
    · have := hx1 Z a Y0 hY0 h; have := hwy2 Z a; omega
    · have := hy1 Z a Y0 hY0 h; have := hwx2 Z a; omega
  have hselN : ∀ Z, (F Z).Nonempty → sel Z + ∑ a, (wx Z a + wy Z a) = 3 * k + 2 := by
    intro Z hZ
    have : ∑ a, (3 - (wx Z a + wy Z a)) + ∑ a, (wx Z a + wy Z a) = 3 * k := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun a _ => Nat.sub_add_cancel (hxy3 Z hZ a))]
      simp [mul_comm]
    simp only [sel, if_pos hZ]; omega
  have hselE : ∀ Z, ¬ (F Z).Nonempty → sel Z + ∑ a, (wx Z a + wy Z a) = 3 * k + 1 := by
    intro Z hZ
    have : ∑ a, (wx Z a + wy Z a) = 2 * k := by simp [wx, wy, hZ, mul_comm]
    simp only [sel, if_neg hZ]; omega
  have hsel : ∀ Z, sel Z + ∑ a, (wx Z a + wy Z a) ≤ 3 * k + 2 := by
    intro Z
    by_cases hZ : (F Z).Nonempty
    · rw [hselN Z hZ]
    · rw [hselE Z hZ]; omega
  refine ⟨imp, gwt wx wy sel ν, fun v => gwt_pos _ _ _ _ (Nat.succ_pos _) hwx hwy hs v, ?_⟩
  intro cov opt
  have hcv : ∀ A, cov A ↔ ∀ a b, gadj0 imp a b → a ∈ A ∨ b ∈ A := by
    intro A
    constructor
    · intro h a b hab; exact h a b (Or.inl hab)
    · intro h a b hab
      rcases hab with h' | h'
      · exact h a b h'
      · exact (h b a h').symm
  have hlb : ∀ A, cov A → d * (2 * ν) + ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a))
      ≤ A.sum (gwt wx wy sel ν) + 2 := fun A hA =>
    gadget_lb imp wx wy sel ν A ((hcv A).1 hA) (fun Z a Y _ h => h) hwx hwy hsel rfl
  have hcan : ∀ T X, X ∈ F T → ∃ C : Finset (GV k d),
      (∀ v, v ∈ C ↔ gcanon T (symmDiff X P) v) ∧ cov C ∧
      C.sum (gwt wx wy sel ν) + 2
        = d * (2 * ν) + ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a)) := by
    intro T X hX
    refine ⟨Finset.univ.filter (fun v => gcanon T (symmDiff X P) v), fun v => by simp, ?_, ?_⟩
    · rw [hcv]
      intro a b hab
      have := gcanon_cover imp T (symmDiff X P) (fun a b h ha => h X hX ha) a b hab
      simpa using this
    · exact gcanon_cost wx wy sel ν T (symmDiff X P) _ (fun v => by simp) (hselN T ⟨X, hX⟩)
        (fun a ha => hx1 T a X hX ha) (fun a ha => hy1 T a X hX ha)
  have hoptC : ∀ C, cov C → C.sum (gwt wx wy sel ν) + 2
      = d * (2 * ν) + ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a)) → opt C :=
    fun C h1 h2 => ⟨h1, fun B hB => by have := hlb B hB; omega⟩
  obtain ⟨Z0, X0, hX0⟩ := hne
  obtain ⟨C0, -, hC0c, hC0s⟩ := hcan Z0 X0 hX0
  have htight : ∀ A, opt A → A.sum (gwt wx wy sel ν) + 2
      = d * (2 * ν) + ∑ Z, (sel Z + ∑ a, (wx Z a + wy Z a)) := fun A hA => by
    have := hA.2 C0 hC0c
    have := hlb A hA.1
    omega
  have hstruct : ∀ A, opt A → ∃ (T : Finset (Fin d)) (Y : Finset (Fin k)),
      (∀ v, v ∈ A ↔ gcanon T Y v) ∧ symmDiff Y P ∈ F T := by
    intro A hA
    obtain ⟨T, Y, t1, t2, t3, t4⟩ := gadget_tight imp wx wy sel ν A ((hcv A).1 hA.1)
      (fun Z a Y _ h => h) hwx hwy hs hsel rfl (htight A hA)
    have hTne : (F T).Nonempty := by
      by_contra h
      have := hselE T h
      omega
    refine ⟨T, Y, t2, ?_⟩
    refine twisted_repr (hcl T) hTne (symmDiff Y P) ?_ ?_ ?_
    · intro a ha
      rw [symmDiff_symmDiff_cancel_right] at ha
      by_contra hcon
      have := (t3 a ha).1
      simp only [wx] at this
      rw [if_pos ⟨hTne, hcon⟩] at this
      omega
    · intro b hb
      rw [symmDiff_symmDiff_cancel_right] at hb
      by_contra hcon
      have := t4 b hb
      simp only [wy] at this
      rw [if_pos ⟨hTne, hcon⟩] at this
      omega
    · intro a ha b hb
      rw [symmDiff_symmDiff_cancel_right] at ha hb
      by_contra hcon
      push_neg at hcon
      exact hb ((t3 a ha).2 b (fun Y' hY' h => hcon Y' hY' h))
  refine ⟨fun X => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨Z, hZ⟩
    obtain ⟨C, hCm, hCc, hCs⟩ := hcan Z X hZ
    refine ⟨C, hoptC C hCc hCs, fun i => ?_⟩
    rw [gview P Z _ C hCm i, symmDiff_symmDiff_cancel_right]
  · rintro ⟨A, hA, hv⟩
    obtain ⟨T, Y, hm, hY⟩ := hstruct A hA
    refine ⟨T, ?_⟩
    have : X = symmDiff Y P := by
      ext i; rw [← hv i, gview P T Y A hm i]
    rw [this]; exact hY
  · intro hdis A B hA hB hv
    obtain ⟨T, Y, hm, hY⟩ := hstruct A hA
    obtain ⟨T', Y', hm', hY'⟩ := hstruct B hB
    have e : symmDiff Y P = symmDiff Y' P := by
      ext i; rw [← gview P T Y A hm i, ← gview P T' Y' B hm' i]; exact hv i
    have eY : Y = Y' := symmDiff_left_injective P e
    subst eY
    have eT : T = T' := by
      by_contra h
      exact Finset.disjoint_left.1 (hdis T T' h) hY hY'
    subst eT
    ext v; rw [hm, hm']

end PEqualNP.Outside.L_lib_1508

theorem PEqualNP.Outside.L_lib_1508 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let opt := fun {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (C : Finset (Fin N)) =>
  cover G C ∧ ∀ B, cover G B → C.sum w ≤ B.sum w
let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
let view := fun {k N : Nat} (p : Fin k → Fin N) (C : Finset (Fin N)) =>
  Finset.univ.filter (fun i => p i ∈ C)
let meet := fun {k : Nat} (P X Y : Finset (Fin k)) => ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)
let join := fun {k : Nat} (P X Y : Finset (Fin k)) => ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)
∀ (k d : Nat) (R : Finset (Finset (Fin k))) (unique : Bool), R.Nonempty →
let split := ∃ (P : Finset (Fin k)) (F : Finset (Fin d) → Finset (Finset (Fin k))),
  (∀ X, X ∈ R ↔ ∃ Z, X ∈ F Z) ∧
  (∀ Z, ∀ X ∈ F Z, ∀ Y ∈ F Z, meet P X Y ∈ F Z ∧ join P X Y ∈ F Z) ∧
  (unique=true → ∀ Z T, Z ≠ T → Disjoint (F Z) (F T))
let host := fun (bound : Bool) => ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
  (p : Fin k → Fin N) (D S I O : Finset (Fin N)),
  let sel := fun C => opt G w C ∧ I ⊆ C ∧ Disjoint O C
  (∀ e ∈ G, e.1<e.2) ∧
  D.card ≤ d ∧ bip G D S ∧
  (∀ X, X ∈ R ↔ ∃ C, sel C ∧ view p C=X) ∧
  (unique=true → ∀ B C, sel B → sel C → view p B=view p C → B=C) ∧
  (bound=true → I=∅ ∧ O=∅ ∧ Function.Injective p ∧ (∀ v, 0<w v) ∧
    N ≤ 5*d+2*k+2+(3*(k+1)^2+1)*2^d)
(split ↔ host false) ∧ (host false → host true)) := by
  intro cover opt bip view meet join k d R unique hR split host
  have h1 : host false → split := PEqualNP.Outside.L_lib_1508.host_imp_split k d R unique hR
  have h2 : split → host true := by
    intro hs
    rcases Nat.eq_zero_or_pos k with rfl | hk
    ·
      obtain ⟨Y, hY⟩ := hR
      refine ⟨0, ∅, fun _ => 1, id, ∅, ∅, ∅, ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; exact absurd he (Finset.notMem_empty e)
      · simp
      · intro e he; exact absurd he (Finset.notMem_empty e)
      · intro X
        have : X = Y := Subsingleton.elim _ _
        subst this
        refine ⟨fun _ => ⟨∅, ⟨⟨fun e he => absurd he (Finset.notMem_empty e),
          fun B _ => by rw [Subsingleton.elim B ∅]⟩, Finset.empty_subset _,
          Finset.disjoint_empty_left _⟩, Subsingleton.elim _ _⟩, fun _ => hY⟩
      · intro _ B C _ _ _; exact Subsingleton.elim _ _
      · intro _; exact ⟨rfl, rfl, fun a => a.elim0, fun _ => Nat.one_pos, Nat.zero_le _⟩
    ·

      classical
      obtain ⟨P, F, hRF, hcl, hdis⟩ := hs
      have hcl' : ∀ Z, ∀ X ∈ F Z, ∀ Y ∈ F Z, PEqualNP.Outside.L_lib_1508.tmeet P X Y ∈ F Z ∧
          PEqualNP.Outside.L_lib_1508.tjoin P X Y ∈ F Z := by
        intro Z X hX Y hY
        have h := hcl Z X hX Y hY
        have e1 : PEqualNP.Outside.L_lib_1508.tmeet P X Y = meet P X Y := by
          ext v
          simp only [meet, PEqualNP.Outside.L_lib_1508.mem_tmeet, Finset.mem_union,
            Finset.mem_sdiff, Finset.mem_inter]
          tauto
        have e2 : PEqualNP.Outside.L_lib_1508.tjoin P X Y = join P X Y := by
          ext v
          simp only [join, PEqualNP.Outside.L_lib_1508.mem_tjoin, Finset.mem_union,
            Finset.mem_sdiff, Finset.mem_inter]
          tauto
        rw [e1, e2]; exact h
      obtain ⟨X0, hX0⟩ := hR
      obtain ⟨Z0, hZ0⟩ := (hRF X0).1 hX0
      obtain ⟨imp, w, hpos, hc1, hc2⟩ :=
        PEqualNP.Outside.L_lib_1508.gadget_core P F hcl' ⟨Z0, X0, hZ0⟩
      refine PEqualNP.Outside.L_lib_1508.host_of_type k d R unique
        (PEqualNP.Outside.L_lib_1508.GV k d) inferInstance
        (fun a b => PEqualNP.Outside.L_lib_1508.gadj0 imp a b ∨
          PEqualNP.Outside.L_lib_1508.gadj0 imp b a)
        w (PEqualNP.Outside.L_lib_1508.gport P)
        (Finset.univ.image (fun j : Fin d => (.inl (.inl j) : PEqualNP.Outside.L_lib_1508.GV k d)))
        (Finset.univ.filter (fun v => PEqualNP.Outside.L_lib_1508.gsideA v))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro a h
        rcases h with h | h <;> exact PEqualNP.Outside.L_lib_1508.gadj0_irrefl imp a h
      · exact (Finset.card_image_le).trans (by simp)
      · intro a b hab ha hb
        have ha' : ¬ PEqualNP.Outside.L_lib_1508.gisD a := fun h => ha (by
          obtain ⟨j, rfl⟩ := (PEqualNP.Outside.L_lib_1508.gisD_iff a).1 h
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hb' : ¬ PEqualNP.Outside.L_lib_1508.gisD b := fun h => hb (by
          obtain ⟨j, rfl⟩ := (PEqualNP.Outside.L_lib_1508.gisD_iff b).1 h
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hab with h | h
        · exact PEqualNP.Outside.L_lib_1508.gadj0_bip imp a b h ha' hb'
        · have := PEqualNP.Outside.L_lib_1508.gadj0_bip imp b a h hb' ha'
          tauto
      · intro X
        refine (hRF X).trans ((hc1 X).trans ⟨?_, ?_⟩)
        · rintro ⟨A, hA, hv⟩
          refine ⟨A, hA, ?_⟩
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hv i
        · rintro ⟨A, hA, hv⟩
          refine ⟨A, hA, fun i => ?_⟩
          rw [← hv]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · intro hu A B hA hB hv
        refine hc2 (hdis hu) A B hA hB (fun i => ?_)
        have := congrArg (fun T => i ∈ T) hv
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] using this
      · exact PEqualNP.Outside.L_lib_1508.gport_injective P
      · exact hpos
      · exact PEqualNP.Outside.L_lib_1508.card_GV_le k d
  have h3 : host true → host false := by
    rintro ⟨N, G, w, p, D, S, I, O, a, b, c, d', e, -⟩
    exact ⟨N, G, w, p, D, S, I, O, a, b, c, d', e, fun h => absurd h (by decide)⟩
  exact ⟨⟨fun s => h3 (h2 s), h1⟩, fun h => h2 (h1 h)⟩
