import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124162__k16

namespace L_lib_370_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem getD_snoc (L : List Bool) (b : Bool) (j : ℕ) :
    (L ++ [b]).getD j false = if j = L.length then b else L.getD j false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h1 | h1
    · rw [List.getD_append _ _ _ _ h1]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem run (φ : ℕ → ℕ) :
    ∀ (gs : List Gate) (W W' : List Bool),
      (∀ k, k < gs.length → ∀ i, (φ i = W'.length + k ↔ i = W.length + k)) →
      (∀ i, W.getD i false = W'.getD (φ i) false) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W).getD i false
        = ((gs.map fun g => ({ op := g.op, inputs := g.inputs.map φ } : Gate)).foldl
            (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W').getD (φ i) false := by
  intro gs
  induction gs with
  | nil => intro W W' _ h; simpa using h
  | cons g gs ih =>
    intro W W' hφ h
    simp only [List.foldl_cons, List.map_cons]
    apply ih
    · intro k hk i
      have := hφ (k + 1) (by simp; omega) i
      simp only [List.length_append, List.length_singleton]
      constructor
      · intro hi; exact by have := this.1 (by omega); omega
      · intro hi; exact by have := this.2 (by omega); omega
    · intro i
      rw [getD_snoc, getD_snoc]
      have hb : g.op.eval (g.inputs.map fun i => W.getD i false)
          = g.op.eval ((g.inputs.map φ).map fun i => W'.getD i false) := by
        rw [List.map_map]; congr 1; apply List.map_congr_left; intro j _; exact h j
      have h0 := hφ 0 (by simp) i
      simp only [Nat.add_zero] at h0
      by_cases hi : i = W.length
      · rw [if_pos hi, if_pos (h0.2 hi)]; exact hb
      · rw [if_neg hi, if_neg (fun h' => hi (h0.1 h'))]; exact h i

theorem main (n n' m m' s : ℕ) (A : Fin n → Fin n' → Bool) (e : Fin m → Fin n) (f : Fin m' → Fin n')
    (he : Function.Injective e) (hf : Function.Injective f) (hA : RepSizeAtMost A s) :
    RepSizeAtMost (fun u v => A (e u) (f v)) s := by
  classical
  obtain ⟨C, hmono, hsize, hrep⟩ := hA
  set L := C.gates.length with hL
  set BIG := m + m' + L with hBIG
  let φ : ℕ → ℕ := fun i =>
    if h1 : i < n then
      (if h : ∃ u : Fin m, (e u : ℕ) = i then ((Classical.choose h : Fin m) : ℕ) else BIG)
    else if h2 : i < n + n' then
      (if h : ∃ v : Fin m', (f v : ℕ) = i - n then m + ((Classical.choose h : Fin m') : ℕ) else BIG)
    else m + m' + (i - (n + n'))
  refine ⟨⟨C.gates.map fun g => ({ op := g.op, inputs := g.inputs.map φ } : Gate), φ C.output⟩,
    ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have := hmono g0 hg0
    simpa using this
  · simpa [Circuit.size] using hsize
  · intro u v
    have key := run φ C.gates (oneEach (e u) (f v)) (oneEach u v) ?_ ?_ C.output
    · have h1 := hrep (e u) (f v)
      simp only [Circuit.eval, Circuit.wires] at h1 ⊢
      rw [← h1, key]
    · intro k hk i
      simp only [oneEach, List.length_append, List.length_ofFn]
      simp only [φ]
      constructor
      · intro hi
        split_ifs at hi with h1 h3 h2 h4
        · have := (Classical.choose h3).isLt; omega
        · omega
        · have := (Classical.choose h4).isLt; omega
        · omega
        · omega
      · intro hi
        rw [dif_neg (by omega), dif_neg (by omega)]; omega
    · intro i
      simp only [φ]
      by_cases h1 : i < n
      · rw [dif_pos h1]
        have hx : (oneEach (e u) (f v)).getD i false = decide (i = (e u : ℕ)) := by
          simp only [oneEach]
          rw [List.getD_append _ _ _ _ (by simpa using h1)]
          simp [List.getD_eq_getElem?_getD, h1, Fin.ext_iff]
        rw [hx]
        split_ifs with h3
        · have hc := Classical.choose_spec h3
          have hlt := (Classical.choose h3).isLt
          have hy : (oneEach u v).getD ((Classical.choose h3 : Fin _) : ℕ) false
              = decide (((Classical.choose h3 : Fin _) : ℕ) = (u : ℕ)) := by
            simp only [oneEach]
            rw [List.getD_append _ _ _ _ (by simpa using hlt)]
            simp [List.getD_eq_getElem?_getD, hlt, Fin.ext_iff]
          rw [hy]
          apply decide_eq_decide.2
          constructor
          · intro h; exact congrArg Fin.val (he (Fin.ext (hc.trans h)))
          · intro h; rw [← hc, show Classical.choose h3 = u from Fin.ext h]
        · rw [List.getD_eq_default _ _ (by simp [oneEach] <;> omega)]
          simp only [decide_eq_false_iff_not]
          intro h; exact h3 ⟨u, h.symm⟩
      · rw [dif_neg h1]
        by_cases h2 : i < n + n'
        · rw [dif_pos h2]
          have hx : (oneEach (e u) (f v)).getD i false = decide (i - n = (f v : ℕ)) := by
            simp only [oneEach]
            rw [List.getD_append_right _ _ _ _ (by simp; omega)]
            simp only [List.length_ofFn]
            simp [List.getD_eq_getElem?_getD, show i - n < n' by omega, Fin.ext_iff]
          rw [hx]
          split_ifs with h3
          · have hc := Classical.choose_spec h3
            have hlt := (Classical.choose h3).isLt
            have hy : (oneEach u v).getD (m + ((Classical.choose h3 : Fin _) : ℕ)) false
                = decide (((Classical.choose h3 : Fin _) : ℕ) = (v : ℕ)) := by
              simp only [oneEach]
              rw [List.getD_append_right _ _ _ _ (by simp)]
              simp only [List.length_ofFn, Nat.add_sub_cancel_left]
              simp [List.getD_eq_getElem?_getD, hlt, Fin.ext_iff]
            rw [hy]
            apply decide_eq_decide.2
            constructor
            · intro h; exact congrArg Fin.val (hf (Fin.ext (hc.trans h)))
            · intro h; rw [← hc, show Classical.choose h3 = v from Fin.ext h]
          · rw [List.getD_eq_default _ _ (by simp [oneEach] <;> omega)]
            simp only [decide_eq_false_iff_not]
            intro h; exact h3 ⟨v, h.symm⟩
        · rw [dif_neg h2]
          rw [List.getD_eq_default _ _ (by simp [oneEach] <;> omega),
            List.getD_eq_default _ _ (by simp [oneEach] <;> omega)]

end L_lib_370_aux

theorem L_lib_370 :
    ∀ (n n' m m' s : ℕ) (A : Fin n → Fin n' → Bool) (e : Fin m → Fin n) (f : Fin m' → Fin n'), Function.Injective e → Function.Injective f → PEqualNP.Represents.RepSizeAtMost A s → PEqualNP.Represents.RepSizeAtMost (fun u v => A (e u) (f v)) s :=
  L_lib_370_aux.main

namespace L_meta_80317.Helpers
open PEqualNP.CircuitLowerBounds
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
 gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
   wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
 simp [wiresFrom, List.foldl_append]
theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
   ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
 induction gs with
 | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
   have : wiresFrom (g :: gs) w
       = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
   rw [this, ht]; simp
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
   (wiresFrom gs w).length = w.length + gs.length := by
 obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
 rw [ht]; simp [hl]
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
   (wiresFrom gs w).getD i false = w.getD i false := by
 obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
 rw [ht, List.getD_append _ _ _ _ h]
end L_meta_80317.Helpers
namespace L_meta_80317.RepReads
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity L_meta_80317.Helpers
open PEqualNP.Represents
theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
   wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
     [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
 rw [wiresFrom_append]; rfl
theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
   (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
 split_ifs with h
 · subst h; simp
 · rcases Nat.lt_or_gt_of_ne h with h | h
   · exact List.getD_append _ _ _ _ h
   · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
   ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
     ∀ x y : List Bool, x.length = n → y.length = n →
       (∀ i ∈ N', x.getD i false = y.getD i false) →
       ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
 induction gs using List.reverseRecOn with
 | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
 | append_singleton gs g ih =>
   intro N
   have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
   have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
   by_cases hm : n + gs.length ∈ N
   · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
     refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
     · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
       have h2 := Finset.card_erase_of_mem hm
       have h3 := List.toFinset_card_le g.inputs
       have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
       rw [List.length_append, List.length_singleton]
       omega
     · have H := hN x y hx hy h
       rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
         length_wiresFrom, hx, hy]
       split_ifs with hk
       · congr 1
         apply List.map_congr_left
         intro a ha
         exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
       · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
   · obtain ⟨N', hc, hN⟩ := ih hgs N
     refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
     · rw [List.length_append, List.length_singleton]; omega
     · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
         length_wiresFrom, hx, hy]
       have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
       rw [if_neg hk, if_neg hk]
       exact hN x y hx hy h i hi
theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
   (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
   (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
 simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
 rcases hop with hop | hop <;> rw [hop] at he ⊢
 · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
   exact fun i hi => h i (he i hi)
 · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
   obtain ⟨i, hi, hv⟩ := he
   exact ⟨i, hi, h i hv⟩
theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
   (x y : List Bool) (hl : x.length = y.length)
   (h : ∀ i, x.getD i false = true → y.getD i false = true) :
   ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
 induction gs using List.reverseRecOn with
 | nil => exact h
 | append_singleton gs g ih =>
   have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
   intro i
   rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
     hl]
   split_ifs with hk
   · exact op_mono g (hg g (by simp)) _ _ H
   · exact H i
def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)
theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
   (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
 unfold inp
 by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]
theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
   oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
 have hu := u.2
 have hv := v.2
 apply List.ext_getElem
 · simp [oneEach, inp]
 · intro i h1 h2
   simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
   by_cases hi : i < n
   · rw [List.getElem_append_left (by simpa using hi)]
     simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
       decide_eq_decide]
     omega
   · rw [List.getElem_append_right (by simp; omega)]
     simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
       Finset.mem_singleton, decide_eq_decide]
     omega
def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
 Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false
def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
 Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false
theorem reads_le {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
   (forcedL A).card + (forcedR A).card ≤ s + 1 := by
 obtain ⟨C, hC, hs, hR⟩ := h
 obtain ⟨S, hcard, hS⟩ := needed (n + m) C.gates (fun g hg => (hC g hg).2) {C.output}
 have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
   fun g hg => (hC g hg).1
 have hev : ∀ P, C.eval (inp (n + m) P) =
     (wiresFrom C.gates (inp (n + m) P)).getD C.output false := fun P => rfl
 have hoff : ∀ P w, w ∉ S → C.eval (inp (n + m) P) = C.eval (inp (n + m) (P.erase w)) := by
   intro P w hw
   rw [hev, hev]
   refine hS _ _ (by simp [inp]) (by simp [inp]) (fun i hi => ?_) _ (Finset.mem_singleton_self _)
   rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
   have : i ≠ w := fun e => hw (e ▸ hi)
   tauto
 have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → C.eval (inp (n + m) P) = true →
     C.eval (inp (n + m) Q) = true := by
   intro P Q hPQ
   rw [hev, hev]
   refine mono C.gates hop _ _ (by simp [inp]) (fun i => ?_) _
   rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
   exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
 have hA : ∀ (u : Fin n) (v : Fin m), C.eval (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
   intro u v
   rw [← oneEach_eq]; exact hR u v
 have hL : ∀ u ∈ forcedL A, (u : ℕ) ∈ S := by
   intro u hu
   obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
   by_contra hw
   have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
   rw [hA, h1] at e
   have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
     simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
     tauto) e.symm
   rw [hA, h2] at this
   exact Bool.noConfusion this
 have hRr : ∀ v ∈ forcedR A, n + (v : ℕ) ∈ S := by
   intro v hv
   obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
   by_contra hw
   have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
   rw [hA, h1] at e
   have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
     simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
     tauto) e.symm
   rw [hA, h2] at this
   exact Bool.noConfusion this
 have hsub : (forcedL A).image (fun u : Fin n => (u : ℕ)) ∪
     (forcedR A).image (fun v : Fin m => n + (v : ℕ)) ⊆ S := by
   intro i hi
   rcases Finset.mem_union.1 hi with hi | hi
   · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi; exact hL u hu
   · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hRr v hv
 have hdis : Disjoint ((forcedL A).image (fun u : Fin n => (u : ℕ)))
     ((forcedR A).image (fun v : Fin m => n + (v : ℕ))) := by
   rw [Finset.disjoint_left]
   intro i h1 h2
   obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
   obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
   have := u.2
   omega
 have hcc := Finset.card_le_card hsub
 rw [Finset.card_union_of_disjoint hdis,
   Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
   Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at hcc
 rw [Finset.card_singleton] at hcard
 have : C.gates.length ≤ s := hs
 omega
end L_meta_80317.RepReads
namespace L_meta_80317.RI
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity L_meta_80317.Helpers
open PEqualNP.Represents RepReads
open scoped Classical
section kill
variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)
def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩
noncomputable def st : ℕ → List Gate × (ℕ → Option ℕ)
 | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
 | j + 1 =>
   let p := st j
   let g := gat gs j
   if ∃ i ∈ g.inputs, p.2 i = none then
     (p.1, Function.update p.2 (N + j)
       (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
   else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
     Function.update p.2 (N + j) (some (N + p.1.length)))
def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none
theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
   ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
     (if (gat gs j).op = GateOp.and then none
       else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
 rw [st]; exact if_pos h
theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
   ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
     ((st N Z gs j).2 i).getD 0⟩],
     Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
 rw [st]; exact if_neg h
theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
 by_cases hd : Dead N Z gs j
 · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
 · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _
theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
 induction j with
 | zero => intro w h; simp [st, show ¬ w < N by omega]
 | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)
theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
   (st N Z gs k).2 w = (st N Z gs j).2 w := by
 induction k, hjk using Nat.le_induction with
 | base => rfl
 | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih
theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
   (st N Z gs j).2 w = none := by
 by_cases hw : w < N + j
 · rw [← st_final N Z gs hjk hw]; exact h
 · exact st_late N Z gs j w (by omega)
theorem st_len (j : ℕ) : (st N Z gs j).1.length +
   ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
 induction j with
 | zero => simp [st]
 | succ j ih =>
   rw [Finset.range_add_one, Finset.filter_insert]
   by_cases hd : Dead N Z gs j
   · rw [if_pos hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
     show (st N Z gs j).1.length + _ = _
     omega
   · rw [if_neg hd, st_keep N Z gs hd]
     simp only [List.length_append, List.length_singleton]
     omega
theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
 induction j with
 | zero =>
   intro w a h
   simp only [st] at h
   split_ifs at h with hw
   · simp only [Option.some.injEq] at h
     simp [st]; omega
 | succ j ih =>
   intro w a h
   by_cases hd : Dead N Z gs j
   · rw [st_dead N Z gs hd] at h ⊢
     by_cases hw : w = N + j
     · subst hw
       simp only [Function.update_self] at h
       split_ifs at h
       have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
       obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
       exact ih i a hi
     · simp only [Function.update_of_ne hw] at h
       exact ih w a h
   · rw [st_keep N Z gs hd] at h ⊢
     simp only [List.length_append, List.length_singleton]
     by_cases hw : w = N + j
     · subst hw
       simp only [Function.update_self, Option.some.injEq] at h
       omega
     · simp only [Function.update_of_ne hw] at h
       have := ih w a h
       omega
variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
   (gat gs j).inputs.length ≤ 2 := by
 by_cases h : j < gs.length
 · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
   simpa using this
 · rw [gat, List.getD_eq_default _ _ (by omega)]; simp
include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
   g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
 induction j with
 | zero => simp [st]
 | succ j ih =>
   by_cases hd : Dead N Z gs j
   · rw [st_dead N Z gs hd]; exact ih
   · rw [st_keep N Z gs hd]
     intro g hg
     rcases List.mem_append.1 hg with hg | hg
     · exact ih g hg
     · rw [List.mem_singleton.1 hg]
       have := gat_ok gs hgs j
       simpa using this
theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
 rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]
include hgs in
theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
   ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false = false) ∧
   ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (inp N P)).getD a false =
     (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false := by
 induction j with
 | zero =>
   intro w
   simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
   constructor
   · intro h
     split_ifs at h with hw
     simp only [decide_eq_false_iff_not]; tauto
   · intro a h
     split_ifs at h with hw
     simp only [Option.some.injEq] at h
     subst h
     rw [decide_eq_decide]; tauto
 | succ j ih =>
   have H := ih (by omega)
   have hl1 : (wiresFrom (gs.take j) (inp N (P \ Z))).length = N + j := by
     rw [length_wiresFrom, List.length_take]; simp [inp]; omega
   have hl2 : (wiresFrom (st N Z gs j).1 (inp N P)).length = N + (st N Z gs j).1.length := by
     rw [length_wiresFrom]; simp [inp]
   have hok := gat_ok gs hgs j
   rw [take_succ gs j (by omega), wiresFrom_snoc]
   set V := wiresFrom (gs.take j) (inp N (P \ Z)) with hV
   intro w
   rw [getD_snoc, hl1]
   by_cases hd : Dead N Z gs j
   · rw [st_dead N Z gs hd]
     by_cases hw : w = N + j
     · subst hw
       simp only [Function.update_self, if_true]
       obtain ⟨i, hi, hoff⟩ := hd
       have hi0 := (H i).1 hoff
       rcases hok.1 with hop | hop
       · simp only [hop, if_true]
         refine ⟨fun _ => ?_, fun a h => by simp at h⟩
         rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
         intro h
         have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
         rw [hi0] at this; simp at this
       · simp only [hop, reduceCtorEq, if_false]
         have hlen := hok.2
         constructor
         · intro h
           rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
           rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
           rintro ⟨b, hb, hb1⟩
           obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
           have := (H i').1 (h i' hi')
           rw [this] at hb1; simp at hb1
         · intro a h
           obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
           rw [(H i').2 a hia, GateOp.eval]
           have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia
           have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
             intro b hb
             by_contra hn
             push Not at hn
             have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
               intro c hc
               simp only [Finset.mem_insert, Finset.mem_singleton] at hc
               rcases hc with rfl | rfl | rfl <;> simpa
             have := Finset.card_le_card h3
             rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
               rfl⟩] at this
             have := List.toFinset_card_le (gat gs j).inputs
             omega
           apply Bool.eq_iff_iff.2
           rw [List.any_eq_true]
           constructor
           · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
           · rintro ⟨b, hb, hb1⟩
             obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
             rcases hall c hc with rfl | rfl
             · rw [hi0] at hb1; simp at hb1
             · exact hb1
     · simp only [Function.update_of_ne hw, if_neg hw]
       exact H w
   · rw [st_keep N Z gs hd]
     by_cases hw : w = N + j
     · subst hw
       simp only [Function.update_self, if_true]
       refine ⟨fun h => by simp at h, fun a h => ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       rw [wiresFrom_snoc, getD_snoc, hl2, if_pos rfl]
       simp only [List.map_map]
       congr 1
       apply List.map_congr_left
       intro i hi
       obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
         cases h : (st N Z gs j).2 i with
         | none => exact absurd ⟨i, hi, h⟩ hd
         | some b => exact ⟨b, rfl⟩
       simp only [Function.comp_apply, hb, Option.getD_some]
       exact (H i).2 b hb
     · simp only [Function.update_of_ne hw, if_neg hw]
       refine ⟨(H w).1, fun a h => ?_⟩
       have hlt := st_lt N Z gs j w a h
       rw [wiresFrom_snoc, getD_snoc, hl2, if_neg (by omega)]
       exact (H w).2 a h
def Live (o : ℕ) : ℕ → Prop :=
 Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o
theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
   (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
   ∀ w, Live N gs o w →
     (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
 induction j with
 | zero => intro w hw; simpa [wiresFrom] using h w hw
 | succ j ih =>
   intro w hw
   have H := ih (by omega)
   rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
     length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
   split_ifs with hwj
   · congr 1
     apply List.map_congr_left
     intro a ha
     exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
   · exact H w hw
include hgs in
theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
   (ho : (st N Z gs gs.length).2 o ≠ none) :
   Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
 set k := gs.length with hk
 let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
 let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
 let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
   (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
 let W := Z0 ∪ Y.image fun j => N + j
 have hYK : Y ⊆ K := by
   intro j hj
   obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
   refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
   by_contra hd
   have hjk' := Finset.mem_range.1 hjk
   rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
   simp at hz
 have hW : W ⊆ Q.image fun q => q.2 := by
   intro w hw
   have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
     rcases Finset.mem_union.1 hw with h | h
     · obtain ⟨h1, h2, h3⟩ := hZ0 w h
       refine ⟨?_, h3⟩
       rw [st_final N Z gs (Nat.zero_le k) (by omega)]
       simp [st, h2]
     · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
       exact (Finset.mem_filter.1 hj).2
   have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
   rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
   · exact absurd e hne
   · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
     refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
     · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
     · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
 have hWc : W.card = Z0.card + Y.card := by
   have : Disjoint Z0 (Y.image fun j => N + j) := by
     rw [Finset.disjoint_left]
     intro i h1 h2
     obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
     have := (hZ0 _ h1).1
     omega
   show (Z0 ∪ Y.image fun j => N + j).card = _
   rw [Finset.card_union_of_disjoint this,
     Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
 have hQ : Q.card ≤ K.card + Y.card := by
   show (K.sigma _).card ≤ _
   rw [Finset.card_sigma]
   calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
       ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
         apply Finset.sum_le_sum
         intro j hj
         obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
         have hjk' := Finset.mem_range.1 hjk
         have hok := gat_ok gs hgs j
         have hc := List.toFinset_card_le (gat gs j).inputs
         have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
           fun i => (st N Z gs j).2 i = none
         split_ifs with hY
         · omega
         ·
           have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
             hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
           rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
           simp only [Function.update_self] at hsome
           obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
             by_contra hn
             push Not at hn
             apply hsome
             split_ifs
             · rfl
             · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
           have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
               (gat gs j).inputs.toFinset.card :=
             Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
           omega
     _ = K.card + Y.card := by
         rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
           Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
 have h1 := Finset.card_le_card hW
 have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
 have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
   Finset.card_le_card fun j hj => by
     obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
     exact Finset.mem_filter.2 ⟨a, b⟩
 omega
include hgs in
theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
   (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) = true) :
   ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧
     ∀ P, D.eval (inp N P) = Circuit.eval ⟨gs, o⟩ (inp N (P \ Z)) := by
 have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
 simp only [List.take_length] at hv
 have ho : (st N Z gs gs.length).2 o ≠ none := by
   intro e
   have := (hv P0).1 e
   rw [show Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) =
     (wiresFrom gs (inp N (P0 \ Z))).getD o false from rfl, this] at hP0
   exact Bool.noConfusion hP0
 obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
 refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, fun P => (hv P).2 a ha⟩
 have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
 have h2 := st_len N Z gs gs.length
 show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
 omega
end kill
theorem induced : ∀ (n m s : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) (K : Finset (Fin m)), (∀ u ∈ R, ∃ v ∈ K, A u v = false) → (∀ v ∈ K, ∃ u ∈ R, A u v = false) → (∃ u ∈ R, ∃ v ∈ K, A u v = true) → PEqualNP.Represents.RepSizeAtMost A s → ∃ s' : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v => A u v && decide (u ∈ R) && decide (v ∈ K)) s' ∧ s' + ((Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧ ∃ a' : Fin n, A a' b = false)).card + (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧ ∃ b' : Fin m, A a b' = false)).card) ≤ s + ((R.filter (fun a => ∃ b ∈ K, A a b = true)).card + (K.filter (fun b => ∃ a ∈ R, A a b = true)).card) := by
 intro n m s A R K hR hK ⟨u0, hu0, v0, hv0, h0⟩ ⟨⟨gs, o⟩, hC, hs, hrep⟩
 let BL := R.filter fun a => ∃ b ∈ K, A a b = true
 let BR := K.filter fun b => ∃ a ∈ R, A a b = true
 let Z : Finset ℕ := (Finset.univ.filter fun a : Fin n => a ∉ BL).image (fun a : Fin n => (a : ℕ)) ∪
   (Finset.univ.filter fun b : Fin m => b ∉ BR).image (fun b : Fin m => n + (b : ℕ))
 have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hC
 have hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hC g hg).1
 have hZl : ∀ a : Fin n, (a : ℕ) ∈ Z ↔ a ∉ BL := by
   intro a
   simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
   constructor
   · rintro (⟨x, hx, e⟩ | ⟨x, _, e⟩)
     · rwa [← Fin.ext e]
     · have := a.2; omega
   · exact fun h => Or.inl ⟨a, h, rfl⟩
 have hZr : ∀ b : Fin m, n + (b : ℕ) ∈ Z ↔ b ∉ BR := by
   intro b
   simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
   constructor
   · rintro (⟨x, _, e⟩ | ⟨x, hx, e⟩)
     · have := x.2; omega
     · rwa [← Fin.ext (show (x : ℕ) = b by omega)]
   · exact fun h => Or.inr ⟨b, h, rfl⟩
 have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = true →
     Circuit.eval ⟨gs, o⟩ (inp (n + m) Q) = true := by
   intro P Q hPQ
   refine mono gs hop _ _ (by simp [inp]) (fun i => ?_) _
   rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
   exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
 have hA : ∀ (u : Fin n) (v : Fin m),
     Circuit.eval ⟨gs, o⟩ (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
   intro u v; rw [← oneEach_eq]; exact hrep u v
 have hoff : ∀ P w, ¬ Live (n + m) gs o w →
     Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = Circuit.eval ⟨gs, o⟩ (inp (n + m) (P.erase w)) := by
   intro P w hw
   have := live_dep (n + m) gs o (inp (n + m) P) (inp (n + m) (P.erase w)) (by simp [inp])
     (by simp [inp]) (fun i hi => by
       rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
       have : i ≠ w := fun e => hw (e ▸ hi)
       tauto) gs.length le_rfl o Relation.ReflTransGen.refl
   rw [List.take_length] at this
   exact this
 have hL : ∀ u ∈ forcedL A, Live (n + m) gs o (u : ℕ) := by
   intro u hu
   obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
   by_contra hw
   have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
   rw [hA, h1] at e
   have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
     simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
     tauto) e.symm
   rw [hA, h2] at this
   exact Bool.noConfusion this
 have hRr : ∀ v ∈ forcedR A, Live (n + m) gs o (n + (v : ℕ)) := by
   intro v hv
   obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
   by_contra hw
   have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
   rw [hA, h1] at e
   have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
     simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
     tauto) e.symm
   rw [hA, h2] at this
   exact Bool.noConfusion this
 have hBL : BL ⊆ forcedL A := by
   intro a ha
   obtain ⟨_, b, hb, hab⟩ := Finset.mem_filter.1 ha
   obtain ⟨a', _, ha'⟩ := hK b hb
   exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hab, a', ha'⟩
 have hBR : BR ⊆ forcedR A := by
   intro b hb
   obtain ⟨_, a, ha, hab⟩ := Finset.mem_filter.1 hb
   obtain ⟨b', _, hb'⟩ := hR a ha
   exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hab, b', hb'⟩
 let Z0 : Finset ℕ := (forcedL A \ BL).image (fun a : Fin n => (a : ℕ)) ∪
   (forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))
 have hZ0 : ∀ i ∈ Z0, i < n + m ∧ i ∈ Z ∧ Live (n + m) gs o i := by
   intro i hi
   rcases Finset.mem_union.1 hi with hi | hi
   · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
     obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
     exact ⟨by have := a.2; omega, (hZl a).2 h2, hL a h1⟩
   · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
     obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
     exact ⟨by have := b.2; omega, (hZr b).2 h2, hRr b h1⟩
 have hZ0c : Z0.card = (forcedL A \ BL).card + (forcedR A \ BR).card := by
   have hdis : Disjoint ((forcedL A \ BL).image (fun a : Fin n => (a : ℕ)))
       ((forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))) := by
     rw [Finset.disjoint_left]
     intro i h1 h2
     obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
     obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
     have := u.2
     omega
   show (_ ∪ _ : Finset ℕ).card = _
   rw [Finset.card_union_of_disjoint hdis,
     Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
     Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]
 have hval : ∀ (u : Fin n) (v : Fin m),
     Circuit.eval ⟨gs, o⟩ (inp (n + m) (({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z)) =
       (A u v && decide (u ∈ R) && decide (v ∈ K)) := by
   intro u v
   by_cases hu : u ∈ BL
   · by_cases hv : v ∈ BR
     · have hu' := (Finset.mem_filter.1 hu).1
       have hv' := (Finset.mem_filter.1 hv).1
       rw [show ({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z = {(u : ℕ), n + (v : ℕ)} from by
         rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
         intro i hi
         rcases Finset.mem_insert.1 hi with rfl | hi
         · rw [hZl]; exact fun h => h hu
         · rw [Finset.mem_singleton.1 hi, hZr]; exact fun h => h hv, hA]
       simp [hu', hv']
     ·
       have hu' := (Finset.mem_filter.1 hu).1
       obtain ⟨b, hb, hab⟩ := hR u hu'
       have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
         by_contra hne
         simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
         exact hv (Finset.mem_filter.2 ⟨hne.2, u, hne.1.2, hne.1.1⟩)
       rw [e1]
       by_contra hne
       rw [Bool.not_eq_false] at hne
       have := hmono _ {(u : ℕ), n + (b : ℕ)} (fun i hi => by
         obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
         rcases Finset.mem_insert.1 h1 with rfl | h1
         · simp
         · rw [Finset.mem_singleton.1 h1] at h2; exact absurd ((hZr v).2 hv) h2) hne
       rw [hA, hab] at this
       exact Bool.noConfusion this
   ·
     have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
       by_contra hne
       simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
       exact hu (Finset.mem_filter.2 ⟨hne.1.2, v, hne.2, hne.1.1⟩)
     rw [e1]
     by_contra hne
     rw [Bool.not_eq_false] at hne
     obtain ⟨b, hb, a, hab⟩ : ∃ b : Fin m, (n + (v : ℕ) ∉ Z → b = v) ∧ ∃ a : Fin n, A a b = false := by
       by_cases hv : v ∈ BR
       · obtain ⟨a, _, ha⟩ := hK v (Finset.mem_filter.1 hv).1
         exact ⟨v, fun _ => rfl, a, ha⟩
       · obtain ⟨a, _, ha⟩ := hK v0 hv0
         exact ⟨v0, fun h => absurd ((hZr v).2 hv) h, a, ha⟩
     have := hmono _ {(a : ℕ), n + (b : ℕ)} (fun i hi => by
       obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
       rcases Finset.mem_insert.1 h1 with rfl | h1
       · exact absurd ((hZl u).2 hu) h2
       · rw [Finset.mem_singleton.1 h1] at h2 ⊢
         rw [hb h2]; simp) hne
     rw [hA, hab] at this
     exact Bool.noConfusion this
 obtain ⟨D, hD1, hD2, hD3⟩ := kill (n + m) Z gs hgs o Z0 hZ0 {(u0 : ℕ), n + (v0 : ℕ)}
   (by rw [hval]; simp [h0, hu0, hv0])
 refine ⟨D.size, ⟨D, hD1, le_rfl, fun u v => ?_⟩, ?_⟩
 · rw [oneEach_eq, hD3, hval]
 · have c1 := Finset.card_sdiff_add_card_eq_card hBL
   have c2 := Finset.card_sdiff_add_card_eq_card hBR
   have hs' : gs.length ≤ s := hs
   have e1 : (Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧
     ∃ a' : Fin n, A a' b = false)).card = (forcedL A).card := by unfold forcedL; congr
   have e2 : (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧
     ∃ b' : Fin m, A a b' = false)).card = (forcedR A).card := by unfold forcedR; congr
   have e3 : (R.filter (fun a => ∃ b ∈ K, A a b = true)).card = BL.card := by congr
   have e4 : (K.filter (fun b => ∃ a ∈ R, A a b = true)).card = BR.card := by congr
   rw [e1, e2]
   try rw [e3, e4]
   omega
end L_meta_80317.RI
namespace L_meta_80317.Leaf
def NR : ℕ := 6
def NC : ℕ := 6
def za1 : ℕ := 36
def FULL : ℕ := 0xfffffffff
def T : ℕ := 22954902082
def rawInputs : List (ℕ × ℕ) :=
 [(1, 0x3f), (2, 0xfc0), (3, 0x3f000), (4, 0xfc0000), (5, 0x3f000000), (6, 0xfc0000000),
  (7, 0x41041041), (8, 0x82082082), (9, 0x104104104), (10, 0x208208208), (11, 0x410410410), (12, 0x820820820)]
def rawP : List ℕ := rawInputs.map Prod.snd
def rankP : List ℕ := [0x104104104, 0xfc0000, 0x3f000, 0x3f, 0x410410410, 0x41041041, 0x3f000000, 0xfc0, 0x208208208, 0xfc0000000, 0x82082082, 0x820820820]
def MAXR : ℕ := 12
def FF : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
section CoreTheory
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma zb9 (d : Bool) (a b : ℕ) : op d a b = op d b a := by
 cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma zem (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
   bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
 cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by
 cases d <;> simp [op]
def Al (R : ℕ → ℕ) (_ : Bool) (a b : ℕ) : Prop := R a = 0 ∨ R b = 0
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := Or.symm h
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := Or.inl rfl
def gkey (ra rb : ℕ) (d : Bool) : ℕ :=
 bif Nat.ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
 else rb * 32 + ra * 2 + (bif d then 1 else 0)
lemma zbb (ra rb : ℕ) (d : Bool) : gkey ra rb d = gkey rb ra d := by
 unfold gkey
 cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble rb ra
 · have : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
   have : ra < rb := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
   omega
 · simp
 · simp
 · have : ra = rb := le_antisymm (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
   subst this; simp
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool}
   (ha : ra ≤ 15) (hb : rb ≤ 15) (ha' : ra' ≤ 15) (hb' : rb' ≤ 15)
   (he : gkey ra rb d = gkey ra' rb' d') :
   d = d' ∧ ((ra = ra' ∧ rb = rb') ∨ (ra = rb' ∧ rb = ra')) := by
 unfold gkey at he
 cases d <;> cases d' <;> cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble ra' rb' <;>
   simp only [h1, h2, Bool.cond_true, Bool.cond_false] at he
 all_goals first
   | (have q1 := Nat.le_of_ble_eq_true h1; have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
   | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
   | (have q1 := Nat.le_of_ble_eq_true h1
      have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
      refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
   | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
      refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
   | omega
inductive Sol (R : ℕ → ℕ) (m tg : ℕ) : ℕ → Set ℕ → Prop
 | done {q : ℕ} {S : Set ℕ} : tg ∈ S → Sol R m tg q S
 | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
     Sol R m tg q (insert (op d a b) S) → Sol R m tg (q + 1) S
lemma Sol.mono {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S) :
   ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m tg q' S' := by
 induction h with
 | done h => intro q' S' _ hs; exact .done (hs h)
 | bi h1 h2 ha _ ih =>
   intro q' S' hq hs
   obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
   exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S)
   (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m tg q S := by
 induction h with
 | done h => exact .done h
 | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S) : Sol Z0 m tg q S :=
 h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m tg : ℕ) : ℕ → Finset ℕ → Prop
 | stop : Live R m tg 0 {tg}
 | bi {k : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b →
     Live R m tg k (insert (op d a b) U) → Live R m tg (k + 1) (insert a (insert b U))
inductive LiveL (R : ℕ → ℕ) (lb m tg : ℕ) : ℕ → Finset ℕ → Prop
 | stop : LiveL R lb m tg 0 {tg}
 | bi {k : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b →
     (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
     LiveL R lb m tg k (insert (op d a b) U) → LiveL R lb m tg (k + 1) (insert a (insert b U))
lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m tg k : ℕ} {S : Finset ℕ}
   (h : LiveL R lb m tg k S) (hle : lb' ≤ lb) : LiveL R lb' m tg k S := by
 induction h with
 | stop => exact .stop
 | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih
lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m tg k : ℕ} {S : Finset ℕ}
   (h : LiveL R lb m tg k S) : Live Z0 m tg k S := by
 induction h with
 | stop => exact .stop
 | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveL.ofZ0 {R : ℕ → ℕ} {m tg k : ℕ} {S : Finset ℕ}
   (h : Live Z0 m tg k S) : LiveL R 0 m tg k S := by
 induction h with
 | stop => exact .stop
 | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih
lemma LiveL.ofR {R : ℕ → ℕ} {lb m tg k : ℕ} {S : Finset ℕ}
   (h : Live R m tg k S) : LiveL R lb m tg k S := by
 induction h with
 | stop => exact .stop
 | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih
lemma Live.toZ0 {R : ℕ → ℕ} {m tg k : ℕ} {S : Finset ℕ}
   (h : Live R m tg k S) : Live Z0 m tg k S := by
 induction h with
 | stop => exact .stop
 | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma Live.sol {m tg k : ℕ} {S : Finset ℕ} (h : Live R m tg k S) : Sol Z0 m tg k (S : Set ℕ) := by
 induction h with
 | stop => exact .done (by simp)
 | @bi k d a b U _ _ _ ih =>
   refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
   intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S) :
   ∃ k ≤ q, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m tg k S0 := by
 induction h with
 | @done q S h => exact ⟨0, by omega, {tg}, by simpa using h, .stop⟩
 | @bi q S d a b ha hb hal _ ih =>
   obtain ⟨k, hk, S1, hs, hl⟩ := ih
   by_cases hg : op d a b ∈ S1
   · by_cases hab : a = b
     · subst hab; rw [op_self] at hs
       exact ⟨k, by omega, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
     refine ⟨k + 1, by omega, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
     intro x hx
     simp at hx
     rcases hx with rfl | rfl | ⟨h1, h2⟩
     · exact ha
     · exact hb
     · exact (hs h1).resolve_left h2
   · exact ⟨k, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma zd2 {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma zbp (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
 a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Bi.live {m tg a b k : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m tg k S') :
   Live R m tg (k + 1) S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
 obtain ⟨hab, U, rfl, rfl, hal⟩ := h
 exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [zb9], hal.symm⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
   a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
 obtain ⟨_, U, rfl, rfl, _⟩ := h
 refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
 intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m tg k : ℕ) (S : Finset ℕ) : Prop :=
 Live R m tg k S ∧ ∀ q < k, ¬ Sol Z0 m tg q (C m S)
lemma Bi.sol {m tg a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
   (hs : Sol Z0 m tg q (C m S')) : Sol Z0 m tg (q + 1) (C m S) := by
 obtain ⟨ha, hb, hsub⟩ := h.sub
 refine .bi (d := d) (a := a) (b := b) (zbp _ _ (by simpa using ha)) (zbp _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
 intro x hx
 rcases hx with hx | hx
 · have := hsub hx; simp at this
   rcases this with rfl | h'
   · exact Or.inl rfl
   · exact Or.inr (Or.inl h')
 · exact Or.inr (Or.inr hx)
lemma Bi.min {m tg a b k : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
   (hl : Live R m tg k S') (hm : ∀ q < k + 1, ¬ Sol Z0 m tg q (C m S)) : Min R m tg k S' :=
 ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.fresh {m tg a b k : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
   (hl : Live R m tg k S') (hm : ∀ q < k + 1, ¬ Sol Z0 m tg q (C m S)) : op d a b ∉ C m S := by
 intro hg
 apply hm k (by omega)
 refine hl.sol.mono le_rfl fun x hx => ?_
 have := h.sub.2.2 hx; simp at this
 rcases this with rfl | h'
 · exact hg
 · exact Or.inl h'
lemma Min.size {m tg : ℕ} : ∀ {k : ℕ} {S : Finset ℕ}, Min R m tg k S → S.card ≤ k + 1 := by
 intro k S ⟨hl, hm⟩
 induction hl with
 | stop => simp
 | @bi k d a b U hab hal hl ih =>
   have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
   have ih := ih (hu.min hl hm).2
   have hf : op d a b ∉ U := fun h => hu.fresh hl hm (zbp _ _ (by simp [h]))
   have h1 := Finset.card_insert_le a (insert b U)
   have h2 := Finset.card_insert_le b U
   rw [Finset.card_insert_of_notMem hf] at ih; omega
inductive Canon (m tg : ℕ) (R : ℕ → ℕ) : ℕ → ℕ → Finset ℕ → Prop
 | stop {ls k : ℕ} {S : Finset ℕ} : S.card ≤ 1 → Live Z0 m tg k S → Canon m tg R ls k S
 | bi {ls k : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ} :
     Bi R d a b S S1 → (ls = 0 ∨ a = ls ∨ b = ls ∨ ls < op d a b) →
     Canon m tg R (op d a b) k S1 → Canon m tg R ls (k + 1) S
lemma Canon.live {m tg : ℕ} {R : ℕ → ℕ} {ls k : ℕ} {S : Finset ℕ}
   (hc : Canon m tg R ls k S) : Live Z0 m tg k S := by
 induction hc with
 | stop _ hl => exact hl
 | bi hb _ _ ih =>
   obtain ⟨hab, U, rfl, rfl, _⟩ := hb
   exact .bi hab (al0 _ _ _) ih
lemma live_swap {R : ℕ → ℕ} {m tg k : ℕ} {d1 d2 : Bool} {a b c e : ℕ} {S S1 S2 : Finset ℕ}
   (hb1 : Bi R d1 a b S S1) (hb2 : Bi R d2 c e S1 S2) (hl : Live R m tg k S2)
   (hm : ∀ q < k + 2, ¬ Sol Z0 m tg q (C m S))
   (hc : c ≠ op d1 a b) (he : e ≠ op d1 a b) :
   ∃ S1', Bi R d2 c e S S1' ∧ Bi R d1 a b S1' S2 := by
 obtain ⟨hab, U1, rfl, rfl, hal1⟩ := hb1
 obtain ⟨hce, U2, e1, rfl, hal2⟩ := hb2
 have hfr1 : op d1 a b ∉ insert a (insert b U1) := fun h =>
   (Bi.fresh (⟨hab, U1, rfl, rfl, hal1⟩ : Bi R d1 a b _ _) (Bi.live ⟨hce, U2, e1, rfl, hal2⟩ hl) hm) (zbp _ _ (by simpa using h))
 have ho1U1 : op d1 a b ∉ U1 := fun h => hfr1 (by simp [h])
 have ho1S1 : op d1 a b ∈ insert c (insert e U2) := by rw [← e1]; simp
 have ho1U2 : op d1 a b ∈ U2 := by
   simp only [Finset.mem_insert] at ho1S1
   rcases ho1S1 with h | h | h
   · exact absurd h.symm hc
   · exact absurd h.symm he
   · exact h
 set U := U2.erase (op d1 a b) with hU
 have hU2 : U2 = insert (op d1 a b) U := (Finset.insert_erase ho1U2).symm
 have ho1U : op d1 a b ∉ U := Finset.notMem_erase _ _
 have hU1_eq : U1 = insert c (insert e U) := by
   have h1 : (insert (op d1 a b) U1).erase (op d1 a b) = (insert c (insert e U2)).erase (op d1 a b) := congrArg (·.erase (op d1 a b)) e1
   rw [Finset.erase_insert ho1U1, hU2] at h1
   rw [h1]; ext x; simp only [Finset.mem_erase, Finset.mem_insert]
   constructor
   · rintro ⟨hne, rfl | rfl | rfl | hx⟩
     · exact Or.inl rfl
     · exact Or.inr (Or.inl rfl)
     · exact absurd rfl hne
     · exact Or.inr (Or.inr hx)
   · rintro (rfl | rfl | hx)
     · exact ⟨hc, Or.inl rfl⟩
     · exact ⟨he, Or.inr (Or.inl rfl)⟩
     · exact ⟨fun h => ho1U (h ▸ hx), Or.inr (Or.inr (Or.inr hx))⟩
 refine ⟨insert (op d2 c e) (insert a (insert b U)), ⟨hce, insert a (insert b U), ?_, rfl, hal2⟩,
   ⟨hab, insert (op d2 c e) U, ?_, ?_, hal1⟩⟩
 · rw [hU1_eq]; ext x; simp only [Finset.mem_insert]; tauto
 · ext x; simp only [Finset.mem_insert]; tauto
 · rw [hU2]; ext x; simp only [Finset.mem_insert]; tauto
def OK_ls (R : ℕ → ℕ) (m tg ls k : ℕ) (S : Finset ℕ) : Prop :=
 ∀ k0 d a b S1, k = k0 + 1 → Bi R d a b S S1 → Live R m tg k0 S1 → (ls = 0 ∨ a = ls ∨ b = ls ∨ ls < op d a b)
lemma ok_ls0 (R : ℕ → ℕ) (m tg k : ℕ) (S : Finset ℕ) : OK_ls R m tg 0 k S :=
 fun _ _ _ _ _ _ _ _ => Or.inl rfl
lemma zen {m tg : ℕ} :
   ∀ (k : ℕ) (R : ℕ → ℕ) (ls : ℕ) (S : Finset ℕ),
   Min R m tg k S → OK_ls R m tg ls k S → Canon m tg R ls k S := by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
   intro R ls S hm hok
   by_cases hcard : 2 ≤ S.card
   · classical
     have hEx : ∃ o, ∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m tg k0 S1 ∧ op d a b = o := by
       cases hhl : hm.1 with
       | stop => simp at hcard
       | @bi k0 d a b U hab hal hl1 =>
         exact ⟨op d a b, k0, d, a, b, insert (op d a b) U, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl1, rfl⟩
     obtain ⟨k0, d, a, b, S1, rfl, hb, hl1, ho0⟩ := Nat.find_spec hEx
     have hpor := hok k0 d a b S1 rfl hb hl1
     have hok1 : OK_ls R m tg (op d a b) k0 S1 := by
       intro k1 d2 c e S2 hk0 hb2 hl2
       by_cases hc : c = op d a b
       · exact Or.inr (Or.inl hc)
       · by_cases he : e = op d a b
         · exact Or.inr (Or.inr (Or.inl he))
         · subst hk0
           obtain ⟨S1', hb2', hb1'⟩ := live_swap hb hb2 hl2 hm.2 hc he
           have hle : op d a b ≤ op d2 c e := by
             rw [ho0]
             exact Nat.find_min' hEx ⟨k1 + 1, d2, c, e, S1', rfl, hb2', hb1'.live hl2, rfl⟩
           have hne : op d2 c e ≠ op d a b := by
             intro heq
             have hmem : op d a b ∈ S1 := by obtain ⟨_, U, _, rfl, _⟩ := hb; simp
             exact hb2.fresh hl2 (hb.min (hb2.live hl2) hm.2).2 (heq ▸ zbp _ _ hmem)
           exact Or.inr (Or.inr (Or.inr (by omega)))
     exact .bi hb hpor (ih k0 (by omega) R (op d a b) S1 (hb.min hl1 hm.2) hok1)
   · exact .stop (by omega) hm.1.toZ0
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 15) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
   {m tg lb k : ℕ} {S : Finset ℕ} (hl : LiveL R lb m tg k S)
   (hm : ∀ q < k, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
   Live R m tg k S ∨
   ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lb ≤ gkey (R a) (R b) d ∧ Bi Z0 d a b S S1 ∧
     LiveL R (gkey (R a) (R b) d + 1) m tg k0 S1 := by
 induction hl with
 | stop => exact Or.inl .stop
 | @bi k d0 a b U hab hal0 hl ih =>
   set Q : Set ℕ := {x | R x ≠ 0} with hQ
   have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
     intro hg
     apply hm k (by omega)
     refine hl.toZ0.sol.mono le_rfl fun x hx => ?_
     simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
     rcases hx with rfl | hx
     · exact hg
     · exact Or.inl (Or.inr (by simp [hx]))
   have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
   have hfR : R (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
   have hm' : ∀ q < k, ¬ Sol Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
     intro q hq hs
     refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
     rintro x ((hx | hx) | hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
       rcases hx with rfl | hx
       · exact Or.inl rfl
       · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
     · exact Or.inr (Or.inr hx)
   rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb_xy, ⟨hxy, V, e1, rfl, _⟩, hl1⟩
   · by_cases hW : R a ≠ 0 ∧ R b ≠ 0
     · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
         rcases hal0 with h' | h' | h'
         · exact absurd h' hW.1
         · exact absurd h' hW.2
         · exact h'
       refine Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, LiveL.ofR h⟩
     · have har : Al R d0 a b := by
         by_contra hc; simp only [Al, not_or] at hc; exact hW hc
       exact Or.inl (.bi hab har h)
   · have swap_xy : ∀ (hal_next : R a = 0 ∨ R b = 0 ∨ gkey (R x) (R y) d + 1 ≤ gkey (R a) (R b) d0),
         ∃ k1 d1 a1 b1 S1', k0 + 1 + 1 = k1 + 1 ∧ R a1 ≠ 0 ∧ R b1 ≠ 0 ∧ lb ≤ gkey (R a1) (R b1) d1 ∧ Bi Z0 d1 a1 b1 (insert a (insert b U)) S1' ∧
           LiveL R (gkey (R a1) (R b1) d1 + 1) m tg k1 S1' := by
       intro hal_next
       set o := op d0 a b with ho
       have nx : x ≠ o := fun e => hx (e ▸ hfR)
       have ny : y ≠ o := fun e => hy (e ▸ hfR)
       have hmV : o ∈ V := by
         have : o ∈ insert x (insert y V) := by rw [← e1]; simp
         simp at this
         rcases this with h | h | h
         · exact absurd h.symm nx
         · exact absurd h.symm ny
         · exact h
       have eU : U = insert x (insert y (V.erase o)) := by
         ext z
         by_cases hz : z = o
         · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
         · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
           simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
           exact this
       refine ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hlb_xy,
         ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, al0 _ _ _⟩, ?_⟩
       · rw [eU]; ext z; simp only [Finset.mem_insert]
         constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
       · ext z; simp only [Finset.mem_insert]
         constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
       · refine .bi hab hal_next ?_
         have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
           rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
         rw [this]; exact hl1
     by_cases hW : R a ≠ 0 ∧ R b ≠ 0
     · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
         rcases hal0 with h' | h' | h'
         · exact absurd h' hW.1
         · exact absurd h' hW.2
         · exact h'
       rcases Nat.lt_trichotomy (gkey (R a) (R b) d0) (gkey (R x) (R y) d) with hlt | heq | hgt
       · refine Or.inr ⟨k0 + 1, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, ?_⟩
         rw [e1]
         exact .bi hxy (Or.inr (Or.inr (Nat.succ_le_of_lt hlt))) (hl1.rel (by omega))
       · exfalso
         obtain ⟨rfl, ⟨e1', e2'⟩ | ⟨e1', e2'⟩⟩ := gkey_inj (hRle a) (hRle b) (hRle x) (hRle y) heq
         · have e1a : a = x := hRinj a x hW.1 e1'
           have e2b : b = y := hRinj b y hW.2 e2'
           subst e1a e2b
           refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
           simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
           rcases hz with rfl | hz
           · exact Or.inl (Or.inr (by simp))
           · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
             rw [← e1] at this; exact Or.inl (Or.inr this)
         · have e1a : a = y := hRinj a y hW.1 e1'
           have e2b : b = x := hRinj b x hW.2 e2'
           subst e1a e2b
           rw [zb9 d0 b a] at hl1
           refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
           simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
           rcases hz with rfl | hz
           · exact Or.inl (Or.inr (by simp))
           · have : z ∈ insert b (insert a V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
             rw [← e1] at this; exact Or.inl (Or.inr this)
       · exact Or.inr (swap_xy (Or.inr (Or.inr (Nat.succ_le_of_lt hgt))))
     · have har : R a = 0 ∨ R b = 0 := by by_contra hc; push Not at hc; exact hW hc
       exact Or.inr (swap_xy (har.imp id Or.inl))
lemma zbz (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
 apply Nat.eq_of_testBit_eq; intro i
 cases d <;> simp [zem] <;> grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma ze1 {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
   op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
 rw [zbz]
 rcases ha with h | h <;> rw [h] <;> cases d
 · left; simp [op]
 · right; right; simp [op]
 · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
 · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
 rcases op_cst (b := b) d ha with h | h | h
 · exact Or.inl h
 · exact Or.inr h
 · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
   op d a b &&& n ∈ C n (Im n S) := by
 rcases h with h | h
 · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
   · simp [C]
   · simp [C]
   · exact ze1 hb
 · rw [zb9]
   rcases op_cst (b := a) d h with e | e | e <;> rw [e]
   · simp [C]
   · simp [C]
   · exact ze1 ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
   (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
 rintro x (⟨y, hy, rfl⟩ | hx)
 · have := h hy; simp at this
   rcases this with rfl | h'
   · exact hg
   · exact hQ (ze1 h')
 · exact hQ (Or.inr hx)
lemma Bi.im {tg n a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
   (hs : Sol Z0 n (tg &&& n) q (C n (Im n S'))) :
   Sol Z0 n (tg &&& n) (q + 1) (C n (Im n S)) := by
 obtain ⟨ha, hb, hsub⟩ := h.sub
 refine .bi (d := d) (ze1 ha) (ze1 hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw [zbz]; exact Or.inl rfl
lemma Bi.kill {tg n a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
   (hc : Cst n a ∨ Cst n b) (hs : Sol Z0 n (tg &&& n) q (C n (Im n S'))) :
   Sol Z0 n (tg &&& n) q (C n (Im n S)) :=
 hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const {m tg n : ℕ} (hT0 : tg &&& n ≠ 0) (hT1 : tg &&& n ≠ n)
   {k : ℕ} {S : Finset ℕ} (h : Min R m tg k S) :
   ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (tg &&& n) q (C n (Im n S)) := by
 obtain ⟨hl, hm⟩ := h
 induction hl with
 | stop =>
   refine ⟨0, ?_, .done (ze1 (by simp))⟩
   rw [Finset.filter_eq_empty_iff.2]; · simp
   intro x hx; simp at hx; subst hx
   rintro (h | h); exacts [hT0 h, hT1 h]
 | @bi k d a b U hab hal hl ih =>
   have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
   obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
   have hf : op d a b ∉ U := fun h => hu.fresh hl hm (zbp _ _ (by simp [h]))
   have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
   have ca := Finset.card_insert_le a (U.filter (Cst n))
   have cb := Finset.card_insert_le b (U.filter (Cst n))
   by_cases hca : Cst n a
   · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
     rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
     by_cases hcb : Cst n b
     · rw [ite_eq_left hcb]
       rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
       have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
     · rw [ite_eq_right hcb]; omega
   · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
     by_cases hcb : Cst n b
     · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
       rw [ite_eq_left hcb]; omega
     · refine ⟨q + 1, ?_, hu.im hs⟩
       rw [ite_eq_right hcb]; omega
lemma Min.proper {m tg k : ℕ} (hT : tg &&& m = tg) (hT0 : tg ≠ 0) (hT1 : tg ≠ m)
   {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x) (h : Min R m tg k S) : 0 ∉ S ∧ m ∉ S := by
 obtain ⟨q, hq, hs⟩ := h.const (n := m) (by rwa [hT]) (by rwa [hT])
 have hi : Im m S = (S : Set ℕ) := by
   ext x; constructor
   · rintro ⟨y, hy, rfl⟩; simp only; rw [hS y hy]; exact hy
   · intro hx; exact ⟨x, hx, hS x hx⟩
 rw [hi, hT] at hs
 have key : ∀ x ∈ S, ¬ Cst m x := by
   intro x hx hc
   have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
   exact h.2 q (by omega) hs
 exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def Sep (w t f : ℕ) : Prop := w.testBit t = true ∧ w.testBit f = false
lemma op_sep {d : Bool} {a b t f : ℕ} (h : Sep (op d a b) t f) : Sep a t f ∨ Sep b t f := by
 unfold Sep at h ⊢
 rw [zem, zem] at h
 cases d <;> cases ha : a.testBit t <;> cases hb : b.testBit t <;> cases ha' : a.testBit f <;> cases hb' : b.testBit f <;> simp_all
lemma Live.cov {m tg k : ℕ} {S : Finset ℕ} (hl : Live R m tg k S)
   {t f : ℕ} (ht : tg.testBit t = true) (hf : tg.testBit f = false) :
   ∃ w ∈ S, Sep w t f := by
 induction hl with
 | stop => exact ⟨tg, by simp, ht, hf⟩
 | @bi k d a b U _ _ _ ih =>
   obtain ⟨w, hw, hsep⟩ := ih
   simp only [Finset.mem_insert] at hw
   rcases hw with rfl | hw
   · rcases op_sep hsep with h | h
     · exact ⟨a, by simp, h⟩
     · exact ⟨b, by simp, h⟩
   · exact ⟨w, by simp [hw], hsep⟩
def Uq (S : Finset ℕ) (w t f : ℕ) : Prop :=
 Sep w t f ∧ ∀ x ∈ S, x ≠ w → ¬ Sep x t f
def TF (tm fm t f : ℕ) : Prop := tm.testBit t = true ∧ fm.testBit f = true
def Ht (tm fm : ℕ) (S : Finset ℕ) (a b : ℕ) : Prop :=
 (∃ t f1 f2, TF tm fm t f1 ∧ TF tm fm t f2 ∧ Uq S a t f1 ∧ Uq S b t f2) ∧
 (∃ f t1 t2, TF tm fm t1 f ∧ TF tm fm t2 f ∧ Uq S a t1 f ∧ Uq S b t2 f)
lemma Ht.symm {tm fm : ℕ} {S : Finset ℕ} {a b : ℕ} (h : Ht tm fm S a b) : Ht tm fm S b a := by
 obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f, t1, t2, tf3, tf4, u3, u4⟩⟩ := h
 exact ⟨⟨t, f2, f1, tf2, tf1, u2, u1⟩, ⟨f, t2, t1, tf4, tf3, u4, u3⟩⟩
lemma zfe {m tg k a b c t f : ℕ} {d : Bool} {U : Finset ℕ}
   (ht : tg.testBit t = true) (hf : tg.testBit f = false)
   (hl : Live R m tg k (insert (op d a b) U))
   (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
   (hu : Uq (insert a (insert b U)) c t f) :
   Uq (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) t f := by
 obtain ⟨w, hw, hs⟩ := hl.cov ht hf
 by_cases hcc : c = a ∨ c = b
 · rw [ite_eq_left hcc]
   have hcU : c ∉ U := by rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
   have hU : ∀ x ∈ U, ¬ Sep x t f := fun x hx => hu.2 x (by simp [hx]) (fun e => hcU (e ▸ hx))
   simp only [Finset.mem_insert] at hw
   rcases hw with rfl | hw
   · refine ⟨hs, fun x hx hne => ?_⟩
     simp only [Finset.mem_insert] at hx
     exact hU x (hx.resolve_left hne)
   · exact absurd hs (hU w hw)
 · rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨hu.1, fun x hx hne => ?_⟩
   simp only [Finset.mem_insert] at hx
   rcases hx with rfl | hx
   · intro hsep
     rcases op_sep hsep with h | h
     · exact hu.2 a (by simp) (Ne.symm hcc.1) h
     · exact hu.2 b (by simp) (Ne.symm hcc.2) h
   · exact hu.2 x (by simp [hx]) hne
lemma bi_no_ht {m tg tm fm k a b : ℕ} {d : Bool} {U : Finset ℕ}
   (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
   (hfm : ∀ f, fm.testBit f = true → tg.testBit f = false)
   (hab : a ≠ b) (ha : a ∉ U)
   (hl : Live R m tg k (insert (op d a b) U))
   (hh : Ht tm fm (insert a (insert b U)) a b) : False := by
 cases d
 · obtain ⟨_, f, t1, t2, tf1, tf2, u1, u2⟩ := hh
   obtain ⟨w, hw, hs⟩ := hl.cov (htm t1 tf1.1) (hfm f tf1.2)
   simp only [Finset.mem_insert] at hw
   rcases hw with rfl | hw
   · have hnb : ¬ Sep b t1 f := u1.2 b (by simp) hab.symm
     have hbf : b.testBit f = false := u2.1.2
     have hbt : b.testBit t1 = false := by
       cases h : b.testBit t1
       · rfl
       · exact absurd ⟨h, hbf⟩ hnb
     have := hs.1; simp [op, hbt] at this
   · exact u1.2 w (by simp [hw]) (fun e => ha (e ▸ hw)) hs
 · obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, _⟩ := hh
   obtain ⟨w, hw, hs⟩ := hl.cov (htm t tf1.1) (hfm f1 tf1.2)
   simp only [Finset.mem_insert] at hw
   rcases hw with rfl | hw
   · have hnb : ¬ Sep b t f1 := u1.2 b (by simp) hab.symm
     have hbt : b.testBit t = true := u2.1.1
     have hbf : b.testBit f1 = true := by
       cases h : b.testBit f1
       · exact absurd ⟨hbt, h⟩ hnb
       · rfl
     have := hs.2; simp [op, hbf] at this
   · exact u1.2 w (by simp [hw]) (fun e => ha (e ▸ hw)) hs
lemma chrom {m tg tm fm k : ℕ} {S : Finset ℕ}
   (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
   (hfm : ∀ f, fm.testBit f = true → tg.testBit f = false)
   (hl : Live R m tg k S) (hm : ∀ q < k, ¬ Sol Z0 m tg q (C m (S : Set ℕ))) :
   ∃ (x : ℕ) (f : ℕ → ℕ), S.card + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧
     ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht tm fm S a b → f a ≠ f b := by
 induction hl with
 | stop =>
   refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
   intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
 | @bi k d a b U hab hal hl ih =>
   have hb_bi : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
   have hf : op d a b ∉ U := fun h => hb_bi.fresh hl hm (zbp _ _ (by simp [h]))
   obtain ⟨x, f, hx, hfx, hc⟩ := ih (hb_bi.min hl hm).2
   rw [Finset.card_insert_of_notMem hf] at hx
   have hfa : op d a b ≠ a := fun e => hb_bi.fresh hl hm (zbp _ _ (by rw [e]; simp))
   have hfb : op d a b ≠ b := fun e => hb_bi.fresh hl hm (zbp _ _ (by rw [e]; simp))
   by_cases haU : a ∈ U
   · by_cases hbU : b ∈ U
     · have eS : insert a (insert b U) = U := by
         rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
       refine ⟨x + 2, fun c => if c = a then x + 1 else if c = b then x + 2 else f c, by rw [eS]; omega, ?_, ?_⟩
       · intro c hcS; rw [eS] at hcS
         dsimp only; split_ifs <;> first | omega | (have := hfx c (by simp [hcS]); omega)
       · intro c1 h1 c2 h2 h12 hh
         rw [eS] at h1 h2
         by_cases q1 : c1 = a
         · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
           dsimp only; simp only [q1, q2, ↓reduceIte]
           by_cases r2 : c2 = b
           · simp only [r2, ↓reduceIte]; omega
           · simp only [r2, ↓reduceIte]; have := hfx c2 (by simp [h2]); omega
         · by_cases q2 : c2 = a
           · dsimp only; simp only [q1, q2, ↓reduceIte]
             by_cases r1 : c1 = b
             · simp only [r1, ↓reduceIte]; omega
             · simp only [r1, ↓reduceIte]; have := hfx c1 (by simp [h1]); omega
           · by_cases r1 : c1 = b
             · have r2 : c2 ≠ b := fun e => h12 (r1.trans e.symm)
               dsimp only; simp only [q1, q2, ↓reduceIte]; simp only [r1, r2, ↓reduceIte]; have := hfx c2 (by simp [h2]); omega
             · by_cases r2 : c2 = b
               · dsimp only; simp only [q1, q2, ↓reduceIte]; simp only [r1, r2, ↓reduceIte]; have := hfx c1 (by simp [h1]); omega
               · dsimp only; simp only [q1, q2, r1, r2, ↓reduceIte]
                 have hht' : Ht tm fm (insert (op d a b) U) c1 c2 := by
                   have mapU : ∀ {u t0 f0}, u ≠ a → u ≠ b → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 → Uq (insert (op d a b) U) u t0 f0 := by
                     intro u t0 f0 hua hub htf hu
                     have hres := zfe (htm t0 htf.1) (hfm f0 htf.2) hl (fun e => absurd e hua) (fun e => absurd e hub) hu
                     rwa [ite_eq_right (by rintro (rfl | rfl); exacts [hua rfl, hub rfl])] at hres
                   obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
                   exact ⟨⟨t, f1, f2, tf1, tf2, mapU q1 r1 tf1 u1, mapU q2 r2 tf2 u2⟩,
                          ⟨f0, t1, t2, tf3, tf4, mapU q1 r1 tf3 u3, mapU q2 r2 tf4 u4⟩⟩
                 exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 hht'
     · have eS : insert a (insert b U) = insert b U := by
         rw [Finset.insert_comm, Finset.insert_eq_of_mem haU]
       refine ⟨x + 1, fun c => if c = a then x + 1 else if c = b then f (op d a b) else f c, by rw [eS, Finset.card_insert_of_notMem hbU]; omega, ?_, ?_⟩
       · intro c hcS; rw [eS] at hcS
         dsimp only
         by_cases qa : c = a
         · simp [qa]
         · by_cases qb : c = b
           · simp only [qa, ↓reduceIte]; simp only [qb, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
           · simp only [qa, qb, ↓reduceIte]
             have hcU : c ∈ U := (Finset.mem_insert.1 hcS).resolve_left qb
             have := hfx c (by simp [hcU]); omega
       · intro c1 h1 c2 h2 h12 hh
         rw [eS] at h1 h2
         dsimp only
         by_cases q1 : c1 = a
         · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
           simp only [q1, q2, ↓reduceIte]
           by_cases r2 : c2 = b
           · simp only [r2, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
           · simp only [r2, ↓reduceIte]
             have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
             have := hfx c2 (by simp [h2U]); omega
         · by_cases q2 : c2 = a
           · simp only [q1, q2, ↓reduceIte]
             by_cases r1 : c1 = b
             · simp only [r1, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
             · simp only [r1, ↓reduceIte]
               have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
               have := hfx c1 (by simp [h1U]); omega
           · simp only [q1, q2, ↓reduceIte]
             have mapU : ∀ {u t0 f0}, u ≠ a → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
                 Uq (insert (op d a b) U) (if u = b then op d a b else u) t0 f0 := by
               intro u t0 f0 hua htf hu
               have hres := zfe (htm t0 htf.1) (hfm f0 htf.2) hl (fun e => absurd e hua) (fun _ => hbU) hu
               have eif : (if u = a ∨ u = b then op d a b else u) = (if u = b then op d a b else u) := by
                 by_cases hub : u = b <;> simp [hua, hub]
               rwa [eif] at hres
             have hht' : Ht tm fm (insert (op d a b) U) (if c1 = b then op d a b else c1) (if c2 = b then op d a b else c2) := by
               obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
               exact ⟨⟨t, f1, f2, tf1, tf2, mapU q1 tf1 u1, mapU q2 tf2 u2⟩,
                      ⟨f0, t1, t2, tf3, tf4, mapU q1 tf3 u3, mapU q2 tf4 u4⟩⟩
             by_cases r1 : c1 = b
             · have r2 : c2 ≠ b := fun e => h12 (r1.trans e.symm)
               simp only [r1, r2, ↓reduceIte] at hht' ⊢
               have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
               exact hc (op d a b) (by simp) c2 (by simp [h2U]) (fun e => hf (e ▸ h2U)) hht'
             · by_cases r2 : c2 = b
               · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                 have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                 exact hc c1 (by simp [h1U]) (op d a b) (by simp) (fun e => hf (e.symm ▸ h1U)) hht'
               · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                 have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                 have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                 exact hc c1 (by simp [h1U]) c2 (by simp [h2U]) h12 hht'
   · by_cases hbU : b ∈ U
     · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hbU]
       refine ⟨x + 1, fun c => if c = b then x + 1 else if c = a then f (op d a b) else f c, by rw [eS, Finset.card_insert_of_notMem haU]; omega, ?_, ?_⟩
       · intro c hcS; rw [eS] at hcS
         dsimp only
         by_cases qb : c = b
         · simp [qb]
         · by_cases qa : c = a
           · simp only [qb, ↓reduceIte]; simp only [qa, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
           · simp only [qb, qa, ↓reduceIte]
             have hcU : c ∈ U := (Finset.mem_insert.1 hcS).resolve_left qa
             have := hfx c (by simp [hcU]); omega
       · intro c1 h1 c2 h2 h12 hh
         rw [eS] at h1 h2
         dsimp only
         by_cases q1 : c1 = b
         · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
           simp only [q1, q2, ↓reduceIte]
           by_cases r2 : c2 = a
           · simp only [r2, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
           · simp only [r2, ↓reduceIte]
             have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
             have := hfx c2 (by simp [h2U]); omega
         · by_cases q2 : c2 = b
           · simp only [q1, q2, ↓reduceIte]
             by_cases r1 : c1 = a
             · simp only [r1, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
             · simp only [r1, ↓reduceIte]
               have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
               have := hfx c1 (by simp [h1U]); omega
           · simp only [q1, q2, ↓reduceIte]
             have mapU : ∀ {u t0 f0}, u ≠ b → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
                 Uq (insert (op d a b) U) (if u = a then op d a b else u) t0 f0 := by
               intro u t0 f0 hub htf hu
               have hres := zfe (htm t0 htf.1) (hfm f0 htf.2) hl (fun _ => haU) (fun e => absurd e hub) hu
               have eif : (if u = a ∨ u = b then op d a b else u) = (if u = a then op d a b else u) := by
                 by_cases hua : u = a <;> simp [hua, hub]
               rwa [eif] at hres
             have hht' : Ht tm fm (insert (op d a b) U) (if c1 = a then op d a b else c1) (if c2 = a then op d a b else c2) := by
               obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
               exact ⟨⟨t, f1, f2, tf1, tf2, mapU q1 tf1 u1, mapU q2 tf2 u2⟩,
                      ⟨f0, t1, t2, tf3, tf4, mapU q1 tf3 u3, mapU q2 tf4 u4⟩⟩
             by_cases r1 : c1 = a
             · have r2 : c2 ≠ a := fun e => h12 (r1.trans e.symm)
               simp only [r1, r2, ↓reduceIte] at hht' ⊢
               have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
               exact hc (op d a b) (by simp) c2 (by simp [h2U]) (fun e => hf (e ▸ h2U)) hht'
             · by_cases r2 : c2 = a
               · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                 have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                 exact hc c1 (by simp [h1U]) (op d a b) (by simp) (fun e => hf (e.symm ▸ h1U)) hht'
               · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                 have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                 have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                 exact hc c1 (by simp [h1U]) c2 (by simp [h2U]) h12 hht'
     · have ha' : a ∉ insert b U := by simp [hab, haU]
       refine ⟨x, fun c => if c = a ∨ c = b then f (op d a b) else f c, ?_, ?_, ?_⟩
       · rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hbU]; omega
       · intro c hcS
         dsimp only
         by_cases hcab : c = a ∨ c = b
         · simp only [hcab, ↓reduceIte]; exact hfx (op d a b) (by simp)
         · simp only [hcab, ↓reduceIte]
           simp only [Finset.mem_insert] at hcS
           have hcU : c ∈ U := by rcases hcS with rfl | rfl | h; exacts [absurd (Or.inl rfl) hcab, absurd (Or.inr rfl) hcab, h]
           exact hfx c (by simp [hcU])
       · intro c1 h1 c2 h2 h12 hh
         dsimp only
         have mapU : ∀ {u t0 f0}, TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
             Uq (insert (op d a b) U) (if u = a ∨ u = b then op d a b else u) t0 f0 :=
           fun htf hu => zfe (htm _ htf.1) (hfm _ htf.2) hl (fun _ => haU) (fun _ => hbU) hu
         have hht' : Ht tm fm (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
           obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
           exact ⟨⟨t, f1, f2, tf1, tf2, mapU tf1 u1, mapU tf2 u2⟩,
                  ⟨f0, t1, t2, tf3, tf4, mapU tf3 u3, mapU tf4 u4⟩⟩
         by_cases q1 : c1 = a ∨ c1 = b
         · by_cases q2 : c2 = a ∨ c2 = b
           · exfalso
             rcases q1 with rfl | rfl <;> rcases q2 with rfl | rfl
             · exact h12 rfl
             · exact bi_no_ht htm hfm hab haU hl hh
             · exact bi_no_ht htm hfm hab.symm hbU (by rw [zb9]; exact hl) (by rw [Finset.insert_comm]; exact hh)
             · exact h12 rfl
           · simp only [q1, q2, ↓reduceIte] at hht' ⊢
             simp only [Finset.mem_insert] at h2
             have h2U : c2 ∈ U := by rcases h2 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q2, absurd (Or.inr rfl) q2, h]
             exact hc (op d a b) (by simp) c2 (by simp [h2U]) (fun e => hf (e ▸ h2U)) hht'
         · by_cases q2 : c2 = a ∨ c2 = b
           · simp only [q1, q2, ↓reduceIte] at hht' ⊢
             simp only [Finset.mem_insert] at h1
             have h1U : c1 ∈ U := by rcases h1 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q1, absurd (Or.inr rfl) q1, h]
             exact hc c1 (by simp [h1U]) (op d a b) (by simp) (fun e => hf (e.symm ▸ h1U)) hht'
           · simp only [q1, q2, ↓reduceIte] at hht' ⊢
             simp only [Finset.mem_insert] at h1 h2
             have h1U : c1 ∈ U := by rcases h1 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q1, absurd (Or.inr rfl) q1, h]
             have h2U : c2 ∈ U := by rcases h2 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q2, absurd (Or.inr rfl) q2, h]
             exact hc c1 (by simp [h1U]) c2 (by simp [h2U]) h12 hht'
def Dom (tm fm u o : ℕ) : Prop :=
 (∀ t, tm.testBit t = true → o.testBit t = true → u.testBit t = true) ∧
 (∀ f, fm.testBit f = true → o.testBit f = false → u.testBit f = false)
lemma Dom.refl (tm fm x : ℕ) : Dom tm fm x x := ⟨fun _ _ h => h, fun _ _ h => h⟩
lemma Dom.op {tm fm a a' b b' : ℕ} (d : Bool) (ha : Dom tm fm a' a) (hb : Dom tm fm b' b) :
   Dom tm fm (op d a' b') (op d a b) := by
 constructor
 · intro t ht h
   rw [zem] at h ⊢
   cases d
   · simp only [Bool.cond_false, Bool.and_eq_true] at h ⊢
     exact ⟨ha.1 t ht h.1, hb.1 t ht h.2⟩
   · simp only [Bool.cond_true, Bool.or_eq_true] at h ⊢
     exact h.imp (ha.1 t ht) (hb.1 t ht)
 · intro f hf h
   rw [zem] at h ⊢
   cases d
   · simp only [Bool.cond_false, Bool.and_eq_false_iff] at h ⊢
     exact h.imp (ha.2 f hf) (hb.2 f hf)
   · simp only [Bool.cond_true, Bool.or_eq_false_iff] at h ⊢
     exact ⟨ha.2 f hf h.1, hb.2 f hf h.2⟩
lemma dom_tm_eq {mz tm fm y : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
   (hy : y &&& mz = y) (hd : Dom tm fm y tm) : y = tm := by
 apply Nat.eq_of_testBit_eq; intro i
 have hymz : y.testBit i = true → mz.testBit i = true := fun h => by
   rw [← hy, Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
 have htm_mz : tm.testBit i = true → mz.testBit i = true := fun h => by
   rw [htm, Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
 cases ht : tm.testBit i with
 | true => exact hd.1 i ht ht
 | false =>
   cases hmz : mz.testBit i with
   | false =>
     cases hyi : y.testBit i with
     | false => rfl
     | true => exact absurd (hymz hyi) (by simp [hmz])
   | true =>
     have hf : fm.testBit i = true := by rw [hfm, Nat.testBit_xor, hmz, ht]; rfl
     exact hd.2 i hf ht
lemma Sol.dom_replace {mz tm fm q : ℕ} {V : Set ℕ}
   (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
   (h : Sol Z0 mz tm q V) :
   ∀ {W : Set ℕ}, (∀ x ∈ V, ∃ y ∈ W, Dom tm fm y x) → (∀ y ∈ W, y &&& mz = y) → Sol Z0 mz tm q W := by
 induction h with
 | done ht =>
   intro W hdom hsub
   obtain ⟨y, hyW, hyd⟩ := hdom tm ht
   rw [dom_tm_eq htm hfm (hsub y hyW) hyd] at hyW
   exact .done hyW
 | @bi q V d a b ha hb _ _ ih =>
   intro W hdom hsub
   obtain ⟨a', ha'W, ha'd⟩ := hdom a ha
   obtain ⟨b', hb'W, hb'd⟩ := hdom b hb
   refine .bi (d := d) ha'W hb'W (al0 _ _ _) (ih ?_ ?_)
   · intro x hx
     rcases Set.mem_insert_iff.1 hx with rfl | hxV
     · exact ⟨op d a' b', Set.mem_insert _ _, Dom.op d ha'd hb'd⟩
     · obtain ⟨y, hyW, hyd⟩ := hdom x hxV
       exact ⟨y, Set.mem_insert_of_mem _ hyW, hyd⟩
   · intro y hy
     rcases Set.mem_insert_iff.1 hy with rfl | hyW
     · rw [zbz, hsub a' ha'W, hsub b' hb'W]
     · exact hsub y hyW
lemma Bi.no_dom {mz tm fm a b k : ℕ} {d : Bool} {S S' : Finset ℕ}
   (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
   (hSsub : ∀ x ∈ S, x &&& mz = x)
   (h : Bi R d a b S S') (hl : Live R mz tm k S')
   (hm : ∀ q < k + 1, ¬ Sol Z0 mz tm q (C mz S))
   {u : ℕ} (hu : u ∈ C mz S) (hdom : Dom tm fm u (op d a b)) : False := by
 refine hm k (by omega) (hl.sol.dom_replace htm hfm (W := C mz S) ?_ ?_)
 · intro x hx
   have hsub := h.sub.2.2 hx
   rw [Finset.mem_insert] at hsub
   rcases hsub with rfl | hxS
   · exact ⟨u, hu, hdom⟩
   · exact ⟨x, zbp _ _ (by simpa using hxS), Dom.refl tm fm x⟩
 · intro y hy
   rcases hy with hyS | (rfl | rfl)
   · exact hSsub y (by simpa using hyS)
   · simp
   · rw [Nat.and_self]
def zdl (P : ℕ → ℕ → Prop) : Prop := ∀ t f t' f' : ℕ, P t f → P t' f' → P t f'
lemma ze4 (x : ℕ) : zdl (Sep x) := fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩
def KS (tm fm : ℕ) (D : Finset ℕ) (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ)
   (Pi : ℕ → ℕ → ℕ → Prop) : Prop :=
 (∀ t i, TF tm fm t i → f t i ∈ D ∧ env (f t i) t i) ∧
 (∀ x ∈ D, zdl (env x)) ∧
 (∀ x ∈ D, ∀ t i, env x t i → Sep x t i) ∧
 (∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ t i, env x t i → env y t i → False) ∧
 (∀ x ∈ D, 1 ≤ c x → ∀ t i, env x t i → Pi (c x) t i) ∧
 (∀ n, zdl (Pi n)) ∧
 (∀ n t i, 1 ≤ n → Pi n t i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Sep y t i) ∧
 (∀ x ∈ D, c x ≤ j)
lemma KS.own {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) :
   ∀ t i, TF tm fm t i → f t i ∈ D ∧ env (f t i) t i := h.1
lemma KS.envR {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) : ∀ x ∈ D, zdl (env x) := h.2.1
lemma KS.envP {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) : ∀ x ∈ D, ∀ t i, env x t i → Sep x t i := h.2.2.1
lemma KS.s1 {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) :
   ∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ t i, env x t i → env y t i → False := h.2.2.2.1
lemma KS.s2 {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) :
   ∀ x ∈ D, 1 ≤ c x → ∀ t i, env x t i → Pi (c x) t i := h.2.2.2.2.1
lemma KS.piR {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) : ∀ n, zdl (Pi n) := h.2.2.2.2.2.1
lemma KS.s3 {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) :
   ∀ n t i, 1 ≤ n → Pi n t i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Sep y t i := h.2.2.2.2.2.2.1
lemma KS.lab {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) : ∀ x ∈ D, c x ≤ j := h.2.2.2.2.2.2.2
lemma KS.uq_env {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) {x t i : ℕ}
   (htf : TF tm fm t i) (hu : Uq D x t i) : env x t i := by
 obtain ⟨hfD, hfe⟩ := h.own t i htf
 have hsep := h.envP _ hfD t i hfe
 have heq : f t i = x := by
   by_contra hne
   exact hu.2 _ hfD hne hsep
 rwa [heq] at hfe
lemma KS.ht_ne {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) {a b : ℕ}
   (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (hh : Ht tm fm D a b) : c a ≠ c b := by
 intro hceq
 obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨i, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
 have ea := h.envR a ha t f1 t1 i (h.uq_env tf1 u1) (h.uq_env tf3 u3)
 have eb := h.envR b hb t f2 t2 i (h.uq_env tf2 u2) (h.uq_env tf4 u4)
 exact h.s1 a ha b hb hab hceq t i ea eb
lemma ks_stop {tg tm fm : ℕ}
   (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
   (hfm : ∀ i, fm.testBit i = true → tg.testBit i = false) :
   KS tm fm {tg} 0 (fun _ _ => tg) (fun _ t i => Sep tg t i) (fun _ => 0) (fun _ _ _ => False) := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro t i htf; exact ⟨by simp, htm t htf.1, hfm i htf.2⟩
 · intro x _; exact ze4 tg
 · intro x hx t i h; rw [Finset.mem_singleton.1 hx]; exact h
 · intro x hx y hy hxy; exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hxy
 · intro x _ h; simp at h
 · intro n t i t' i' h; exact h.elim
 · intro n t i _ h; exact h.elim
 · intro x _; exact le_rfl
def zcu (c : ℕ → ℕ) (x y : ℕ) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1
lemma zae (c : ℕ → ℕ) (x : ℕ) : zcu c x x = 1 := by
 unfold zcu; exact ite_eq_left rfl
lemma zao (c : ℕ → ℕ) (x y : ℕ) (h : y ≠ x) :
   (c y = 0 ∧ zcu c x y = 0) ∨ (1 ≤ c y ∧ zcu c x y = c y + 1) := by
 unfold zcu; rw [ite_eq_right h]
 by_cases h0 : c y = 0
 · rw [ite_eq_left h0]; exact Or.inl ⟨h0, rfl⟩
 · rw [ite_eq_right h0]; exact Or.inr ⟨by omega, rfl⟩
lemma KS.promote {tm fm : ℕ} {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D j f env c Pi) (x : ℕ) (hxD : x ∈ D) :
   KS tm fm D (j + 1) f (fun y t i => (y = x ∧ Sep x t i) ∨ (y ≠ x ∧ env y t i)) (zcu c x)
     (fun n t i => (n = 1 ∧ Sep x t i) ∨ (2 ≤ n ∧ Pi (n - 1) t i)) := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro t i htf
   obtain ⟨h1, h2⟩ := h.own t i htf
   refine ⟨h1, ?_⟩
   by_cases hx : f t i = x
   · exact Or.inl ⟨hx, hx ▸ h.envP _ h1 t i h2⟩
   · exact Or.inr ⟨hx, h2⟩
 · intro y hy t i t' i' h1 h2
   rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
   · exact Or.inl ⟨hx, ze4 x t i t' i' h1 h2⟩
   · exact absurd hx hx'
   · exact absurd hx' hx
   · exact Or.inr ⟨hx, h.envR y hy t i t' i' h1 h2⟩
 · intro y hy t i h1
   rcases h1 with ⟨hx, h1⟩ | ⟨_, h1⟩
   · rw [hx]; exact h1
   · exact h.envP y hy t i h1
 · intro y hy z hz hyz hc t i h1 h2
   by_cases hyx : y = x
   · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
     rw [hyx, zae] at hc
     rcases zao c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
   · by_cases hzx : z = x
     · rw [hzx, zae] at hc
       rcases zao c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
     · have hcc : c y = c z := by
         rcases zao c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
           rcases zao c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
       rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
       · exact hyx hx
       · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
         · exact hzx hx
         · exact h.s1 y hy z hz hyz hcc t i h1 h2
 · intro y hy hc t i h1
   rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
   · rw [hx, zae]; exact Or.inl ⟨rfl, h1⟩
   · rcases zao c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
     · omega
     · rw [h3]; refine Or.inr ⟨by omega, ?_⟩; rw [Nat.add_sub_cancel]; exact h.s2 y hy h4 t i h1
 · intro n t i t' i' h1 h2
   rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
   · exact Or.inl ⟨hn, ze4 x t i t' i' h1 h2⟩
   · omega
   · omega
   · exact Or.inr ⟨hn, h.piR _ t i t' i' h1 h2⟩
 · intro n t i hn h1
   rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
   · exact ⟨x, hxD, by rw [zae], by rw [zae]; omega, h1⟩
   · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) t i (by omega) h1
     by_cases hyx : y = x
     · exact ⟨y, hy, by rw [hyx, zae], by rw [hyx, zae]; omega, h5⟩
     · rcases zao c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
       · omega
       · exact ⟨y, hy, by omega, by omega, h5⟩
 · intro y hy
   have := h.lab y hy
   by_cases hyx : y = x
   · rw [hyx, zae]; omega
   · rcases zao c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
def Prom (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) : Prop :=
 (∀ t i, Sep x t i → env x t i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)
lemma zcl (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) :
   Prom (fun y t i => (y = x ∧ Sep x t i) ∨ (y ≠ x ∧ env y t i)) (zcu c x) w x :=
 ⟨fun _ _ h => Or.inl ⟨rfl, h⟩, by rw [zae], fun h => by rw [zae]; exact h⟩
lemma prom_other (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x y : ℕ) (hyx : y ≠ x) (hwx : w ≠ x)
   (h : Prom env c w y) :
   Prom (fun y t i => (y = x ∧ Sep x t i) ∨ (y ≠ x ∧ env y t i)) (zcu c x) w y := by
 obtain ⟨h1, h2, h3⟩ := h
 refine ⟨fun t i hp => Or.inr ⟨hyx, h1 t i hp⟩, ?_, ?_⟩
 · rcases zao c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
 · intro hw
   rcases zao c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
     rcases zao c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega
lemma ks_prom {tm fm : ℕ} {D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (hK : KS tm fm D' j f env c Pi) (u v w : ℕ) (_huw : u ≠ w) (hvw : v ≠ w)
   (huv : u ≠ v) (ka kb : Bool) (hua : u ∈ D' ↔ ka = true) (hvb : v ∈ D' ↔ kb = true) :
   ∃ (j2 : ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ) (Pi2 : ℕ → ℕ → ℕ → Prop),
     KS tm fm D' j2 f env2 c2 Pi2 ∧ j2 = j + ((bif ka then 1 else 0) + (bif kb then 1 else 0)) ∧
     (u ∈ D' → Prom env2 c2 w u) ∧ (v ∈ D' → Prom env2 c2 w v) := by
 cases ka <;> cases kb
 · exact ⟨j, env, c, Pi, hK, rfl, fun h => Bool.noConfusion (hua.1 h), fun h => Bool.noConfusion (hvb.1 h)⟩
 · exact ⟨_, _, _, _, hK.promote v (hvb.2 rfl), rfl, fun h => Bool.noConfusion (hua.1 h), fun _ => zcl env c w v⟩
 · exact ⟨_, _, _, _, hK.promote u (hua.2 rfl), rfl, fun _ => zcl env c w u, fun h => Bool.noConfusion (hvb.1 h)⟩
 · exact ⟨_, _, _, _, (hK.promote u (hua.2 rfl)).promote v (hvb.2 rfl), rfl,
     fun _ => prom_other _ _ w v u huv (Ne.symm hvw) (zcl env c w u), fun _ => zcl _ _ w v⟩
lemma KS.step {tm fm : ℕ} {D D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
   {Pi : ℕ → ℕ → ℕ → Prop} (h : KS tm fm D' j f env c Pi) (u v w : ℕ) (hu : u ∈ D) (hv : v ∈ D)
   (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D') (hD' : ∀ x ∈ D', x ≠ w → x ∈ D)
   (cc : ℕ → ℕ → Bool)
   (hcu : ∀ t i, Sep w t i → cc t i = true → Sep u t i)
   (hcv : ∀ t i, Sep w t i → cc t i = false → Sep v t i)
   (hcr : ∀ (b : Bool) (t i t' i' : ℕ), cc t i = b → cc t' i' = b → cc t i' = b)
   (hku : u ∈ D' → Prom env c w u) (hkv : v ∈ D' → Prom env c w v) :
   ∃ (f2 : ℕ → ℕ → ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ), KS tm fm D j f2 env2 c2 Pi := by
 classical
 have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => ite_eq_left hx
 have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => ite_eq_right hx
 refine ⟨fun t i => if f t i = w then (bif cc t i then u else v) else f t i,
   fun x t i => (x ∈ D' ∧ env x t i) ∨
     (x ∉ D' ∧ env w t i ∧ ((x = u ∧ cc t i = true) ∨ (x = v ∧ cc t i = false))),
   fun x => if x ∈ D' then c x else c w, ?_⟩
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro t i htf
   obtain ⟨h1, h2⟩ := h.own t i htf
   dsimp only
   by_cases hfw : f t i = w
   · rw [ite_eq_left hfw]
     rw [hfw] at h2
     have hpw := h.envP w hw t i h2
     cases hcc : cc t i
     · simp only [Bool.cond_false]
       refine ⟨hv, ?_⟩
       by_cases hvD : v ∈ D'
       · exact Or.inl ⟨hvD, (hkv hvD).1 t i (hcv t i hpw hcc)⟩
       · exact Or.inr ⟨hvD, h2, Or.inr ⟨trivial, trivial⟩⟩
     · simp only [Bool.cond_true]
       refine ⟨hu, ?_⟩
       by_cases huD : u ∈ D'
       · exact Or.inl ⟨huD, (hku huD).1 t i (hcu t i hpw hcc)⟩
       · exact Or.inr ⟨huD, h2, Or.inl ⟨trivial, trivial⟩⟩
   · rw [ite_eq_right hfw]
     exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
 · intro x _ t i t' i' h1 h2
   rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
   · exact Or.inl ⟨hx, h.envR x hx t i t' i' h1 h2⟩
   · exact absurd hx hx'
   · exact absurd hx' hx
   · refine Or.inr ⟨hx, h.envR w hw t i t' i' h1 h2, ?_⟩
     rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
     · exact Or.inl ⟨hxu, hcr true t i t' i' hc1 hc2⟩
     · exact absurd (hxu.symm.trans hxv') huv
     · exact absurd (hxu'.symm.trans hxv) huv
     · exact Or.inr ⟨hxv, hcr false t i t' i' hc1 hc2⟩
 · intro x _ t i h1
   rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
   · exact h.envP x hx t i h1
   · have hpw := h.envP w hw t i h1
     rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
     · rw [hxu]; exact hcu t i hpw hc1
     · rw [hxv]; exact hcv t i hpw hc1
 · intro x hx y hy hxy hc t i h1 h2
   have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
   have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
   have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
   rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
   · rw [hc2a x hx', hc2a y hy'] at hc'; exact h.s1 x hx' y hy' hxy hc' t i h1 h2
   · rw [hc2a x hx', hc2b y hy'] at hc'; exact h.s1 x hx' w hw hxw hc' t i h1 h2
   · rw [hc2b x hx', hc2a y hy'] at hc'; exact h.s1 w hw y hy' (Ne.symm hyw) hc' t i h1 h2
   · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
     · exact hxy (hxu.trans hyu.symm)
     · rw [hc1] at hc2; exact Bool.noConfusion hc2
     · rw [hc1] at hc2; exact Bool.noConfusion hc2
     · exact hxy (hxv.trans hyv.symm)
 · intro x _ hc t i h1
   have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
   dsimp only
   rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
   · rw [hc2a x hx'] at hc' ⊢; exact h.s2 x hx' hc' t i h1
   · rw [hc2b x hx'] at hc' ⊢; exact h.s2 w hw hc' t i h1
 · exact h.piR
 · intro n t i hn h1
   obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n t i hn h1
   dsimp only
   by_cases hyw : y = w
   · rw [hyw] at h3 h4 h5
     cases hcc : cc t i
     · refine ⟨v, hv, ?_, ?_, hcv t i h5 hcc⟩
       · by_cases hvD : v ∈ D'
         · rw [hc2a v hvD]; exact (hkv hvD).2.1
         · rw [hc2b v hvD]; exact h3
       · by_cases hvD : v ∈ D'
         · rw [hc2a v hvD]; exact le_trans ((hkv hvD).2.2 h3) h4
         · rw [hc2b v hvD]; exact h4
     · refine ⟨u, hu, ?_, ?_, hcu t i h5 hcc⟩
       · by_cases huD : u ∈ D'
         · rw [hc2a u huD]; exact (hku huD).2.1
         · rw [hc2b u huD]; exact h3
       · by_cases huD : u ∈ D'
         · rw [hc2a u huD]; exact le_trans ((hku huD).2.2 h3) h4
         · rw [hc2b u huD]; exact h4
   · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
 · intro x _
   dsimp only
   by_cases hx' : x ∈ D'
   · rw [hc2a x hx']; exact h.lab x hx'
   · rw [hc2b x hx']; exact h.lab w hw
lemma Min.ks {m tg tm fm k : ℕ} {S : Finset ℕ}
   (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
   (hfm : ∀ i, fm.testBit i = true → tg.testBit i = false)
   (hl : Live R m tg k S) (hm : ∀ q < k, ¬ Sol Z0 m tg q (C m (S : Set ℕ))) :
   ∃ (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ → Prop),
     KS tm fm S j f env c Pi ∧ j + S.card = k + 1 := by
 classical
 induction hl with
 | stop => exact ⟨0, _, _, _, _, ks_stop htm hfm, by simp⟩
 | @bi k d a b U hab hal hl ih =>
   have hb_bi : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
   obtain ⟨j, f, env, c, Pi, hK, hj⟩ := ih (hb_bi.min hl hm).2
   have hwS : op d a b ∉ insert a (insert b U) := fun h => hb_bi.fresh hl hm (zbp _ _ (by simpa using h))
   have hwU : op d a b ∉ U := fun h => hwS (by simp [h])
   have hwa : a ≠ op d a b := fun e => hwS (by rw [← e]; simp)
   have hwb : b ≠ op d a b := fun e => hwS (by rw [← e]; simp)
   rw [Finset.card_insert_of_notMem hwU] at hj
   set ka := decide (a ∈ U)
   set kb := decide (b ∈ U)
   have hua : a ∈ insert (op d a b) U ↔ ka = true := by
     simp only [Finset.mem_insert, hwa, false_or, ka, decide_eq_true_eq]
   have hvb : b ∈ insert (op d a b) U ↔ kb = true := by
     simp only [Finset.mem_insert, hwb, false_or, kb, decide_eq_true_eq]
   obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpu, hpv⟩ :=
     ks_prom hK a b (op d a b) hwa hwb hab ka kb hua hvb
   have hD' : ∀ x ∈ insert (op d a b) U, x ≠ op d a b → x ∈ insert a (insert b U) := fun x hx hne => by
     rcases Finset.mem_insert.1 hx with h | h
     · exact absurd h hne
     · simp [h]
   have hfin : ∃ (f2 : ℕ → ℕ → ℕ) (env3 : ℕ → ℕ → ℕ → Prop) (c3 : ℕ → ℕ),
       KS tm fm (insert a (insert b U)) j2 f2 env3 c3 Pi2 := by
     cases d
     · refine hK2.step a b (op false a b) (by simp) (by simp) hab hwS (Finset.mem_insert_self _ _) hD'
         (fun _ i => !(a.testBit i)) ?_ ?_ (fun _ _ _ _ _ _ h2 => h2) hpu hpv
       · intro t i hsep hcc
         simp only [op, Sep, Bool.cond_false, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hsep
         exact ⟨hsep.1.1, by cases h : a.testBit i <;> simp_all⟩
       · intro t i hsep hcc
         simp only [op, Sep, Bool.cond_false, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hsep
         have ha1 : a.testBit i = true := by cases h : a.testBit i <;> simp_all
         exact ⟨hsep.1.2, hsep.2.resolve_left (by simp [ha1])⟩
     · refine hK2.step a b (op true a b) (by simp) (by simp) hab hwS (Finset.mem_insert_self _ _) hD'
         (fun t _ => a.testBit t) ?_ ?_ (fun _ _ _ _ _ h1 _ => h1) hpu hpv
       · intro t i hsep hcc
         simp only [op, Sep, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hsep
         exact ⟨hcc, hsep.2.1⟩
       · intro t i hsep hcc
         simp only [op, Sep, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hsep
         exact ⟨hsep.1.resolve_left (by simp [hcc]), hsep.2.2⟩
   obtain ⟨f2, env3, c3, hK3⟩ := hfin
   refine ⟨j2, f2, env3, c3, Pi2, hK3, ?_⟩
   by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
   · have hka : ka = true := by simp [ka, haU]
     have hkb : kb = true := by simp [kb, hbU]
     have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
     rw [eS]; rw [hka, hkb] at hj2; simp at hj2; omega
   · have hka : ka = true := by simp [ka, haU]
     have hkb : kb = false := by simp [kb, hbU]
     have eS : insert a (insert b U) = insert b U := by rw [Finset.insert_comm, Finset.insert_eq_of_mem haU]
     rw [eS, Finset.card_insert_of_notMem hbU]; rw [hka, hkb] at hj2; simp at hj2; omega
   · have hka : ka = false := by simp [ka, haU]
     have hkb : kb = true := by simp [kb, hbU]
     have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hbU]
     rw [eS, Finset.card_insert_of_notMem haU]; rw [hka, hkb] at hj2; simp at hj2; omega
   · have hka : ka = false := by simp [ka, haU]
     have hkb : kb = false := by simp [kb, hbU]
     have ha' : a ∉ insert b U := by simp [hab, haU]
     rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hbU]; rw [hka, hkb] at hj2; simp at hj2; omega
inductive LiveG (R : ℕ → ℕ) (m tg : ℕ) : ℕ → Finset ℕ → Finset ℕ → Prop
 | stop : LiveG R m tg 0 {tg} ∅
 | bi {k : ℕ} {d : Bool} {a b : ℕ} {U G : Finset ℕ} : a ≠ b →
     LiveG R m tg k (insert (op d a b) U) G →
     LiveG R m tg (k + 1) (insert a (insert b U))
       (if R a ≠ 0 ∧ R b ≠ 0 then insert (gkey (R a) (R b) d) G else G)
lemma Live.toG {m tg k : ℕ} {S : Finset ℕ} (h : Live Z0 m tg k S) : ∃ G, LiveG R m tg k S G := by
 induction h with
 | stop => exact ⟨∅, .stop⟩
 | bi hab _ _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨_, .bi hab hG⟩
lemma LiveG.toZ0 {m tg k : ℕ} {S G : Finset ℕ} (h : LiveG R m tg k S G) : Live Z0 m tg k S := by
 induction h with
 | stop => exact .stop
 | bi hab _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveG.toR {m tg k : ℕ} {S G : Finset ℕ} (h : LiveG R m tg k S G) (h0 : G = ∅) : Live R m tg k S := by
 induction h with
 | stop => exact .stop
 | @bi k d a b U G' hab hl ih =>
   by_cases hW : R a ≠ 0 ∧ R b ≠ 0
   · rw [ite_eq_left hW] at h0; exact absurd h0 (Finset.insert_ne_empty _ _)
   · rw [ite_eq_right hW] at h0
     have har : Al R d a b := by by_contra hc; simp only [Al, not_or] at hc; exact hW hc
     exact .bi hab har (ih h0)
lemma LiveG.toLiveL {lb m tg k : ℕ} {S G : Finset ℕ} (h : LiveG R m tg k S G) (hlb : ∀ g ∈ G, lb ≤ g) :
   LiveL R lb m tg k S := by
 induction h with
 | stop => exact .stop
 | @bi k d a b U G' hab hl ih =>
   by_cases hW : R a ≠ 0 ∧ R b ≠ 0
   · rw [ite_eq_left hW] at hlb
     refine .bi hab (Or.inr (Or.inr (hlb _ (by simp)))) (ih fun g hg => hlb g (by simp [hg]))
   · rw [ite_eq_right hW] at hlb
     have har : R a = 0 ∨ R b = 0 := by by_contra hc; push Not at hc; exact hW hc
     exact .bi hab (har.imp id Or.inl) (ih hlb)
lemma LiveG.mem_lt {m tg k : ℕ} {S G : Finset ℕ} (hRle : ∀ x, R x ≤ 15) (h : LiveG R m tg k S G) :
   ∀ g ∈ G, g < 512 := by
 induction h with
 | stop => simp
 | @bi k d a b U G' hab hl ih =>
   intro g hg
   by_cases hW : R a ≠ 0 ∧ R b ≠ 0
   · rw [ite_eq_left hW, Finset.mem_insert] at hg
     rcases hg with rfl | hg
     · unfold gkey; have := hRle a; have := hRle b; cases d <;> cases Nat.ble (R a) (R b) <;> simp <;> omega
     · exact ih g hg
   · rw [ite_eq_right hW] at hg; exact ih g hg
lemma zcd {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 15) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
   {m tg k : ℕ} {S G : Finset ℕ} (hl : LiveG R m tg k S G)
   (hm : ∀ q < k, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
   (hG : G.Nonempty) :
   ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ gkey (R a) (R b) d = G.min' hG ∧
     Bi Z0 d a b S S1 ∧ LiveG R m tg k0 S1 (G.erase (G.min' hG)) := by
 classical
 induction hl with
 | stop => simp at hG
 | @bi k d0 a b U G' hab hl ih =>
   set Q : Set ℕ := {x | R x ≠ 0} with hQ
   have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
     intro hg; apply hm k (by omega)
     refine hl.toZ0.sol.mono le_rfl fun x hx => ?_
     simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
     rcases hx with rfl | hx; exact hg; exact Or.inl (Or.inr (by simp [hx]))
   have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
   have hfR : R (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
   have hm' : ∀ q < k, ¬ Sol Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
     intro q hq hs
     refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
     rintro x ((hx | hx) | hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
       rcases hx with rfl | hx; exact Or.inl rfl; exact Or.inr (Or.inl (Or.inr (by simp [hx])))
     · exact Or.inr (Or.inr hx)
   have swap_xy : ∀ {k0 : ℕ} {d : Bool} {x y : ℕ} {V G1 : Finset ℕ},
       k = k0 + 1 → R x ≠ 0 → R y ≠ 0 → x ≠ y →
       insert (op d0 a b) U = insert x (insert y V) →
       LiveG R m tg k0 (insert (op d x y) V) G1 →
       ∃ S1', Bi Z0 d x y (insert a (insert b U)) S1' ∧
         LiveG R m tg (k0 + 1) S1' (if R a ≠ 0 ∧ R b ≠ 0 then insert (gkey (R a) (R b) d0) G1 else G1) := by
     intro k0 d x y V G1 _ hx hy hxy e1 hl1
     set o := op d0 a b with ho
     have nx : x ≠ o := fun e => hx (e ▸ hfR)
     have ny : y ≠ o := fun e => hy (e ▸ hfR)
     have hmV : o ∈ V := by
       have : o ∈ insert x (insert y V) := by rw [← e1]; simp
       simp at this; rcases this with h | h | h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
     have eU : U = insert x (insert y (V.erase o)) := by
       ext z; by_cases hz : z = o
       · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
       · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
         simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
         exact this
     refine ⟨insert a (insert b (insert (op d x y) (V.erase o))),
       ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, al0 _ _ _⟩, ?_⟩
     · rw [eU]; ext z; simp only [Finset.mem_insert]
       constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
     · ext z; simp only [Finset.mem_insert]
       constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
     · refine .bi hab ?_
       have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
         rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
       rw [this]; exact hl1
   by_cases hW : R a ≠ 0 ∧ R b ≠ 0
   · simp only [ite_eq_left hW] at hG ⊢
     set g0 := gkey (R a) (R b) d0
     by_cases hGe : G' = ∅
     · subst hGe
       have hmin : ({g0} : Finset ℕ).min' hG = g0 := Finset.min'_singleton g0
       refine ⟨k, d0, a, b, insert (op d0 a b) U, rfl, hW.1, hW.2, hmin.symm, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, ?_⟩
       have her : ({g0} : Finset ℕ).erase (({g0} : Finset ℕ).min' hG) = ∅ := by rw [hmin]; simp
       change LiveG R m tg k (insert (op d0 a b) U) (({g0} : Finset ℕ).erase (({g0} : Finset ℕ).min' hG))
       rw [her]; exact hl
     · have hG' : G'.Nonempty := Finset.nonempty_iff_ne_empty.2 hGe
       set g' := G'.min' hG'
       rcases Nat.lt_trichotomy g0 g' with hlt | heq | hgt
       · have hmin : (insert g0 G').min' hG = g0 := by
           apply le_antisymm
           · exact Finset.min'_le _ _ (by simp)
           · exact Finset.le_min' _ _ _ fun z hz => by
               rcases Finset.mem_insert.1 hz with rfl | hz
               · exact le_rfl
               · exact le_trans (le_of_lt hlt) (Finset.min'_le _ _ hz)
         have hnot : g0 ∉ G' := fun hm => by have := Finset.min'_le G' g0 hm; omega
         refine ⟨k, d0, a, b, insert (op d0 a b) U, rfl, hW.1, hW.2, hmin.symm, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, ?_⟩
         rw [hmin, Finset.erase_insert hnot]; exact hl
       · exfalso
         obtain ⟨k0, d, x, y, S1, rfl, hx, hy, hgx, ⟨hxy, V, e1, rfl, _⟩, hl1⟩ := ih hm' hG'
         obtain ⟨rfl, ⟨e1', e2'⟩ | ⟨e1', e2'⟩⟩ := gkey_inj (hRle a) (hRle b) (hRle x) (hRle y) (heq.trans hgx.symm)
         · have e1a : a = x := hRinj a x hW.1 e1'
           have e2b : b = y := hRinj b y hW.2 e2'
           subst e1a e2b
           refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
           simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
           rcases hz with rfl | hz
           · exact Or.inl (Or.inr (by simp))
           · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
             rw [← e1] at this; exact Or.inl (Or.inr this)
         · have e1a : a = y := hRinj a y hW.1 e1'
           have e2b : b = x := hRinj b x hW.2 e2'
           subst e1a e2b
           rw [zb9 d0 b a] at hl1
           refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
           simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
           rcases hz with rfl | hz
           · exact Or.inl (Or.inr (by simp))
           · have : z ∈ insert b (insert a V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
             rw [← e1] at this; exact Or.inl (Or.inr this)
       · have hmin : (insert g0 G').min' hG = g' := by
           apply le_antisymm
           · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem _ _))
           · exact Finset.le_min' _ _ _ fun z hz => by
               rcases Finset.mem_insert.1 hz with rfl | hz
               · exact le_of_lt hgt
               · exact Finset.min'_le _ _ hz
         obtain ⟨k0, d, x, y, S1, hk, hx, hy, hgx, ⟨hxy, V, e1, rfl, _⟩, hl1⟩ := ih hm' hG'
         obtain ⟨S1', hbi', hl'⟩ := swap_xy hk hx hy hxy e1 hl1
         rw [ite_eq_left hW] at hl'
         have her : (insert g0 G').erase ((insert g0 G').min' hG) = insert g0 (G'.erase g') := by
           rw [hmin, Finset.erase_insert_of_ne (ne_of_gt hgt)]
         refine ⟨k0 + 1, d, x, y, S1', by omega, hx, hy, hgx.trans hmin.symm, hbi', her ▸ hl'⟩
   · simp only [ite_eq_right hW] at hG ⊢
     obtain ⟨k0, d, x, y, S1, hk, hx, hy, hgx, ⟨hxy, V, e1, rfl, _⟩, hl1⟩ := ih hm' hG
     obtain ⟨S1', hbi', hl'⟩ := swap_xy hk hx hy hxy e1 hl1
     rw [ite_eq_right hW] at hl'
     exact ⟨k0 + 1, d, x, y, S1', by omega, hx, hy, hgx, hbi', hl'⟩
end CoreTheory
section Packed
def pk : ℕ → (ℕ → ℕ) → ℕ
 | 0, _ => 0
 | n + 1, f => (pk n (fun j => f (j + 1))) * 64 + f 0
lemma zbs {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g := by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
   simp only [pk, h 0 (Nat.zero_lt_succ n)]
   congr 2; exact ih fun j hj => h (j + 1) (Nat.succ_lt_succ hj)
lemma pk_add {n : ℕ} {f g : ℕ → ℕ} : pk n f + pk n g = pk n (fun j => f j + g j) := by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
   simp only [pk]
   rw [← ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1))]
   omega
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) :
   pk n f - pk n g = pk n (fun j => f j - g j) := by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
   have h0 := h 0 (Nat.zero_lt_succ n)
   have h1 := ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1)) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))
   have hle : pk n (fun j => g (j + 1)) ≤ pk n (fun j => f (j + 1)) := by
     have := pk_add (n := n) (f := fun j => g (j + 1)) (g := fun j => f (j + 1) - g (j + 1))
     have heq : pk n (fun j => g (j + 1) + (f (j + 1) - g (j + 1))) = pk n (fun j => f (j + 1)) :=
       zbs fun j hj => by have := h (j + 1) (Nat.succ_lt_succ hj); omega
     omega
   simp only [pk]; omega
lemma ze2 (q r i : ℕ) (hr : r < 64) :
   (q * 64 + r).testBit i = if i < 6 then r.testBit i else q.testBit (i - 6) := by
 by_cases hi : i < 6
 · rw [ite_eq_left hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
   have h1 : 2 ^ i * (2 * 2 ^ (5 - i)) = 64 := by
     have : i + (5 - i) = 5 := by omega
     calc 2 ^ i * (2 * 2 ^ (5 - i)) = 2 * (2 ^ i * 2 ^ (5 - i)) := by ring
     _ = 2 * 2 ^ (i + (5 - i)) := by rw [← Nat.pow_add]
     _ = 2 * 2 ^ 5 := by rw [this]
     _ = 64 := by decide
   have hdiv : (q * 64 + r) / 2 ^ i = 2 * (q * 2 ^ (5 - i)) + r / 2 ^ i := by
     rw [show q * 64 = 2 ^ i * (2 * (q * 2 ^ (5 - i))) by rw [← h1]; ring]
     exact Nat.mul_add_div (Nat.two_pow_pos i) _ _
   rw [hdiv, Nat.mul_add_mod]
 · rw [ite_eq_right hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
   have hpow : 2 ^ i = 64 * 2 ^ (i - 6) := by
     rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← Nat.pow_add, show 6 + (i - 6) = i by omega]
   rw [hpow, ← Nat.div_div_eq_div_mul]
   have hdiv : (q * 64 + r) / 64 = q := by
     rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
   rw [hdiv]
lemma zac {n : ℕ} {f : ℕ → ℕ} (hb : ∀ j < n, f j < 64) (i : ℕ) :
   (pk n f).testBit i = if i / 6 < n then (f (i / 6)).testBit (i % 6) else false := by
 induction n generalizing f i with
 | zero => simp [pk]
 | succ n ih =>
   have h0 := hb 0 (Nat.zero_lt_succ n)
   simp only [pk]
   rw [ze2 _ _ _ h0]
   by_cases hi : i < 6
   · have hd0 : i / 6 = 0 := Nat.div_eq_of_lt hi
     have hm0 : i % 6 = i := Nat.mod_eq_of_lt hi
     simp [hi, hd0, hm0]
   · rw [ite_eq_right hi, ih (fun j hj => hb (j + 1) (Nat.succ_lt_succ hj)) (i - 6)]
     have hd1 : i / 6 = (i - 6) / 6 + 1 := by omega
     have hm1 : i % 6 = (i - 6) % 6 := by omega
     rw [hd1, hm1]
     by_cases hlt : (i - 6) / 6 < n <;> simp [hlt]
lemma pk_and_bit {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 64) (hg : ∀ j < n, g j < 64) :
   pk n f &&& pk n g = pk n (fun j => f j &&& g j) := by
 apply Nat.eq_of_testBit_eq; intro i
 rw [Nat.testBit_and, zac hf, zac hg, zac (fun j hj => lt_of_le_of_lt Nat.and_le_left (hf j hj))]
 split_ifs <;> simp
lemma pk_or_bit {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 64) (hg : ∀ j < n, g j < 64) :
   pk n f ||| pk n g = pk n (fun j => f j ||| g j) := by
 apply Nat.eq_of_testBit_eq; intro i
 rw [Nat.testBit_or, zac hf, zac hg, zac (fun j hj =>
   Nat.or_lt_two_pow (n := 6) (hf j hj) (hg j hj))]
 split_ifs <;> simp
lemma ze3 {k : ℕ} (hk : k < 6) (h : (32 : ℕ).testBit k = true) : k = 5 := by
 have : ∀ j : Fin 6, (32 : ℕ).testBit j.val = true → j.val = 5 := by decide
 exact this ⟨k, hk⟩ h
lemma zca {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 64) :
   (pk n f &&& pk n (fun _ => 32) = pk n (fun _ => 32)) ↔ ∀ j < n, 32 ≤ f j := by
 rw [pk_and_bit hf (fun _ _ => by omega)]
 constructor
 · intro h j hj
   have hb := congrArg (fun x => x.testBit (6 * j + 5)) h
   rw [zac (fun k hk => lt_of_le_of_lt Nat.and_le_left (hf k hk)),
       zac (fun _ _ => by omega)] at hb
   have hd : (6 * j + 5) / 6 = j := by omega
   have hm : (6 * j + 5) % 6 = 5 := by omega
   rw [hd, hm, ite_eq_left hj, ite_eq_left hj] at hb
   simp only [Nat.testBit_and] at hb
   have h32 : (32 : ℕ).testBit 5 = true := by decide
   rw [h32, Bool.and_true] at hb
   have hlt := hf j hj
   have hdiv : (f j) / 32 % 2 = 1 := by
     rw [Nat.testBit_eq_decide_div_mod_eq] at hb
     simpa using hb
   omega
 · intro h
   apply Nat.eq_of_testBit_eq; intro i
   rw [zac (fun k hk => lt_of_le_of_lt Nat.and_le_left (hf k hk)),
       zac (fun _ _ => by omega)]
   split_ifs with hi
   · rw [Nat.testBit_and]
     have hge := h (i / 6) hi
     have hlt := hf (i / 6) hi
     cases hm : (32 : ℕ).testBit (i % 6)
     · simp
     · have h5 : i % 6 = 5 := ze3 (Nat.mod_lt _ (by omega)) hm
       rw [h5, Bool.and_true]
       rw [Nat.testBit_eq_decide_div_mod_eq]
       simp only [decide_eq_true_eq]
       omega
   · rfl
end Packed
structure W where
 tt : ℕ
 aux : ℕ
 a : ℕ
 b : ℕ
 c : ℕ
 r : ℕ
structure UF where
 tb : ℕ
 uf : ℕ
structure X where
 w : W
 x : ℕ
 y : ℕ
structure Cm where
 a : List X
 b : List X
structure Shard where
 h1 : ℕ
 h2 : ℕ
 ph2 : ℕ
 h3 : ℕ
 ph3 : ℕ
noncomputable section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
 Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def gkeyF (ra rb : ℕ) (d : Bool) : ℕ :=
 Bool.rec (motive := fun _ => ℕ)
   (Nat.add (Nat.add (Nat.mul rb 32) (Nat.mul ra 2)) (Bool.rec (motive := fun _ => ℕ) 0 1 d))
   (Nat.add (Nat.add (Nat.mul ra 32) (Nat.mul rb 2)) (Bool.rec (motive := fun _ => ℕ) 0 1 d))
   (Nat.ble ra rb)
def hb (H k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H k) 1) 1
def zda (tb : ℕ) (v : List W) (z1 z2 : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => ℕ → ℕ → Bool) k
   (fun w _ ih z1 z2 =>
     Bool.rec (motive := fun _ => Bool)
       (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
         st (Nat.lor z1 w.aux) fun z1' =>
         ih z1' z2')
       (ih z1 z2)
       (Nat.beq (Nat.land w.tt tb) 0))
   v z1 z2
def zap (fm : ℕ) (tBits : List ℕ) (v : List W) (acc : List UF) (k : List UF → Bool) : Bool :=
 List.rec (motive := fun _ => List UF → Bool) k
   (fun tb _ ih acc =>
     zda tb v 0 0 fun z1 z2 =>
       Bool.rec (motive := fun _ => Bool)
         false
         (st (Nat.xor fm z2) fun uf =>
           Bool.rec (motive := fun _ => Bool)
             (ih (⟨tb, uf⟩ :: acc))
             (ih acc)
             (Nat.beq uf 0))
         (Nat.beq z1 fm))
   tBits acc
def zb1 (tt aux : ℕ) (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => ℕ → ℕ → Bool) k
   (fun u _ ih x y =>
     Bool.rec (motive := fun _ => Bool)
       (st (Nat.land u.uf aux) fun uniq =>
         Bool.rec (motive := fun _ => Bool)
           (st (Nat.lor x u.tb) fun x' => st (Nat.lor y uniq) fun y' => ih x' y')
           (ih x y)
           (Nat.beq uniq 0))
       (ih x y)
       (Nat.beq (Nat.land tt u.tb) 0))
   ufs x y
def ze7 (ufs : List UF) (v : List W) (k : List X → Bool) : Bool :=
 List.rec (motive := fun _ => (List X → Bool) → Bool)
   (fun k => k [])
   (fun w _ ih k =>
     zb1 w.tt w.aux ufs 0 0 fun x y =>
       ih fun rest => k (⟨w, x, y⟩ :: rest))
   v k
def zdb (fb : ℕ) (v : List W) (o1 o2 : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => ℕ → ℕ → Bool) k
   (fun w _ ih o1 o2 =>
     Bool.rec (motive := fun _ => Bool)
       (ih o1 o2)
       (st (Nat.lor o2 (Nat.land o1 w.aux)) fun o2' =>
         st (Nat.lor o1 w.aux) fun o1' =>
         ih o1' o2')
       (Nat.beq (Nat.land w.tt fb) 0))
   v o1 o2
def zaq (tm : ℕ) (fBits : List ℕ) (v : List W) (acc : List UF) (k : List UF → Bool) : Bool :=
 List.rec (motive := fun _ => List UF → Bool) k
   (fun fb _ ih acc =>
     zdb fb v 0 0 fun o1 o2 =>
       Bool.rec (motive := fun _ => Bool)
         false
         (st (Nat.xor tm o2) fun ut =>
           Bool.rec (motive := fun _ => Bool)
             (ih (⟨fb, ut⟩ :: acc))
             (ih acc)
             (Nat.beq ut 0))
         (Nat.beq o1 tm))
   fBits acc
def zb2 (tt aux : ℕ) (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => ℕ → ℕ → Bool) k
   (fun u _ ih x y =>
     Bool.rec (motive := fun _ => Bool)
       (ih x y)
       (st (Nat.land u.uf aux) fun uniq =>
         Bool.rec (motive := fun _ => Bool)
           (st (Nat.lor x uniq) fun x' => st (Nat.lor y u.tb) fun y' => ih x' y')
           (ih x y)
           (Nat.beq uniq 0))
       (Nat.beq (Nat.land tt u.tb) 0))
   ufs x y
def ze8 (ufs : List UF) (v : List W) (k : List X → Bool) : Bool :=
 List.rec (motive := fun _ => (List X → Bool) → Bool)
   (fun k => k [])
   (fun w _ ih k =>
     zb2 w.tt w.aux ufs 0 0 fun x y =>
       ih fun rest => k (⟨w, x, y⟩ :: rest))
   v k
def zdr (mode : Bool) (dom : ℕ) (bits : List ℕ) (v : List W) (k : List X → Bool) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (zap dom bits v [] (fun ufs => ze7 ufs v k))
   (zaq dom bits v [] (fun ufs => ze8 ufs v k))
   mode
def stA {α : Type} (n : ℕ) (f : ℕ → α) : α :=
 Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
def zcv (tb : ℕ) (v : List W) : ℕ → ℕ → ℕ :=
 List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun z1 z2 => Nat.lor z1 (Nat.shiftLeft z2 36))
   (fun w _ ih z1 z2 =>
     Bool.rec (motive := fun _ => ℕ)
       (stA (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
         stA (Nat.lor z1 w.aux) fun z1' =>
         ih z1' z2')
       (ih z1 z2)
       (Nat.beq (Nat.land w.tt tb) 0))
   v
def zav (fm : ℕ) (tBits : List ℕ) (v : List W) : List UF → Option (List UF) :=
 List.rec (motive := fun _ => List UF → Option (List UF)) some
   (fun tb _ ih acc =>
     stA (zcv tb v 0 0) fun p =>
       Bool.rec (motive := fun _ => Option (List UF))
         none
         (stA (Nat.xor fm (Nat.shiftRight p 36)) fun uf =>
           Bool.rec (motive := fun _ => Option (List UF))
             (ih (⟨tb, uf⟩ :: acc))
             (ih acc)
             (Nat.beq uf 0))
         (Nat.beq (Nat.land p 0xfffffffff) fm))
   tBits
def zc0 (tt aux : ℕ) (ufs : List UF) : ℕ → ℕ → ℕ :=
 List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x y => Nat.lor x (Nat.shiftLeft y 36))
   (fun u _ ih x y =>
     Bool.rec (motive := fun _ => ℕ)
       (stA (Nat.land u.uf aux) fun uniq =>
         Bool.rec (motive := fun _ => ℕ)
           (ih (Nat.lor x u.tb) (Nat.lor y uniq))
           (ih x y)
           (Nat.beq uniq 0))
       (ih x y)
       (Nat.beq (Nat.land tt u.tb) 0))
   ufs
def mkXsTD (ufs : List UF) (v : List W) : List X :=
 List.rec (motive := fun _ => List X) []
   (fun w _ ih =>
     stA (zc0 w.tt w.aux ufs 0 0) fun p =>
       stA (Nat.land p 0xfffffffff) fun x =>
       stA (Nat.shiftRight p 36) fun y =>
       ⟨w, x, y⟩ :: ih)
   v
def zek (fb : ℕ) (v : List W) : ℕ → ℕ → ℕ :=
 List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun o1 o2 => Nat.lor o1 (Nat.shiftLeft o2 36))
   (fun w _ ih o1 o2 =>
     Bool.rec (motive := fun _ => ℕ)
       (ih o1 o2)
       (stA (Nat.lor o2 (Nat.land o1 w.aux)) fun o2' =>
         stA (Nat.lor o1 w.aux) fun o1' =>
         ih o1' o2')
       (Nat.beq (Nat.land w.tt fb) 0))
   v
def zbm (tm : ℕ) (fBits : List ℕ) (v : List W) : List UF → Option (List UF) :=
 List.rec (motive := fun _ => List UF → Option (List UF)) some
   (fun fb _ ih acc =>
     stA (zek fb v 0 0) fun p =>
       Bool.rec (motive := fun _ => Option (List UF))
         none
         (stA (Nat.xor tm (Nat.shiftRight p 36)) fun ut =>
           Bool.rec (motive := fun _ => Option (List UF))
             (ih (⟨fb, ut⟩ :: acc))
             (ih acc)
             (Nat.beq ut 0))
         (Nat.beq (Nat.land p 0xfffffffff) tm))
   fBits
def zc1 (tt aux : ℕ) (ufs : List UF) : ℕ → ℕ → ℕ :=
 List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x y => Nat.lor x (Nat.shiftLeft y 36))
   (fun u _ ih x y =>
     Bool.rec (motive := fun _ => ℕ)
       (ih x y)
       (stA (Nat.land u.uf aux) fun uniq =>
         Bool.rec (motive := fun _ => ℕ)
           (ih (Nat.lor x uniq) (Nat.lor y u.tb))
           (ih x y)
           (Nat.beq uniq 0))
       (Nat.beq (Nat.land tt u.tb) 0))
   ufs
def mkXsFD (ufs : List UF) (v : List W) : List X :=
 List.rec (motive := fun _ => List X) []
   (fun w _ ih =>
     stA (zc1 w.tt w.aux ufs 0 0) fun p =>
       stA (Nat.land p 0xfffffffff) fun x =>
       stA (Nat.shiftRight p 36) fun y =>
       ⟨w, x, y⟩ :: ih)
   v
def zan (mode : Bool) (dom : ℕ) (bits : List ℕ) (v : List W) (k : List X → Bool) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (Option.rec (motive := fun _ => Bool) false (fun ufs => k (mkXsTD ufs v)) (zav dom bits v []))
   (Option.rec (motive := fun _ => Bool) false (fun ufs => k (mkXsFD ufs v)) (zbm dom bits v []))
   mode
def hit (a b : X) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land a.y b.y) 0))
   false
   (Nat.beq (Nat.land a.x b.x) 0)
def hits (f : X) (m : List X) : Bool :=
 List.rec (motive := fun _ => Bool) false (fun e _ ih => Bool.rec (motive := fun _ => Bool) ih true (hit f e)) m
def rect (xs : List X) : List X → Bool :=
 List.rec (motive := fun _ => List X → Bool) (fun _ => false)
   (fun f _ ih m =>
     Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool) (ih (f :: m)) true (hits f m))
       (ih m)
       (Nat.beq f.x 0))
   xs
def appX (x y : List X) : List X :=
 List.rec (motive := fun _ => List X) y (fun e _ ih => e :: ih) x
def zf7 (k : List Cm → Bool) (f : X) (cs : List Cm) : List X → List X → List Cm → Bool :=
 List.rec (motive := fun _ => List X → List X → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
   (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (appX c.a S) (appX c.b O) R) (hits f c.b))
     (Bool.rec (motive := fun _ => Bool) (ih (appX c.b S) (appX c.a O) R) false (hits f c.b)) (hits f c.a)) cs
def anyE (m : List X) : Bool :=
 List.rec (motive := fun _ => Bool) false (fun f t ih =>
   List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) t) m
def zce (f : X) (m : List X) : (List X → Bool) → Bool :=
 List.rec (motive := fun _ => (List X → Bool) → Bool) (fun k => k [])
   (fun e _ ih k => Bool.rec (motive := fun _ => Bool) (ih k) (ih (fun r => k (e :: r))) (hit f e)) m
def hasK3 (m : List X) : Bool :=
 List.rec (motive := fun _ => Bool) false (fun f t ih =>
   List.rec (motive := fun _ => Bool) false (fun _ t1 _ =>
     List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (zce f t anyE)) t1) t) m
def zbd (xs : List X) : List X → Bool :=
 List.rec (motive := fun _ => List X → Bool) (fun _ => false)
   (fun f _ ih acc =>
     Bool.rec (motive := fun _ => Bool)
       (List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ t1 _ =>
         List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ t2 _ =>
           List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ _ _ =>
             Bool.rec (motive := fun _ => Bool) (ih (f :: acc)) true (zce f acc hasK3)) t2) t1) acc)
       (ih acc)
       (Nat.beq f.x 0))
   xs
def degOf (f : X) (m : List X) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0
   (fun e _ ih => Bool.rec (motive := fun _ => ℕ)
     (Bool.rec (motive := fun _ => ℕ) ih (Nat.succ ih) (hit f e)) ih (Nat.beq f.w.tt e.w.tt)) m
def zbg (tb : ℕ) (cov : List X) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0
   (fun e _ ih => Bool.rec (motive := fun _ => ℕ) (Nat.lor e.w.aux ih) ih (Nat.beq (Nat.land e.w.tt tb) 0))
   cov
def zbh (fb : ℕ) (cov : List X) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0
   (fun e _ ih => Bool.rec (motive := fun _ => ℕ) ih (Nat.lor e.w.aux ih) (Nat.beq (Nat.land e.w.tt fb) 0))
   cov
def rectCovT (bits : List ℕ) (Xm Ym : ℕ) (cov : List X) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (List.rec (motive := fun _ => Bool) true
     (fun tb _ ih =>
       Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) false ih (Nat.beq (Nat.land Ym (zbg tb cov)) Ym))
         ih
         (Nat.beq (Nat.land Xm tb) 0))
     bits)
   true (Nat.beq Xm 0)
def rectCovF (bits : List ℕ) (Xm Ym : ℕ) (cov : List X) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (List.rec (motive := fun _ => Bool) true
     (fun fb _ ih =>
       Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) false ih (Nat.beq (Nat.land Xm (zbh fb cov)) Xm))
         ih
         (Nat.beq (Nat.land Ym fb) 0))
     bits)
   true (Nat.beq Ym 0)
def za6 (mode : Bool) (bits : List ℕ) (Xm Ym : ℕ) (cov : List X) : Bool :=
 Bool.rec (motive := fun _ => Bool) (rectCovT bits Xm Ym cov) (rectCovF bits Xm Ym cov) mode
def orX (l : List X) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun e _ ih => Nat.lor e.x ih) l
def orY (l : List X) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun e _ ih => Nat.lor e.y ih) l
def za9 (mode : Bool) (bits : List ℕ) (nt : List Cm) (x1 y1 : ℕ) (cov : List X) : Bool :=
 List.rec (motive := fun _ => ℕ → ℕ → List X → Bool)
   (fun x1 y1 cov => za6 mode bits x1 y1 cov)
   (fun c _ ih =>
     stA (orX c.a) fun xa => stA (orY c.a) fun ya =>
     stA (orX c.b) fun xb => stA (orY c.b) fun yb =>
     fun x1 y1 cov =>
       Bool.rec (motive := fun _ => Bool)
         (ih (Nat.lor x1 xb) (Nat.lor y1 yb) (appX c.b cov))
         true
         (ih (Nat.lor x1 xa) (Nat.lor y1 ya) (appX c.a cov)))
   nt x1 y1 cov
def zal (xs : List X) : List X :=
 List.rec (motive := fun _ => List X) []
   (fun e _ ih => Bool.rec (motive := fun _ => List X) ih (e :: ih) (Nat.beq e.x 0)) xs
def zey (cs : List Cm) (free : List X) (nt : List Cm) : (List X × List Cm) :=
 List.rec (motive := fun _ => List X → List Cm → List X × List Cm) Prod.mk
   (fun c _ ih free nt =>
     List.rec (motive := fun _ => List X × List Cm)
       (ih (appX c.a free) nt)
       (fun _ _ _ => ih free (c :: nt))
       c.b)
   cs free nt
def zch (nt : List Cm) : ℕ × ℕ :=
 match nt with
 | [] => (1, 1)
 | [c] =>
   match c.a, c.b with
   | [a0], [b0] => (a0.w.tt, b0.w.tt)
   | [a0], _ :: _ :: _ => (a0.w.tt, 0)
   | _ :: _ :: _, [b0] => (b0.w.tt, 0)
   | _, _ => (0, 0)
 | _ :: _ :: _ => (0, 0)
def zee (mode : Bool) (bits : List ℕ) (xs : List X) (F : ℕ → ℕ → Bool) : List X → List Cm → Bool :=
 List.rec (motive := fun _ => List Cm → Bool)
   (fun cs =>
     let pr := zey cs (zal xs) []
     Bool.rec (motive := fun _ => Bool) false
       (let vc := zch pr.2; F vc.1 vc.2)
       (za9 mode bits pr.2 0 0 pr.1))
   (fun f _ ih cs =>
     Bool.rec (motive := fun _ => Bool)
       (zf7 ih f cs [f] [] [])
       (ih cs)
       (Nat.beq f.x 0))
def zc7 (p : ℕ × X) (l : List (ℕ × X)) : List (ℕ × X) :=
 List.rec (motive := fun _ => List (ℕ × X)) [p]
   (fun q t ih => Bool.rec (motive := fun _ => List (ℕ × X)) (p :: q :: t) (q :: ih) (Nat.ble p.1 q.1)) l
def zbq (xs : List X) (all : List X) : List (ℕ × X) → List X → (List X × List X) :=
 List.rec (motive := fun _ => List (ℕ × X) → List X → List X × List X)
   (fun js fr => (js.map Prod.snd, fr))
   (fun e _ ih js fr =>
     Bool.rec (motive := fun _ => List X × List X)
       (let d := degOf e all
        Bool.rec (motive := fun _ => List X × List X)
          (ih (zc7 (d, e) js) fr)
          (ih js (e :: fr))
          (Nat.beq d 0))
       (ih js (e :: fr))
       (Nat.beq e.x 0))
   xs
def zcr (mode : Bool) (bits : List ℕ) (free : List X) (jobs : List X) :
   List X → List X → ℕ → ℕ → List X → ℕ → ℕ → Bool :=
 List.rec (motive := fun _ => List X → List X → ℕ → ℕ → List X → ℕ → ℕ → Bool)
   (fun _ _ _ _ _ _ _ => true)
   (fun a rest ih l0 l1 x1 y1 l2 x2 y2 =>
     (fun base =>
       Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false
               (Bool.rec (motive := fun _ => Bool) false
                 (ih l0 l1 x1 y1 (a :: l2) (Nat.lor x2 a.x) (Nat.lor y2 a.y))
                 (za6 mode bits x1 y1 (appX l1 base)))
               (za6 mode bits (Nat.lor x2 a.x) (Nat.lor y2 a.y) (appX (a :: l2) (appX l1 base))))
             false (hits a l2))
           true
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false
               (ih l0 (a :: l1) (Nat.lor x1 a.x) (Nat.lor y1 a.y) l2 x2 y2)
               (za6 mode bits (Nat.lor x1 a.x) (Nat.lor y1 a.y) (appX (a :: l1) base)))
             false (hits a l1)))
         true
         (Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false
             (Bool.rec (motive := fun _ => Bool) false
               (ih (a :: l0) l1 x1 y1 l2 x2 y2)
               (za6 mode bits x2 y2 (appX l2 (appX l1 base))))
             (za6 mode bits x1 y1 (appX l1 base)))
           false (hits a l0)))
     (appX rest free))
   jobs
def zcg (mode : Bool) (bits : List ℕ) (free : List X) (jobs : List X) :
   List X → List X → ℕ → ℕ → List X → ℕ → ℕ → List X → ℕ → ℕ → Bool :=
 List.rec (motive := fun _ => List X → List X → ℕ → ℕ → List X → ℕ → ℕ → List X → ℕ → ℕ → Bool)
   (fun _ _ _ _ _ _ _ _ _ _ => true)
   (fun a rest ih l0 l1 x1 y1 l2 x2 y2 l3 x3 y3 =>
     (fun base =>
       Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool)
               ((fun c1 => (fun c2 =>
                 Bool.rec (motive := fun _ => Bool) false
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (ih l0 l1 x1 y1 l2 x2 y2 (a :: l3) (Nat.lor x3 a.x) (Nat.lor y3 a.y))
                       (za6 mode bits x1 y1 c1))
                     (za6 mode bits x2 y2 c2))
                   (za6 mode bits (Nat.lor x3 a.x) (Nat.lor y3 a.y) (appX (a :: l3) c2)))
                 (appX l2 c1)) (appX l1 base))
               false (hits a l3))
             true
             (Bool.rec (motive := fun _ => Bool)
               ((fun c1 =>
                 Bool.rec (motive := fun _ => Bool) false
                   (Bool.rec (motive := fun _ => Bool) false
                     (ih l0 l1 x1 y1 (a :: l2) (Nat.lor x2 a.x) (Nat.lor y2 a.y) l3 x3 y3)
                     (za6 mode bits x1 y1 c1))
                   (za6 mode bits (Nat.lor x2 a.x) (Nat.lor y2 a.y) (appX (a :: l2) c1)))
                 (appX l1 base))
               false (hits a l2)))
           true
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false
               (ih l0 (a :: l1) (Nat.lor x1 a.x) (Nat.lor y1 a.y) l2 x2 y2 l3 x3 y3)
               (za6 mode bits (Nat.lor x1 a.x) (Nat.lor y1 a.y) (appX (a :: l1) base)))
             false (hits a l1)))
         true
         (Bool.rec (motive := fun _ => Bool)
           ((fun c1 =>
             Bool.rec (motive := fun _ => Bool) false
               ((fun c2 =>
                 Bool.rec (motive := fun _ => Bool) false
                   (Bool.rec (motive := fun _ => Bool) false
                     (ih (a :: l0) l1 x1 y1 l2 x2 y2 l3 x3 y3)
                     (za6 mode bits x3 y3 (appX l3 c2)))
                   (za6 mode bits x2 y2 c2)) (appX l2 c1))
               (za6 mode bits x1 y1 c1)) (appX l1 base))
           false (hits a l0)))
     (appX rest free))
   jobs
def zd6 (mode : Bool) (bits : List ℕ) (xs : List X) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (let pr := zbq xs xs [] []
    zcr mode bits pr.2 pr.1 [] [] 0 0 [] 0 0)
   false (zbd xs [])
def ze9 (mode : Bool) (bits : List ℕ) (xs : List X) : Bool :=
 let pr := zbq xs xs [] []
 zcg mode bits pr.2 pr.1 [] [] 0 0 [] 0 0 [] 0 0
def zab (a c : ℕ) (xs : List X) : List X → Bool :=
 List.rec (motive := fun _ => List X → Bool) (fun _ => true)
   (fun f _ ih m =>
     Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) (ih (f :: m)) false (hits f m))
           (ih m) (Nat.beq f.x 0))
         (ih m) (Nat.beq f.w.tt c))
       (ih m) (Nat.beq f.w.tt a))
   xs
def za8 (v1 v2 t : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) (Nat.beq t v2) true (Nat.beq t v1))
   true (Nat.beq v1 1)
def zcp (mode : Bool) (bits : List ℕ) (e n : ℕ) (xs : List X) (F : ℕ → ℕ → ℕ → Bool) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool)
         (F 0 1 1)
         (Bool.rec (motive := fun _ => Bool) false (F 0 1 1) (ze9 mode bits xs))
         (Nat.beq (Nat.add n 3) e))
       (Bool.rec (motive := fun _ => Bool) false (F 0 1 1) (zd6 mode bits xs))
       (Nat.beq (Nat.add n 2) e))
     (zee mode bits xs (fun v1 v2 => F (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq v1 0)) v1 v2) xs [])
     (Nat.beq (Nat.succ n) e))
   (Bool.rec (motive := fun _ => Bool) (F 0 1 1) false (rect xs []))
   (Nat.beq n e)
def zc6 (ttT fm tt : ℕ) (v : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
   (fun w _ ih =>
     Bool.rec (motive := fun _ => Bool) ih
       (Bool.rec (motive := fun _ => Bool) ih true
         (Nat.beq (Nat.land (Nat.land w.tt fm) tt) (Nat.land w.tt fm)))
       (Nat.beq (Nat.land ttT w.tt) ttT))
   v
def porOk (ls a b s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
       true (Nat.beq b ls))
     true (Nat.beq a ls))
   true (Nat.beq ls 0)
def rm (x y : ℕ) (v : List W) : (List W → Bool) → Bool :=
 List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
   (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.tt y)) (ih h) (Nat.beq w.tt x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
 List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o])
   (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt)) v
def child (f : ℕ → List W → Bool) (g : ℕ) (mk : (List W → Bool) → Bool) (z : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def zai (mode : Bool) (dom tt : ℕ) : ℕ :=
 Bool.rec (motive := fun _ => ℕ) (Nat.xor dom (Nat.land tt dom)) (Nat.land tt dom) mode
def put (mode : Bool) (dom tm fm tt x y : ℕ) (v : List W) (h : List W → Bool) : Bool :=
 st (Nat.land tt tm) fun ttT =>
   Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool)
         (st (zai mode dom tt) fun aux => st x fun x1 => st y fun y1 => st (Nat.lor x1 y1) fun w => ins ⟨tt, aux, x1, y1, w, 0⟩ v h)
         false (zc6 ttT fm tt v))
       false (Nat.beq (Nat.land tt fm) fm))
     false (Nat.beq ttT 0)
def kids (c : ((List W → Bool) → Bool) → ℕ → Bool) (e n v1 v2 z x y a c' : ℕ) (oa oc : Bool) (xs : List X) (mk : (List W → Bool) → Bool) : Bool :=
 Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool)
         (c mk (Nat.sub (Nat.sub z x) y))
         (Bool.rec (motive := fun _ => Bool) false (c mk (Nat.sub (Nat.sub z x) y)) (zab a c' xs []))
         (Nat.beq (Nat.succ n) e))
       (Nat.ble (Nat.succ n) e))
     true
     (Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y))
             (Bool.rec (motive := fun _ => Bool) true (za8 v1 v2 c') (Nat.beq n e))) oa)
         true
         (Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x))
             (Bool.rec (motive := fun _ => Bool) true (za8 v1 v2 a) (Nat.beq n e))) oc))
       (Nat.ble n e)))
   true
   (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a c' r h)) z) oc) oa)
def mid (mode : Bool) (dom tm fm : ℕ) (f : ℕ → List W → Bool) (g e n v1 v2 z : ℕ) (v : List W) (xs : List X) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
 st tt fun tt =>
   Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z' =>
       kids (child f g) e n v1 v2 z' a.c c.c a.tt c.tt oa oc xs (put mode dom tm fm tt x y v))
     (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)
def midP (mode : Bool) (dom tm fm ls : ℕ) (f : ℕ → ℕ → List W → Bool) (g e n v1 v2 z : ℕ) (v : List W) (xs : List X) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
 st tt fun tt =>
   Bool.rec (motive := fun _ => Bool) false
     (Bool.rec (motive := fun _ => Bool) false
       (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z' =>
         kids (child (f tt) g) e n v1 v2 z' a.c c.c a.tt c.tt oa oc xs (put mode dom tm fm tt x y v))
       (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
     (porOk ls a.tt c.tt tt)
def f0 (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (h a c true true tt x y) oc) oa
def f1 (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (h a c false true tt x y) oc) (h a c true oc tt x y) oa
def f2 (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
 h a c oa oc tt x y
def pair (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (ax cx : X) : Bool :=
 X.rec (motive := fun _ => Bool) (fun a xa ya => X.rec (motive := fun _ => Bool) (fun c xc yc =>
   Bool.rec (motive := fun _ => Bool)
     (h a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
     true
     (h a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))) cx) ax
def pairO (lb : ℕ) (h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (ax cx : X) : Bool :=
 X.rec (motive := fun _ => Bool) (fun a xa ya => X.rec (motive := fun _ => Bool) (fun c xc yc =>
   Bool.rec (motive := fun _ => Bool)
     (st (gkeyF a.r c.r true) fun gk =>
       Bool.rec (motive := fun _ => Bool) false
         (h (Nat.succ gk) a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
         (Nat.ble lb gk))
     true
     (st (gkeyF a.r c.r false) fun gk =>
       Bool.rec (motive := fun _ => Bool) false
         (h (Nat.succ gk) a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))
         (Nat.ble lb gk))) cx) ax
def zdv (lb H : ℕ) (h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (ax cx : X) : Bool :=
 X.rec (motive := fun _ => Bool) (fun a xa ya => X.rec (motive := fun _ => Bool) (fun c xc yc =>
   Bool.rec (motive := fun _ => Bool)
     (st (gkeyF a.r c.r true) fun gk =>
       Bool.rec (motive := fun _ => Bool) false
         (Bool.rec (motive := fun _ => Bool) false
           (h (Nat.succ gk) a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
           (hb H gk))
         (Nat.ble lb gk))
     true
     (st (gkeyF a.r c.r false) fun gk =>
       Bool.rec (motive := fun _ => Bool) false
         (Bool.rec (motive := fun _ => Bool) false
           (h (Nat.succ gk) a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))
           (hb H gk))
         (Nat.ble lb gk))) cx) ax
def scan (p : X → Bool) (xs : List X) : Bool :=
 List.rec (motive := fun _ => Bool) false (fun c _ jh => Bool.rec (motive := fun _ => Bool) jh true (p c)) xs
def zf5 (h : X → X → Bool) (xs : List X) : Bool :=
 List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true (scan (h a) r)) xs
def fr (xs : List X) : List X :=
 List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X :=
 List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def zdt (h : X → X → Bool) (xs : List X) : Bool :=
 (fun r => Bool.rec (motive := fun _ => Bool) ((fun s => scan (fun a => scan (h a) s) r) (fs xs)) true (zf5 h r)) (fr xs)
def zcx (h : X → X → Bool) (xs : List X) : Bool := zf5 h (fs xs)
def zcm (mode : Bool) (dom tm fm ls0 : ℕ) (f : ℕ → ℕ → List W → Bool) (g e n v1 v2 z : ℕ) (v : List W) (xs : List X) : Bool :=
 (fun h => Bool.rec (motive := fun _ => Bool) (zdt (pair (f0 h)) xs)
   (Bool.rec (motive := fun _ => Bool) (zdt (pair (f1 h)) xs) (zdt (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
 (midP mode dom tm fm ls0 f g e n v1 v2 z v xs)
def nodeO (mode : Bool) (dom tm fm lb : ℕ) (f : ℕ → ℕ → List W → Bool) (g e n v1 v2 z : ℕ) (v : List W) (xs : List X) : Bool :=
 (fun h => Bool.rec (motive := fun _ => Bool) (zcx (pairO lb (fun nl => f0 (h nl))) xs)
   (Bool.rec (motive := fun _ => Bool) (zcx (pairO lb (fun nl => f1 (h nl))) xs) (zcx (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
 (fun nl => mid mode dom tm fm (f nl) g e n v1 v2 z v xs)
def zbx (mode : Bool) (dom tm fm lb H : ℕ) (f : ℕ → ℕ → List W → Bool) (g e n v1 v2 z : ℕ) (v : List W) (xs : List X) : Bool :=
 (fun h => Bool.rec (motive := fun _ => Bool) (zcx (zdv lb H (fun nl => f0 (h nl))) xs)
   (Bool.rec (motive := fun _ => Bool) (zcx (zdv lb H (fun nl => f1 (h nl))) xs) (zcx (zdv lb H (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
 (fun nl => mid mode dom tm fm (f nl) g e n v1 v2 z v xs)
def lenW (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) v
def look (mode : Bool) (dom tm fm g : ℕ) (bits : List ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
 Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
   (fun _ ih k ls0 z v =>
     st (lenW v) fun n =>
       Bool.rec (motive := fun _ => Bool)
         (zan mode dom bits v fun xs =>
           zcp mode bits (Nat.succ k) n xs fun y v1 v2 =>
             st (Nat.sub k 1) fun k1 =>
             st (Nat.sub k y) fun e =>
               zcm mode dom tm fm ls0 (ih k1) g e n v1 v2 z v xs)
         true (Nat.ble n 1))
   fuel
def zdn (mode : Bool) (dom tm fm g K : ℕ) (bits : List ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
 Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
   (fun _ ih k lb z v =>
     st (lenW v) fun n =>
       Bool.rec (motive := fun _ => Bool)
         (zan mode dom bits v fun xs =>
           zcp mode bits (Nat.succ k) n xs fun y v1 v2 =>
             st (Nat.sub k 1) fun k1 =>
             st (Nat.sub k y) fun e =>
               Bool.rec (motive := fun _ => Bool)
                 (zcm mode dom tm fm 0 (look mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
                 true
                 (nodeO mode dom tm fm lb (ih k1) g e n v1 v2 z v xs))
         true (Nat.ble n 1))
   fuel
def topC3 (mode : Bool) (dom tm fm g K H3 ph3 : ℕ) (bits : List ℕ) (k lb z : ℕ) (v : List W) : Bool :=
 st (lenW v) fun n =>
   Bool.rec (motive := fun _ => Bool)
     (zan mode dom bits v fun xs =>
       zcp mode bits (Nat.succ k) n xs fun y v1 v2 =>
         st (Nat.sub k 1) fun k1 =>
         st (Nat.sub k y) fun e =>
           Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false
               (zcm mode dom tm fm 0 (look mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
               (Nat.beq ph3 1))
             true
             (zbx mode dom tm fm lb H3 (zdn mode dom tm fm g K bits K k1) g e n v1 v2 z v xs))
     true (Nat.ble n 1)
def topC2 (mode : Bool) (dom tm fm g K H2 ph2 H3 ph3 : ℕ) (bits : List ℕ) (k lb z : ℕ) (v : List W) : Bool :=
 st (lenW v) fun n =>
   Bool.rec (motive := fun _ => Bool)
     (zan mode dom bits v fun xs =>
       zcp mode bits (Nat.succ k) n xs fun y v1 v2 =>
         st (Nat.sub k 1) fun k1 =>
         st (Nat.sub k y) fun e =>
           Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false
               (zcm mode dom tm fm 0 (look mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
               (Nat.beq ph2 1))
             true
             (zbx mode dom tm fm lb H2
               (Bool.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
                 (topC3 mode dom tm fm g K H3 ph3 bits k1)
                 (zdn mode dom tm fm g K bits K k1)
                 (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1)))
               g e n v1 v2 z v xs))
     true (Nat.ble n 1)
def topC (mode : Bool) (dom tm fm g K H1 H2 ph2 H3 ph3 : ℕ) (bits : List ℕ) (z : ℕ) (v : List W) : Bool :=
 st (lenW v) fun n =>
   Bool.rec (motive := fun _ => Bool)
     (zan mode dom bits v fun xs =>
       zcp mode bits (Nat.succ K) n xs fun y v1 v2 =>
         st (Nat.sub K 1) fun k1 =>
         st (Nat.sub K y) fun e =>
           zbx mode dom tm fm 0 H1 (topC2 mode dom tm fm g K H2 ph2 H3 ph3 bits k1) g e n v1 v2 z v xs)
     true (Nat.ble n 1)
def pL (L : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 6) d) L
def bit01 (b : Bool) : ℕ := Bool.rec (motive := fun _ => ℕ) 0 1 b
def zak (P : List ℕ) (m s k : ℕ) : ℕ := match P with
 | [] => 0
 | w :: ws => bif Nat.beq (Nat.land w m) s then k else zak ws m s (k + 1)
def rIdx (m s : ℕ) : ℕ := zak rankP m s 1
def mkW (mode : Bool) (dom : ℕ) (P : List ℕ) (mz tt : ℕ) : W :=
 let a := pL (P.map fun n => bit01 (Nat.beq (Nat.land tt n) 0))
 let b := pL (P.map fun n => bit01 (Nat.beq (Nat.land tt n) n))
 ⟨tt, zai mode dom tt, a, b, Nat.lor a b, rIdx mz tt⟩
def addS (o : W) (v : List W) : List W :=
 List.rec (motive := fun _ => List W) [o]
   (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih)
     (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.tt w.tt))
     (Nat.ble w.tt o.tt)) v
def avl (mode : Bool) (dom : ℕ) (P : List ℕ) (mz : ℕ) (L : List ℕ) : List W :=
 List.rec (motive := fun _ => List W) []
   (fun w _ ih =>
     Bool.rec (motive := fun _ => List W)
       (Bool.rec (motive := fun _ => List W) (addS (mkW mode dom P mz (Nat.land w mz)) ih) ih (Nat.beq (Nat.land w mz) mz))
       ih (Nat.beq (Nat.land w mz) 0)) L
def frcL (L : List ℕ) (k : List ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
   (fun x _ ih k => st x fun x => ih fun r => k (x :: r)) L k
def frcW (v : List W) (k : List W → Bool) : Bool :=
 List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
   (fun w _ ih k => st w.tt fun tt => st w.aux fun aux => st w.a fun a => st w.b fun b => st w.c fun c => st w.r fun r => ih fun rs => k (⟨tt, aux, a, b, c, r⟩ :: rs)) v k
def za0 (m : ℕ) : List ℕ :=
 (List.range za1).foldr (fun i acc => if Nat.testBit m i then (1 <<< i) :: acc else acc) []
def zam (g K : ℕ) (xs : List X) (n z : ℕ) (h : ℕ → List W → Bool) : Bool :=
 List.rec (motive := fun _ => ℕ → ℕ → (ℕ → List W → Bool) → Bool)
   (fun n z h => Bool.rec (motive := fun _ => Bool) false (h z []) (Nat.ble 2 n))
   (fun e _ ih n z h =>
     Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool) false (ih n z h) (Nat.beq e.x 0))
       (st (Nat.sub z e.w.c) fun z' =>
         Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false (ih n z h) (Nat.beq e.x 0))
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false (ih n z h) (Nat.beq e.x 0))
             true
             (ih (Nat.succ n) z' (fun z0 r => h z0 (e.w :: r))))
           (Nat.beq (Nat.land z' g) g))
       (Nat.ble (Nat.succ n) (Nat.succ K)))
   xs n z h
def zc8 (L : List ℕ) (mz tm : ℕ) : Bool :=
 List.rec (motive := fun _ => Bool) false
   (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.land w mz) tm)) L
def chk (Q : List (ℕ × ℕ)) (mz K H1 H2 ph2 H3 ph3 : ℕ) : Bool :=
 let tm := Nat.land T mz
 let fm := Nat.xor mz tm
 Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool)
       (let tBits := za0 tm
        let fBits := za0 fm
        let mode := Nat.blt fBits.length tBits.length
        let dom := bif mode then tm else fm
        let bits := bif mode then fBits else tBits
        let P := Q.map Prod.fst
        let g := pL (Q.map fun _ => 32)
        let B := pL (Q.map fun e => 32 + (K - e.2))
        let v := avl mode dom P mz rawP
        frcW v fun v => frcL bits fun bits => st dom fun dom => st tm fun tm => st fm fun fm => st g fun g => st B fun B =>
          zan mode dom bits v fun xs =>
            zam g K xs 0 B (fun z acc => topC mode dom tm fm g K H1 H2 ph2 H3 ph3 bits z acc))
       true (zc8 rawP mz tm))
     true (Nat.beq tm mz))
   true (Nat.beq tm 0)
end FastEval
def allKeys : List ℕ :=
 ((List.range MAXR).flatMap fun i =>
   (List.range MAXR).flatMap fun j =>
     if i < j then [gkey (i + 1) (j + 1) false, gkey (i + 1) (j + 1) true] else [])
def symKey (π : ℕ → ℕ) (k : ℕ) : ℕ :=
 gkey (π (k / 32)) (π ((k % 32) / 2)) (Nat.beq (k % 2) 1)
def zba (k1 : ℕ) (M : List Shard) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0
   (fun p _ ih => Bool.rec (motive := fun _ => ℕ) ih
     (Bool.rec (motive := fun _ => ℕ) ih (Nat.lor p.h2 ih) (Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1)))
     (hb p.h1 k1)) M
def zf6 (k1 k2 : ℕ) (M : List Shard) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0
   (fun p _ ih => Bool.rec (motive := fun _ => ℕ) ih
     (Bool.rec (motive := fun _ => ℕ) ih (Nat.lor p.h3 ih) (hb p.h2 k2))
     (hb p.h1 k1)) M
def mFullSym (π : ℕ → ℕ) (M : List Shard) : Bool :=
 allKeys.all fun k1 =>
   Nat.blt (symKey π k1) k1 ||
   M.any (fun p => hb p.h1 k1 && Nat.beq p.h2 FF && Nat.beq p.ph2 1 && Nat.beq p.h3 FF && Nat.beq p.ph3 1) ||
   (M.any (fun p => hb p.h1 k1 && Nat.beq p.ph2 1) &&
    st (zba k1 M) fun u2 =>
      allKeys.all fun k2 =>
        Nat.ble k2 k1 ||
        (Nat.beq (symKey π k1) k1 && Nat.blt (symKey π k2) k2) ||
        hb u2 k2 ||
        (M.any (fun p => hb p.h1 k1 && hb p.h2 k2 && Nat.beq p.ph3 1) &&
         st (zf6 k1 k2 M) fun u3 =>
           allKeys.all fun k3 => Nat.ble k3 k2 || hb u3 k3))
def mFull (M : List Shard) : Bool := mFullSym id M
section Soundness
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by
 cases c <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma zaf (n : ℕ) (f : ℕ → Bool) : st n f = f n := by
 cases n <;> rfl
lemma gkeyF_eq (ra rb : ℕ) (d : Bool) : gkeyF ra rb d = gkey ra rb d := by
 cases d <;> unfold gkeyF gkey <;> cases Nat.ble ra rb <;> rfl
lemma zdh (v : List W) : lenW v = v.length := by
 induction v with
 | nil => rfl
 | cons _ _ ih => change Nat.succ (lenW _) = _; rw [ih]; rfl
lemma frcL_eq (L : List ℕ) : ∀ k : List ℕ → Bool, frcL L k = k L := by
 induction L with
 | nil => intro k; rfl
 | cons x xs ih => intro k; change st x (fun x => frcL xs (fun r => k (x :: r))) = _; rw [zaf, ih]
lemma frcW_eq (v : List W) : ∀ k : List W → Bool, frcW v k = k v := by
 induction v with
 | nil => intro k; rfl
 | cons w ws ih =>
   intro k
   change st w.tt (fun tt => st w.aux (fun aux => st w.a (fun a => st w.b (fun b => st w.c (fun c => st w.r (fun r => frcW ws (fun rs => k (⟨tt, aux, a, b, c, r⟩ :: rs)))))))) = _
   simp only [zaf, ih]
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
 induction L with
 | nil => rfl
 | cons d ds ih =>
   change (pL ds <<< 6) + d = pk ds.length (fun j => ds.getD j 0) * 64 + d
   rw [ih, Nat.shiftLeft_eq]
lemma zbc (fm tt f : ℕ) : (zai false fm tt).testBit f = (fm.testBit f && !tt.testBit f) := by
 change (fm ^^^ (tt &&& fm)).testBit f = _
 simp only [Nat.testBit_xor, Nat.testBit_and]
 cases fm.testBit f <;> cases tt.testBit f <;> rfl
lemma zbi (tm tt t : ℕ) : (zai true tm tt).testBit t = (tt.testBit t && tm.testBit t) := by
 change (tt &&& tm).testBit t = _
 simp only [Nat.testBit_and]
lemma za2 (i j : ℕ) : (1 <<< i).testBit j = decide (j = i) := by
 rw [Nat.testBit_shiftLeft]
 by_cases h : i ≤ j
 · simp only [h, decide_true, Bool.true_and]
   cases hj : j - i with
   | zero =>
     have : j = i := by omega
     subst this; simp
   | succ k =>
     have : j ≠ i := by omega
     have h1 : (1 : ℕ).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega)
     simp [this, h1]
 · have : j ≠ i := by omega
   simp [h, this]
lemma za7 (x i : ℕ) : Nat.beq (Nat.land x (1 <<< i)) 0 = !x.testBit i := by
 rw [nl]
 cases h : x.testBit i
 · simp only [Bool.not_false]
   rw [Nat.beq_eq]
   apply Nat.eq_of_testBit_eq; intro j
   rw [Nat.testBit_and, za2, Nat.zero_testBit]
   by_cases hj : j = i
   · subst hj; simp [h]
   · simp [hj]
 · simp only [Bool.not_true]
   rw [Bool.eq_false_iff]
   intro he
   have he' := Nat.eq_of_beq_eq_true he
   have := congrArg (fun n => n.testBit i) he'
   rw [Nat.testBit_and, za2, Nat.zero_testBit] at this
   simp [h] at this
lemma zar (m : ℕ) (b : ℕ) :
   b ∈ za0 m ↔ ∃ i < za1, m.testBit i = true ∧ b = 1 <<< i := by
 have aux : ∀ (L : List ℕ) (x : ℕ), x ∈ L.foldr (fun i acc => if Nat.testBit m i then (1 <<< i) :: acc else acc) [] ↔
     ∃ i ∈ L, m.testBit i = true ∧ x = 1 <<< i := by
   intro L
   induction L with
   | nil => simp
   | cons a as ih =>
     intro x; simp only [List.foldr_cons]
     split_ifs with h
     · simp only [List.mem_cons, ih, exists_eq_or_imp]
       constructor
       · rintro (rfl | ⟨i, hi, hm', rfl⟩)
         · exact Or.inl ⟨h, rfl⟩
         · exact Or.inr ⟨i, hi, hm', rfl⟩
       · rintro (⟨_, rfl⟩ | ⟨i, hi, hm', rfl⟩)
         · exact Or.inl rfl
         · exact Or.inr ⟨i, hi, hm', rfl⟩
     · simp only [ih, List.mem_cons, exists_eq_or_imp]
       constructor
       · rintro ⟨i, hi, hm', rfl⟩; exact Or.inr ⟨i, hi, hm', rfl⟩
       · rintro (⟨hm', _⟩ | ⟨i, hi, hm', rfl⟩)
         · exact absurd hm' h
         · exact ⟨i, hi, hm', rfl⟩
 rw [za0, aux]
 simp only [List.mem_range]
lemma zbv {m i : ℕ} (hm : m < 2 ^ za1) (h : m.testBit i = true) : i < za1 := by
 by_contra hc
 have hge : za1 ≤ i := by omega
 have : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hge))
 rw [this] at h; simp at h
def Rep (v : List W) (S : Finset ℕ) : Prop :=
 (v.map W.tt).Nodup ∧ (v.map W.tt).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.tt = x := by
 rw [← h.2, List.mem_toFinset, List.mem_map]
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
 rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
def XOk (tm fm : ℕ) (S : Finset ℕ) (a : X) : Prop :=
 (∀ t, a.x.testBit t = true ↔ ∃ f, TF tm fm t f ∧ Uq S a.w.tt t f) ∧
 (∀ f, a.y.testBit f = true ↔ ∃ t, TF tm fm t f ∧ Uq S a.w.tt t f)
lemma scanT_spec (fm t : ℕ) (v : List W) (haux : ∀ w ∈ v, w.aux = zai false fm w.tt)
   (hnd : (v.map W.tt).Nodup) :
   ∀ (z1 z2 : ℕ) (k : ℕ → ℕ → Bool),
   ∃ z1' z2', zda (1 <<< t) v z1 z2 k = k z1' z2' ∧
     (∀ f, z1'.testBit f = true ↔ z1.testBit f = true ∨ (fm.testBit f = true ∧ ∃ w ∈ v, Sep w.tt t f)) ∧
     (∀ f, z2'.testBit f = true ↔ z2.testBit f = true ∨
       (z1.testBit f = true ∧ fm.testBit f = true ∧ ∃ w ∈ v, Sep w.tt t f) ∨
       (fm.testBit f = true ∧ ∃ w1 ∈ v, ∃ w2 ∈ v, w1.tt ≠ w2.tt ∧ Sep w1.tt t f ∧ Sep w2.tt t f)) := by
 induction v with
 | nil =>
   intro z1 z2 k
   exact ⟨z1, z2, rfl, fun f => by simp, fun f => by simp⟩
 | cons w ws ih =>
   intro z1 z2 k
   rw [List.map_cons, List.nodup_cons] at hnd
   have haux_w : w.aux = zai false fm w.tt := haux w (by simp)
   have haux_ws : ∀ u ∈ ws, u.aux = zai false fm u.tt := fun u hu => haux u (by simp [hu])
   have hstep : zda (1 <<< t) (w :: ws) z1 z2 k =
     Bool.rec (motive := fun _ => Bool)
       (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
         st (Nat.lor z1 w.aux) fun z1' => zda (1 <<< t) ws z1' z2' k)
       (zda (1 <<< t) ws z1 z2 k)
       (Nat.beq (Nat.land w.tt (1 <<< t)) 0) := rfl
   simp only [hstep, bR, za7]
   cases hwt : w.tt.testBit t with
   | false =>
     simp only [Bool.not_false, Bool.cond_true]
     obtain ⟨z1', z2', heq, hz1, hz2⟩ := ih haux_ws hnd.2 z1 z2 k
     refine ⟨z1', z2', heq, fun f => ?_, fun f => ?_⟩
     · rw [hz1]; constructor
       · rintro (h | ⟨hf, u, hu, hs⟩)
         · exact Or.inl h
         · exact Or.inr ⟨hf, u, by simp [hu], hs⟩
       · rintro (h | ⟨hf, u, hu, hs⟩)
         · exact Or.inl h
         · rcases List.mem_cons.1 hu with rfl | hu
           · exact absurd hs.1 (by simp [hwt])
           · exact Or.inr ⟨hf, u, hu, hs⟩
     · rw [hz2]; constructor
       · rintro (h | ⟨h1, hf, u, hu, hs⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
         · exact Or.inl h
         · exact Or.inr (Or.inl ⟨h1, hf, u, by simp [hu], hs⟩)
         · exact Or.inr (Or.inr ⟨hf, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
       · rintro (h | ⟨h1, hf, u, hu, hs⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
         · exact Or.inl h
         · rcases List.mem_cons.1 hu with rfl | hu
           · exact absurd hs.1 (by simp [hwt])
           · exact Or.inr (Or.inl ⟨h1, hf, u, hu, hs⟩)
         · rcases List.mem_cons.1 hu1 with rfl | hu1
           · exact absurd hs1.1 (by simp [hwt])
           · rcases List.mem_cons.1 hu2 with rfl | hu2
             · exact absurd hs2.1 (by simp [hwt])
             · exact Or.inr (Or.inr ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
   | true =>
     simp only [Bool.not_true, Bool.cond_false, zaf]
     obtain ⟨z1', z2', heq, hz1, hz2⟩ := ih haux_ws hnd.2 (Nat.lor z1 w.aux) (Nat.lor z2 (Nat.land z1 w.aux)) k
     have hwaux : ∀ f, w.aux.testBit f = true ↔ fm.testBit f = true ∧ Sep w.tt t f := by
       intro f; rw [haux_w, zbc]; simp [Sep, hwt]
     refine ⟨z1', z2', heq, fun f => ?_, fun f => ?_⟩
     · rw [hz1]; change (z1 ||| w.aux).testBit f = true ∨ _ ↔ _
       rw [Nat.testBit_or, Bool.or_eq_true, hwaux]
       constructor
       · rintro ((h | ⟨hf, hs⟩) | ⟨hf, u, hu, hs⟩)
         · exact Or.inl h
         · exact Or.inr ⟨hf, w, by simp, hs⟩
         · exact Or.inr ⟨hf, u, by simp [hu], hs⟩
       · rintro (h | ⟨hf, u, hu, hs⟩)
         · exact Or.inl (Or.inl h)
         · rcases List.mem_cons.1 hu with rfl | hu
           · exact Or.inl (Or.inr ⟨hf, hs⟩)
           · exact Or.inr ⟨hf, u, hu, hs⟩
     · rw [hz2]
       change (z2 ||| (z1 &&& w.aux)).testBit f = true ∨ ((z1 ||| w.aux).testBit f = true ∧ _) ∨ _ ↔ _
       simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, hwaux]
       constructor
       · rintro ((h | ⟨h1, hf, hs⟩) | ⟨(h1 | ⟨hf, hsw⟩), hf', u, hu, hsu⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
         · exact Or.inl h
         · exact Or.inr (Or.inl ⟨h1, hf, w, by simp, hs⟩)
         · exact Or.inr (Or.inl ⟨h1, hf', u, by simp [hu], hsu⟩)
         · have hne : w.tt ≠ u.tt := fun e => hnd.1 (List.mem_map.2 ⟨u, hu, e.symm⟩)
           exact Or.inr (Or.inr ⟨hf, w, by simp, u, by simp [hu], hne, hsw, hsu⟩)
         · exact Or.inr (Or.inr ⟨hf, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
       · rintro (h | ⟨h1, hf, u, hu, hs⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
         · exact Or.inl (Or.inl h)
         · rcases List.mem_cons.1 hu with rfl | hu
           · exact Or.inl (Or.inr ⟨h1, hf, hs⟩)
           · exact Or.inr (Or.inl ⟨Or.inl h1, hf, u, hu, hs⟩)
         · rcases List.mem_cons.1 hu1 with e1 | hu1'
           · subst e1
             rcases List.mem_cons.1 hu2 with e2 | hu2'
             · subst e2; exact absurd rfl hne
             · exact Or.inr (Or.inl ⟨Or.inr ⟨hf, hs1⟩, hf, u2, hu2', hs2⟩)
           · rcases List.mem_cons.1 hu2 with e2 | hu2'
             · subst e2; exact Or.inr (Or.inl ⟨Or.inr ⟨hf, hs2⟩, hf, u1, hu1', hs1⟩)
             · exact Or.inr (Or.inr ⟨hf, u1, hu1', u2, hu2', hne, hs1, hs2⟩)
def zet (tm fm : ℕ) (S : Finset ℕ) (Tset : Set ℕ) (ufs : List UF) : Prop :=
 (∀ u ∈ ufs, ∃ t, t ∈ Tset ∧ tm.testBit t = true ∧ u.tb = 1 <<< t ∧
   ∀ f, u.uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ w ∈ S, Uq S w t f) ∧
 (∀ t ∈ Tset, ∀ w ∈ S, ∀ f, fm.testBit f = true → Uq S w t f →
   ∃ u ∈ ufs, u.tb = 1 <<< t ∧ u.uf.testBit f = true)
lemma zdp {tm fm : ℕ} {v : List W} {S : Finset ℕ}
   (hrep : Rep v S) (haux : ∀ w ∈ v, w.aux = zai false fm w.tt)
   (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) :
   ∀ (tBits : List ℕ) (T0 : Set ℕ) (acc : List UF) (k : List UF → Bool),
   (∀ b ∈ tBits, ∃ t, tm.testBit t = true ∧ b = 1 <<< t) →
   zet tm fm S T0 acc →
   ∃ ufs, zap fm tBits v acc k = k ufs ∧
     zet tm fm S (T0 ∪ {t | (1 <<< t) ∈ tBits}) ufs := by
 intro tBits
 induction tBits with
 | nil =>
   intro T0 acc k _ hacc
   exact ⟨acc, rfl, by simpa using hacc⟩
 | cons tb rest ih =>
   intro T0 acc k hbits hacc
   obtain ⟨t, ht, rfl⟩ := hbits tb (by simp)
   have hstep : zap fm ((1 <<< t) :: rest) v acc k = zda (1 <<< t) v 0 0 (fun z1 z2 =>
     Bool.rec (motive := fun _ => Bool) false
       (st (Nat.xor fm z2) fun uf =>
         Bool.rec (motive := fun _ => Bool)
           (zap fm rest v (⟨1 <<< t, uf⟩ :: acc) k)
           (zap fm rest v acc k)
           (Nat.beq uf 0))
       (Nat.beq z1 fm)) := rfl
   obtain ⟨z1', z2', hsc, hz1, hz2⟩ := scanT_spec fm t v haux hrep.1 0 0 (fun z1 z2 =>
     Bool.rec (motive := fun _ => Bool) false
       (st (Nat.xor fm z2) fun uf =>
         Bool.rec (motive := fun _ => Bool)
           (zap fm rest v (⟨1 <<< t, uf⟩ :: acc) k)
           (zap fm rest v acc k)
           (Nat.beq uf 0))
       (Nat.beq z1 fm))
   simp only [hstep, hsc]
   have hz1_eq : z1' = fm := by
     apply Nat.eq_of_testBit_eq; intro f
     cases hf : fm.testBit f
     · cases h : z1'.testBit f
       · rfl
       · have := (hz1 f).1 h; simp [hf] at this
     · apply (hz1 f).2; right; refine ⟨hf, ?_⟩
       obtain ⟨x, hxS, hsep⟩ := hcov t f ⟨ht, hf⟩
       obtain ⟨w, hw, rfl⟩ := hrep.mem.1 hxS
       exact ⟨w, hw, hsep⟩
   have hbeq : Nat.beq z1' fm = true := hz1_eq ▸ Nat.beq_refl fm
   rw [bR, hbeq, Bool.cond_true, zaf, bR]
   set uf := Nat.xor fm z2' with huf
   have huf_bit : ∀ f, uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ w ∈ S, Uq S w t f := by
     intro f
     have hz2' : z2'.testBit f = true ↔ fm.testBit f = true ∧ ∃ w1 ∈ S, ∃ w2 ∈ S, w1 ≠ w2 ∧ Sep w1 t f ∧ Sep w2 t f := by
       rw [hz2]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_and, false_or]
       constructor
       · rintro ⟨hf, w1, hw1, w2, hw2, hne, hs1, hs2⟩
         exact ⟨hf, w1.tt, hrep.mem.2 ⟨w1, hw1, rfl⟩, w2.tt, hrep.mem.2 ⟨w2, hw2, rfl⟩, hne, hs1, hs2⟩
       · rintro ⟨hf, x1, hx1, x2, hx2, hne, hs1, hs2⟩
         obtain ⟨w1, hw1, rfl⟩ := hrep.mem.1 hx1
         obtain ⟨w2, hw2, rfl⟩ := hrep.mem.1 hx2
         exact ⟨hf, w1, hw1, w2, hw2, hne, hs1, hs2⟩
     change (fm ^^^ z2').testBit f = true ↔ _
     rw [Nat.testBit_xor]
     cases hf : fm.testBit f
     · simp only [Bool.false_xor]
       constructor
       · intro h; exact absurd ((hz2'.1 h).1) (by simp [hf])
       · rintro ⟨h, _⟩; exact absurd h (by simp)
     · simp only [Bool.true_xor, Bool.not_eq_true']
       constructor
       · intro h
         refine ⟨trivial, ?_⟩
         obtain ⟨w, hwS, hsw⟩ := hcov t f ⟨ht, hf⟩
         refine ⟨w, hwS, hsw, fun x hxS hne hsx => ?_⟩
         have : z2'.testBit f = true := hz2'.2 ⟨hf, x, hxS, w, hwS, hne, hsx, hsw⟩
         rw [this] at h; simp at h
       · rintro ⟨_, w, hwS, huq⟩
         cases h : z2'.testBit f
         · rfl
         · obtain ⟨_, x1, hx1, x2, hx2, hne, hs1, hs2⟩ := hz2'.1 h
           by_cases e1 : x1 = w
           · subst e1; exact absurd hs2 (huq.2 x2 hx2 hne.symm)
           · exact absurd hs1 (huq.2 x1 hx1 e1)
   have hrest_bits : ∀ b ∈ rest, ∃ t, tm.testBit t = true ∧ b = 1 <<< t := fun b hb => hbits b (by simp [hb])
   have hunion : (T0 ∪ {t}) ∪ {t' | (1 <<< t') ∈ rest} = T0 ∪ {t' | (1 <<< t') ∈ (1 <<< t) :: rest} := by
     ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
     have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
       constructor
       · intro he
         have := congrArg (fun n => n.testBit a) he
         rw [za2, za2] at this
         simpa using this
       · rintro rfl; rfl
     rw [inj_shl]; tauto
   cases h0 : Nat.beq uf 0 with
   | true =>
     have huf0 : uf = 0 := Nat.eq_of_beq_eq_true h0
     simp only [Bool.cond_true]
     have hacc' : zet tm fm S (T0 ∪ {t}) acc := by
       refine ⟨fun u hu => ?_, fun t' ht' w hw f hf huq => ?_⟩
       · obtain ⟨t', ht0, htm', htb, hspec⟩ := hacc.1 u hu
         exact ⟨t', Or.inl ht0, htm', htb, hspec⟩
       · rcases ht' with ht0 | rfl
         · exact hacc.2 t' ht0 w hw f hf huq
         · have := (huf_bit f).2 ⟨hf, w, hw, huq⟩
           rw [huf0, Nat.zero_testBit] at this; simp at this
     obtain ⟨ufs, heq, hok⟩ := ih (T0 ∪ {t}) acc k hrest_bits hacc'
     exact ⟨ufs, heq, hunion ▸ hok⟩
   | false =>
     simp only [Bool.cond_false]
     have hacc' : zet tm fm S (T0 ∪ {t}) (⟨1 <<< t, uf⟩ :: acc) := by
       refine ⟨fun u hu => ?_, fun t' ht' w hw f hf huq => ?_⟩
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact ⟨t, Or.inr rfl, ht, rfl, huf_bit⟩
         · obtain ⟨t', ht0, htm', htb, hspec⟩ := hacc.1 u hu
           exact ⟨t', Or.inl ht0, htm', htb, hspec⟩
       · rcases ht' with ht0 | rfl
         · obtain ⟨u, hu, htb, hbit⟩ := hacc.2 t' ht0 w hw f hf huq
           exact ⟨u, by simp [hu], htb, hbit⟩
         · exact ⟨⟨1 <<< t', uf⟩, List.mem_cons_self, rfl, (huf_bit f).2 ⟨hf, w, hw, huq⟩⟩
     obtain ⟨ufs, heq, hok⟩ := ih (T0 ∪ {t}) (⟨1 <<< t, uf⟩ :: acc) k hrest_bits hacc'
     exact ⟨ufs, heq, hunion ▸ hok⟩
lemma zef {tm fm : ℕ} {S : Finset ℕ} {w : W} (_hwS : w.tt ∈ S)
   (haux : w.aux = zai false fm w.tt) :
   ∀ (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool),
   (∀ u ∈ ufs, ∃ t, tm.testBit t = true ∧ u.tb = 1 <<< t ∧
     ∀ f, u.uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ z ∈ S, Uq S z t f) →
   ∃ x' y', zb1 w.tt w.aux ufs x y k = k x' y' ∧
     (∀ t, x'.testBit t = true ↔ x.testBit t = true ∨ ∃ u ∈ ufs, u.tb = 1 <<< t ∧ ∃ f, u.uf.testBit f = true ∧ Sep w.tt t f) ∧
     (∀ f, y'.testBit f = true ↔ y.testBit f = true ∨ ∃ u ∈ ufs, ∃ t, u.tb = 1 <<< t ∧ u.uf.testBit f = true ∧ Sep w.tt t f) := by
 intro ufs
 induction ufs with
 | nil =>
   intro x y k _; exact ⟨x, y, rfl, fun t => by simp, fun f => by simp⟩
 | cons u us ih =>
   intro x y k hufs
   obtain ⟨tu, htu, hutb, huspec⟩ := hufs u (by simp)
   have hstep : zb1 w.tt w.aux (u :: us) x y k = Bool.rec (motive := fun _ => Bool)
     (st (Nat.land u.uf w.aux) fun uniq =>
       Bool.rec (motive := fun _ => Bool)
         (st (Nat.lor x u.tb) fun x' => st (Nat.lor y uniq) fun y' => zb1 w.tt w.aux us x' y' k)
         (zb1 w.tt w.aux us x y k)
         (Nat.beq uniq 0))
     (zb1 w.tt w.aux us x y k)
     (Nat.beq (Nat.land w.tt u.tb) 0) := rfl
   simp only [hstep, bR, hutb, za7]
   have hrest : ∀ u' ∈ us, ∃ t, tm.testBit t = true ∧ u'.tb = 1 <<< t ∧
       ∀ f, u'.uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ z ∈ S, Uq S z t f := fun u' hu' => hufs u' (by simp [hu'])
   have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
     constructor
     · intro he; have := congrArg (fun n => n.testBit a) he; rw [za2, za2] at this; simpa using this
     · rintro rfl; rfl
   cases hwt : w.tt.testBit tu with
   | false =>
     simp only [Bool.not_false, Bool.cond_true]
     obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
     refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
     · rw [hx]; constructor
       · rintro (h | ⟨u', hu', htb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], htb', hsep⟩]
       · rintro (h | ⟨u', hu', htb', f, huf, hsep⟩)
         · exact Or.inl h
         · rcases List.mem_cons.1 hu' with rfl | hu'
           · rw [hutb, inj_shl] at htb'; subst htb'; exact absurd hsep.1 (by simp [hwt])
           · exact Or.inr ⟨u', hu', htb', f, huf, hsep⟩
     · rw [hy]; constructor
       · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], t', htb', huf, hsep⟩]
       · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩)
         · exact Or.inl h
         · rcases List.mem_cons.1 hu' with rfl | hu'
           · rw [hutb, inj_shl] at htb'; subst htb'; exact absurd hsep.1 (by simp [hwt])
           · exact Or.inr ⟨u', hu', t', htb', huf, hsep⟩
   | true =>
     simp only [Bool.not_true, Bool.cond_false, zaf]
     set uniq := Nat.land u.uf w.aux
     have huniq_bit : ∀ f, uniq.testBit f = true ↔ u.uf.testBit f = true ∧ Sep w.tt tu f := by
       intro f; change (u.uf &&& w.aux).testBit f = true ↔ _
       rw [Nat.testBit_and, haux, zbc]
       simp only [Bool.and_eq_true, Bool.not_eq_true', Sep, hwt, true_and]
       constructor
       · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
       · rintro ⟨h1, h3⟩; exact ⟨h1, (huspec f).1 h1 |>.1, h3⟩
     cases h0 : Nat.beq uniq 0 with
     | true =>
       have hu0 : uniq = 0 := Nat.eq_of_beq_eq_true h0
       simp only [Bool.cond_true]
       obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
       refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
       · rw [hx]; constructor
         · rintro (h | ⟨u', hu', htb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], htb', hsep⟩]
         · rintro (h | ⟨u', hu', htb', f, huf, hsep⟩)
           · exact Or.inl h
           · rcases List.mem_cons.1 hu' with rfl | hu'
             · rw [hutb, inj_shl] at htb'; subst htb'
               have := (huniq_bit f).2 ⟨huf, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
             · exact Or.inr ⟨u', hu', htb', f, huf, hsep⟩
       · rw [hy]; constructor
         · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], t', htb', huf, hsep⟩]
         · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩)
           · exact Or.inl h
           · rcases List.mem_cons.1 hu' with rfl | hu'
             · rw [hutb, inj_shl] at htb'; subst htb'
               have := (huniq_bit f).2 ⟨huf, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
             · exact Or.inr ⟨u', hu', t', htb', huf, hsep⟩
     | false =>
       have hne0 : uniq ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
       have hexF : ∃ f, uniq.testBit f = true := by
         by_contra hc; push Not at hc
         apply hne0; apply Nat.eq_of_testBit_eq; intro f
         rw [Nat.zero_testBit]; cases h : uniq.testBit f
         · rfl
         · exact absurd h (hc f)
       simp only [Bool.cond_false]
       obtain ⟨x', y', heq, hx, hy⟩ := ih (Nat.lor x (1 <<< tu)) (Nat.lor y uniq) k hrest
       refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
       · rw [hx]; change (x ||| (1 <<< tu)).testBit t = true ∨ _ ↔ _
         rw [Nat.testBit_or, Bool.or_eq_true, za2, decide_eq_true_eq]
         constructor
         · rintro ((h | rfl) | ⟨u', hu', htb', hsep⟩)
           · exact Or.inl h
           · obtain ⟨f, hf⟩ := hexF
             exact Or.inr ⟨u, by simp, hutb, f, (huniq_bit f).1 hf⟩
           · exact Or.inr ⟨u', by simp [hu'], htb', hsep⟩
         · rintro (h | ⟨u', hu', htb', f, huf, hsep⟩)
           · exact Or.inl (Or.inl h)
           · rcases List.mem_cons.1 hu' with rfl | hu'
             · rw [hutb, inj_shl] at htb'; exact Or.inl (Or.inr htb'.symm)
             · exact Or.inr ⟨u', hu', htb', f, huf, hsep⟩
       · rw [hy]; change (y ||| uniq).testBit f = true ∨ _ ↔ _
         rw [Nat.testBit_or, Bool.or_eq_true, huniq_bit]
         constructor
         · rintro ((h | ⟨huf, hsep⟩) | ⟨u', hu', t', htb', huf, hsep⟩)
           · exact Or.inl h
           · exact Or.inr ⟨u, by simp, tu, hutb, huf, hsep⟩
           · exact Or.inr ⟨u', by simp [hu'], t', htb', huf, hsep⟩
         · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩)
           · exact Or.inl (Or.inl h)
           · rcases List.mem_cons.1 hu' with rfl | hu'
             · rw [hutb, inj_shl] at htb'; subst htb'; exact Or.inl (Or.inr ⟨huf, hsep⟩)
             · exact Or.inr ⟨u', hu', t', htb', huf, hsep⟩
lemma scanF_spec (tm f : ℕ) (v : List W) (haux : ∀ w ∈ v, w.aux = zai true tm w.tt)
   (hnd : (v.map W.tt).Nodup) :
   ∀ (o1 o2 : ℕ) (k : ℕ → ℕ → Bool),
   ∃ o1' o2', zdb (1 <<< f) v o1 o2 k = k o1' o2' ∧
     (∀ t, o1'.testBit t = true ↔ o1.testBit t = true ∨ (tm.testBit t = true ∧ ∃ w ∈ v, Sep w.tt t f)) ∧
     (∀ t, o2'.testBit t = true ↔ o2.testBit t = true ∨
       (o1.testBit t = true ∧ tm.testBit t = true ∧ ∃ w ∈ v, Sep w.tt t f) ∨
       (tm.testBit t = true ∧ ∃ w1 ∈ v, ∃ w2 ∈ v, w1.tt ≠ w2.tt ∧ Sep w1.tt t f ∧ Sep w2.tt t f)) := by
 induction v with
 | nil => intro o1 o2 k; exact ⟨o1, o2, rfl, fun t => by simp, fun t => by simp⟩
 | cons w ws ih =>
   intro o1 o2 k
   rw [List.map_cons, List.nodup_cons] at hnd
   have haux_w : w.aux = zai true tm w.tt := haux w (by simp)
   have haux_ws : ∀ u ∈ ws, u.aux = zai true tm u.tt := fun u hu => haux u (by simp [hu])
   have hstep : zdb (1 <<< f) (w :: ws) o1 o2 k = Bool.rec (motive := fun _ => Bool)
     (zdb (1 <<< f) ws o1 o2 k)
     (st (Nat.lor o2 (Nat.land o1 w.aux)) fun o2' =>
       st (Nat.lor o1 w.aux) fun o1' => zdb (1 <<< f) ws o1' o2' k)
     (Nat.beq (Nat.land w.tt (1 <<< f)) 0) := rfl
   simp only [hstep, bR, za7]
   cases hwf : w.tt.testBit f with
   | true =>
     simp only [Bool.not_true, Bool.cond_false]
     obtain ⟨o1', o2', heq, ho1, ho2⟩ := ih haux_ws hnd.2 o1 o2 k
     refine ⟨o1', o2', heq, fun t => ?_, fun t => ?_⟩
     · rw [ho1]; constructor
       · rintro (h | ⟨ht, u, hu, hs⟩); exacts [Or.inl h, Or.inr ⟨ht, u, by simp [hu], hs⟩]
       · rintro (h | ⟨ht, u, hu, hs⟩)
         · exact Or.inl h
         · rcases List.mem_cons.1 hu with rfl | hu
           · exact absurd hs.2 (by simp [hwf])
           · exact Or.inr ⟨ht, u, hu, hs⟩
     · rw [ho2]; constructor
       · rintro (h | ⟨h1, ht, u, hu, hs⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
         · exact Or.inl h
         · exact Or.inr (Or.inl ⟨h1, ht, u, by simp [hu], hs⟩)
         · exact Or.inr (Or.inr ⟨ht, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
       · rintro (h | ⟨h1, ht, u, hu, hs⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
         · exact Or.inl h
         · rcases List.mem_cons.1 hu with rfl | hu
           · exact absurd hs.2 (by simp [hwf])
           · exact Or.inr (Or.inl ⟨h1, ht, u, hu, hs⟩)
         · rcases List.mem_cons.1 hu1 with rfl | hu1
           · exact absurd hs1.2 (by simp [hwf])
           · rcases List.mem_cons.1 hu2 with rfl | hu2
             · exact absurd hs2.2 (by simp [hwf])
             · exact Or.inr (Or.inr ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
   | false =>
     simp only [Bool.not_false, Bool.cond_true, zaf]
     obtain ⟨o1', o2', heq, ho1, ho2⟩ := ih haux_ws hnd.2 (Nat.lor o1 w.aux) (Nat.lor o2 (Nat.land o1 w.aux)) k
     have hwaux : ∀ t, w.aux.testBit t = true ↔ tm.testBit t = true ∧ Sep w.tt t f := by
       intro t; rw [haux_w, zbi]; simp [Sep, hwf, and_comm]
     refine ⟨o1', o2', heq, fun t => ?_, fun t => ?_⟩
     · rw [ho1]; change (o1 ||| w.aux).testBit t = true ∨ _ ↔ _
       rw [Nat.testBit_or, Bool.or_eq_true, hwaux]
       constructor
       · rintro ((h | ⟨ht, hs⟩) | ⟨ht, u, hu, hs⟩)
         · exact Or.inl h
         · exact Or.inr ⟨ht, w, by simp, hs⟩
         · exact Or.inr ⟨ht, u, by simp [hu], hs⟩
       · rintro (h | ⟨ht, u, hu, hs⟩)
         · exact Or.inl (Or.inl h)
         · rcases List.mem_cons.1 hu with rfl | hu
           · exact Or.inl (Or.inr ⟨ht, hs⟩)
           · exact Or.inr ⟨ht, u, hu, hs⟩
     · rw [ho2]
       change (o2 ||| (o1 &&& w.aux)).testBit t = true ∨ ((o1 ||| w.aux).testBit t = true ∧ _) ∨ _ ↔ _
       simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, hwaux]
       constructor
       · rintro ((h | ⟨h1, ht, hs⟩) | ⟨(h1 | ⟨ht, hsw⟩), ht', u, hu, hsu⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
         · exact Or.inl h
         · exact Or.inr (Or.inl ⟨h1, ht, w, by simp, hs⟩)
         · exact Or.inr (Or.inl ⟨h1, ht', u, by simp [hu], hsu⟩)
         · have hne : w.tt ≠ u.tt := fun e => hnd.1 (List.mem_map.2 ⟨u, hu, e.symm⟩)
           exact Or.inr (Or.inr ⟨ht, w, by simp, u, by simp [hu], hne, hsw, hsu⟩)
         · exact Or.inr (Or.inr ⟨ht, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
       · rintro (h | ⟨h1, ht, u, hu, hs⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
         · exact Or.inl (Or.inl h)
         · rcases List.mem_cons.1 hu with rfl | hu
           · exact Or.inl (Or.inr ⟨h1, ht, hs⟩)
           · exact Or.inr (Or.inl ⟨Or.inl h1, ht, u, hu, hs⟩)
         · rcases List.mem_cons.1 hu1 with e1 | hu1'
           · subst e1
             rcases List.mem_cons.1 hu2 with e2 | hu2'
             · subst e2; exact absurd rfl hne
             · exact Or.inr (Or.inl ⟨Or.inr ⟨ht, hs1⟩, ht, u2, hu2', hs2⟩)
           · rcases List.mem_cons.1 hu2 with e2 | hu2'
             · subst e2; exact Or.inr (Or.inl ⟨Or.inr ⟨ht, hs2⟩, ht, u1, hu1', hs1⟩)
             · exact Or.inr (Or.inr ⟨ht, u1, hu1', u2, hu2', hne, hs1, hs2⟩)
def zeu (tm fm : ℕ) (S : Finset ℕ) (Fset : Set ℕ) (ufs : List UF) : Prop :=
 (∀ u ∈ ufs, ∃ f, f ∈ Fset ∧ fm.testBit f = true ∧ u.tb = 1 <<< f ∧
   ∀ t, u.uf.testBit t = true ↔ tm.testBit t = true ∧ ∃ w ∈ S, Uq S w t f) ∧
 (∀ f ∈ Fset, ∀ w ∈ S, ∀ t, tm.testBit t = true → Uq S w t f →
   ∃ u ∈ ufs, u.tb = 1 <<< f ∧ u.uf.testBit t = true)
lemma zdq {tm fm : ℕ} {v : List W} {S : Finset ℕ}
   (hrep : Rep v S) (haux : ∀ w ∈ v, w.aux = zai true tm w.tt)
   (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) :
   ∀ (fBits : List ℕ) (F0 : Set ℕ) (acc : List UF) (k : List UF → Bool),
   (∀ b ∈ fBits, ∃ f, fm.testBit f = true ∧ b = 1 <<< f) →
   zeu tm fm S F0 acc →
   ∃ ufs, zaq tm fBits v acc k = k ufs ∧
     zeu tm fm S (F0 ∪ {f | (1 <<< f) ∈ fBits}) ufs := by
 intro fBits
 induction fBits with
 | nil => intro F0 acc k _ hacc; exact ⟨acc, rfl, by simpa using hacc⟩
 | cons fb rest ih =>
   intro F0 acc k hbits hacc
   obtain ⟨f, hf, rfl⟩ := hbits fb (by simp)
   have hstep : zaq tm ((1 <<< f) :: rest) v acc k = zdb (1 <<< f) v 0 0 (fun o1 o2 =>
     Bool.rec (motive := fun _ => Bool) false
       (st (Nat.xor tm o2) fun ut =>
         Bool.rec (motive := fun _ => Bool)
           (zaq tm rest v (⟨1 <<< f, ut⟩ :: acc) k)
           (zaq tm rest v acc k)
           (Nat.beq ut 0))
       (Nat.beq o1 tm)) := rfl
   obtain ⟨o1', o2', hsc, ho1, ho2⟩ := scanF_spec tm f v haux hrep.1 0 0 (fun o1 o2 =>
     Bool.rec (motive := fun _ => Bool) false
       (st (Nat.xor tm o2) fun ut =>
         Bool.rec (motive := fun _ => Bool)
           (zaq tm rest v (⟨1 <<< f, ut⟩ :: acc) k)
           (zaq tm rest v acc k)
           (Nat.beq ut 0))
       (Nat.beq o1 tm))
   simp only [hstep, hsc]
   have ho1_eq : o1' = tm := by
     apply Nat.eq_of_testBit_eq; intro t
     cases ht : tm.testBit t
     · cases h : o1'.testBit t
       · rfl
       · have := (ho1 t).1 h; simp [ht] at this
     · apply (ho1 t).2; right; refine ⟨ht, ?_⟩
       obtain ⟨x, hxS, hsep⟩ := hcov t f ⟨ht, hf⟩
       obtain ⟨w, hw, rfl⟩ := hrep.mem.1 hxS
       exact ⟨w, hw, hsep⟩
   have hbeq : Nat.beq o1' tm = true := ho1_eq ▸ Nat.beq_refl tm
   rw [bR, hbeq, Bool.cond_true, zaf, bR]
   set ut := Nat.xor tm o2' with hut
   have hut_bit : ∀ t, ut.testBit t = true ↔ tm.testBit t = true ∧ ∃ w ∈ S, Uq S w t f := by
     intro t
     have ho2' : o2'.testBit t = true ↔ tm.testBit t = true ∧ ∃ w1 ∈ S, ∃ w2 ∈ S, w1 ≠ w2 ∧ Sep w1 t f ∧ Sep w2 t f := by
       rw [ho2]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_and, false_or]
       constructor
       · rintro ⟨ht, w1, hw1, w2, hw2, hne, hs1, hs2⟩
         exact ⟨ht, w1.tt, hrep.mem.2 ⟨w1, hw1, rfl⟩, w2.tt, hrep.mem.2 ⟨w2, hw2, rfl⟩, hne, hs1, hs2⟩
       · rintro ⟨ht, x1, hx1, x2, hx2, hne, hs1, hs2⟩
         obtain ⟨w1, hw1, rfl⟩ := hrep.mem.1 hx1
         obtain ⟨w2, hw2, rfl⟩ := hrep.mem.1 hx2
         exact ⟨ht, w1, hw1, w2, hw2, hne, hs1, hs2⟩
     change (tm ^^^ o2').testBit t = true ↔ _
     rw [Nat.testBit_xor]
     cases ht : tm.testBit t
     · simp only [Bool.false_xor]
       constructor
       · intro h; exact absurd ((ho2'.1 h).1) (by simp [ht])
       · rintro ⟨h, _⟩; exact absurd h (by simp)
     · simp only [Bool.true_xor, Bool.not_eq_true']
       constructor
       · intro h
         refine ⟨trivial, ?_⟩
         obtain ⟨w, hwS, hsw⟩ := hcov t f ⟨ht, hf⟩
         refine ⟨w, hwS, hsw, fun x hxS hne hsx => ?_⟩
         have : o2'.testBit t = true := ho2'.2 ⟨ht, x, hxS, w, hwS, hne, hsx, hsw⟩
         rw [this] at h; simp at h
       · rintro ⟨_, w, hwS, huq⟩
         cases h : o2'.testBit t
         · rfl
         · obtain ⟨_, x1, hx1, x2, hx2, hne, hs1, hs2⟩ := ho2'.1 h
           by_cases e1 : x1 = w
           · subst e1; exact absurd hs2 (huq.2 x2 hx2 hne.symm)
           · exact absurd hs1 (huq.2 x1 hx1 e1)
   have hrest_bits : ∀ b ∈ rest, ∃ f, fm.testBit f = true ∧ b = 1 <<< f := fun b hb => hbits b (by simp [hb])
   have hunion : (F0 ∪ {f}) ∪ {f' | (1 <<< f') ∈ rest} = F0 ∪ {f' | (1 <<< f') ∈ (1 <<< f) :: rest} := by
     ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
     have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
       constructor
       · intro he; have := congrArg (fun n => n.testBit a) he; rw [za2, za2] at this; simpa using this
       · rintro rfl; rfl
     rw [inj_shl]; tauto
   cases h0 : Nat.beq ut 0 with
   | true =>
     have hut0 : ut = 0 := Nat.eq_of_beq_eq_true h0
     simp only [Bool.cond_true]
     have hacc' : zeu tm fm S (F0 ∪ {f}) acc := by
       refine ⟨fun u hu => ?_, fun f' hf' w hw t ht huq => ?_⟩
       · obtain ⟨f', hf0, hfm', htb, hspec⟩ := hacc.1 u hu
         exact ⟨f', Or.inl hf0, hfm', htb, hspec⟩
       · rcases hf' with hf0 | rfl
         · exact hacc.2 f' hf0 w hw t ht huq
         · have := (hut_bit t).2 ⟨ht, w, hw, huq⟩
           rw [hut0, Nat.zero_testBit] at this; simp at this
     obtain ⟨ufs, heq, hok⟩ := ih (F0 ∪ {f}) acc k hrest_bits hacc'
     exact ⟨ufs, heq, hunion ▸ hok⟩
   | false =>
     simp only [Bool.cond_false]
     have hacc' : zeu tm fm S (F0 ∪ {f}) (⟨1 <<< f, ut⟩ :: acc) := by
       refine ⟨fun u hu => ?_, fun f' hf' w hw t ht huq => ?_⟩
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact ⟨f, Or.inr rfl, hf, rfl, hut_bit⟩
         · obtain ⟨f', hf0, hfm', htb, hspec⟩ := hacc.1 u hu
           exact ⟨f', Or.inl hf0, hfm', htb, hspec⟩
       · rcases hf' with hf0 | rfl
         · obtain ⟨u, hu, htb, hbit⟩ := hacc.2 f' hf0 w hw t ht huq
           exact ⟨u, by simp [hu], htb, hbit⟩
         · exact ⟨⟨1 <<< f', ut⟩, List.mem_cons_self, rfl, (hut_bit t).2 ⟨ht, w, hw, huq⟩⟩
     obtain ⟨ufs, heq, hok⟩ := ih (F0 ∪ {f}) (⟨1 <<< f, ut⟩ :: acc) k hrest_bits hacc'
     exact ⟨ufs, heq, hunion ▸ hok⟩
lemma zeg {tm fm : ℕ} {S : Finset ℕ} {w : W} (_hwS : w.tt ∈ S)
   (haux : w.aux = zai true tm w.tt) :
   ∀ (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool),
   (∀ u ∈ ufs, ∃ f, fm.testBit f = true ∧ u.tb = 1 <<< f ∧
     ∀ t, u.uf.testBit t = true ↔ tm.testBit t = true ∧ ∃ z ∈ S, Uq S z t f) →
   ∃ x' y', zb2 w.tt w.aux ufs x y k = k x' y' ∧
     (∀ t, x'.testBit t = true ↔ x.testBit t = true ∨ ∃ u ∈ ufs, ∃ f, u.tb = 1 <<< f ∧ u.uf.testBit t = true ∧ Sep w.tt t f) ∧
     (∀ f, y'.testBit f = true ↔ y.testBit f = true ∨ ∃ u ∈ ufs, u.tb = 1 <<< f ∧ ∃ t, u.uf.testBit t = true ∧ Sep w.tt t f) := by
 intro ufs
 induction ufs with
 | nil => intro x y k _; exact ⟨x, y, rfl, fun t => by simp, fun f => by simp⟩
 | cons u us ih =>
   intro x y k hufs
   obtain ⟨fu, hfu, hufb, huspec⟩ := hufs u (by simp)
   have hstep : zb2 w.tt w.aux (u :: us) x y k = Bool.rec (motive := fun _ => Bool)
     (zb2 w.tt w.aux us x y k)
     (st (Nat.land u.uf w.aux) fun uniq =>
       Bool.rec (motive := fun _ => Bool)
         (st (Nat.lor x uniq) fun x' => st (Nat.lor y u.tb) fun y' => zb2 w.tt w.aux us x' y' k)
         (zb2 w.tt w.aux us x y k)
         (Nat.beq uniq 0))
     (Nat.beq (Nat.land w.tt u.tb) 0) := rfl
   simp only [hstep, bR, hufb, za7]
   have hrest : ∀ u' ∈ us, ∃ f, fm.testBit f = true ∧ u'.tb = 1 <<< f ∧
       ∀ t, u'.uf.testBit t = true ↔ tm.testBit t = true ∧ ∃ z ∈ S, Uq S z t f := fun u' hu' => hufs u' (by simp [hu'])
   have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
     constructor
     · intro he; have := congrArg (fun n => n.testBit a) he; rw [za2, za2] at this; simpa using this
     · rintro rfl; rfl
   cases hwf : w.tt.testBit fu with
   | true =>
     simp only [Bool.not_true, Bool.cond_false]
     obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
     refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
     · rw [hx]; constructor
       · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], f', hfb', hut, hsep⟩]
       · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩)
         · exact Or.inl h
         · rcases List.mem_cons.1 hu' with rfl | hu'
           · rw [hufb, inj_shl] at hfb'; subst hfb'; exact absurd hsep.2 (by simp [hwf])
           · exact Or.inr ⟨u', hu', f', hfb', hut, hsep⟩
     · rw [hy]; constructor
       · rintro (h | ⟨u', hu', hfb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], hfb', hsep⟩]
       · rintro (h | ⟨u', hu', hfb', t, hut, hsep⟩)
         · exact Or.inl h
         · rcases List.mem_cons.1 hu' with rfl | hu'
           · rw [hufb, inj_shl] at hfb'; subst hfb'; exact absurd hsep.2 (by simp [hwf])
           · exact Or.inr ⟨u', hu', hfb', t, hut, hsep⟩
   | false =>
     simp only [Bool.not_false, Bool.cond_true, zaf]
     set uniq := Nat.land u.uf w.aux
     have huniq_bit : ∀ t, uniq.testBit t = true ↔ u.uf.testBit t = true ∧ Sep w.tt t fu := by
       intro t; change (u.uf &&& w.aux).testBit t = true ↔ _
       rw [Nat.testBit_and, haux, zbi]
       simp only [Bool.and_eq_true, Sep, hwf, and_true]
       constructor
       · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
       · rintro ⟨h1, h2⟩; exact ⟨h1, h2, (huspec t).1 h1 |>.1⟩
     cases h0 : Nat.beq uniq 0 with
     | true =>
       have hu0 : uniq = 0 := Nat.eq_of_beq_eq_true h0
       simp only [Bool.cond_true]
       obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
       refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
       · rw [hx]; constructor
         · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], f', hfb', hut, hsep⟩]
         · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩)
           · exact Or.inl h
           · rcases List.mem_cons.1 hu' with rfl | hu'
             · rw [hufb, inj_shl] at hfb'; subst hfb'
               have := (huniq_bit t).2 ⟨hut, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
             · exact Or.inr ⟨u', hu', f', hfb', hut, hsep⟩
       · rw [hy]; constructor
         · rintro (h | ⟨u', hu', hfb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], hfb', hsep⟩]
         · rintro (h | ⟨u', hu', hfb', t, hut, hsep⟩)
           · exact Or.inl h
           · rcases List.mem_cons.1 hu' with rfl | hu'
             · rw [hufb, inj_shl] at hfb'; subst hfb'
               have := (huniq_bit t).2 ⟨hut, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
             · exact Or.inr ⟨u', hu', hfb', t, hut, hsep⟩
     | false =>
       have hne0 : uniq ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
       have hexT : ∃ t, uniq.testBit t = true := by
         by_contra hc; push Not at hc
         apply hne0; apply Nat.eq_of_testBit_eq; intro t
         rw [Nat.zero_testBit]; cases h : uniq.testBit t
         · rfl
         · exact absurd h (hc t)
       simp only [Bool.cond_false]
       obtain ⟨x', y', heq, hx, hy⟩ := ih (Nat.lor x uniq) (Nat.lor y (1 <<< fu)) k hrest
       refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
       · rw [hx]; change (x ||| uniq).testBit t = true ∨ _ ↔ _
         rw [Nat.testBit_or, Bool.or_eq_true, huniq_bit]
         constructor
         · rintro ((h | ⟨hut, hsep⟩) | ⟨u', hu', f', hfb', hut, hsep⟩)
           · exact Or.inl h
           · exact Or.inr ⟨u, by simp, fu, hufb, hut, hsep⟩
           · exact Or.inr ⟨u', by simp [hu'], f', hfb', hut, hsep⟩
         · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩)
           · exact Or.inl (Or.inl h)
           · rcases List.mem_cons.1 hu' with rfl | hu'
             · rw [hufb, inj_shl] at hfb'; subst hfb'; exact Or.inl (Or.inr ⟨hut, hsep⟩)
             · exact Or.inr ⟨u', hu', f', hfb', hut, hsep⟩
       · rw [hy]; change (y ||| (1 <<< fu)).testBit f = true ∨ _ ↔ _
         rw [Nat.testBit_or, Bool.or_eq_true, za2, decide_eq_true_eq]
         constructor
         · rintro ((h | rfl) | ⟨u', hu', hfb', hsep⟩)
           · exact Or.inl h
           · obtain ⟨t, ht⟩ := hexT
             exact Or.inr ⟨u, by simp, hufb, t, (huniq_bit t).1 ht⟩
           · exact Or.inr ⟨u', by simp [hu'], hfb', hsep⟩
         · rintro (h | ⟨u', hu', hfb', t, hut, hsep⟩)
           · exact Or.inl (Or.inl h)
           · rcases List.mem_cons.1 hu' with rfl | hu'
             · rw [hufb, inj_shl] at hfb'; exact Or.inl (Or.inr hfb'.symm)
             · exact Or.inr ⟨u', hu', hfb', t, hut, hsep⟩
lemma mkXsT_spec {tm fm : ℕ} {S : Finset ℕ} {ufs : List UF}
   (hufs : zet tm fm S {t | tm.testBit t = true} ufs) :
   ∀ (v : List W) (k : List X → Bool),
   (∀ w ∈ v, w.tt ∈ S ∧ w.aux = zai false fm w.tt) →
   ∃ xs, ze7 ufs v k = k xs ∧ xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
 intro v
 induction v with
 | nil => intro k _; exact ⟨[], rfl, rfl, by simp⟩
 | cons w ws ih =>
   intro k hw
   have hw0 := hw w (by simp)
   have hstep : ze7 ufs (w :: ws) k = zb1 w.tt w.aux ufs 0 0 (fun x y => ze7 ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) := rfl
   obtain ⟨x, y, hxy, hx, hy⟩ := zef hw0.1 hw0.2 ufs 0 0 (fun x y => ze7 ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) (fun u hu => by
     obtain ⟨t, _, htm, htb, hsp⟩ := hufs.1 u hu; exact ⟨t, htm, htb, hsp⟩)
   simp only [hstep, hxy]
   obtain ⟨rest, hrest, hmap, hok⟩ := ih (fun rest => k (⟨w, x, y⟩ :: rest)) (fun u hu => hw u (by simp [hu]))
   have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
     constructor
     · intro he; have := congrArg (fun n => n.testBit a) he; rw [za2, za2] at this; simpa using this
     · rintro rfl; rfl
   have huniq_w : ∀ {t f}, (∃ z ∈ S, Uq S z t f) → Sep w.tt t f → Uq S w.tt t f := by
     rintro t f ⟨z, _, huz⟩ hsw
     by_cases e : w.tt = z
     · exact e ▸ huz
     · exact absurd hsw (huz.2 w.tt hw0.1 e)
   refine ⟨⟨w, x, y⟩ :: rest, hrest, by simp [hmap], fun a ha => ?_⟩
   rcases List.mem_cons.1 ha with rfl | ha
   · constructor
     · intro t; rw [hx]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
       constructor
       · rintro ⟨u, hu, htb, f, huf, hsep⟩
         obtain ⟨t', _, htm', htb', hsp⟩ := hufs.1 u hu
         rw [htb', inj_shl] at htb; subst htb
         obtain ⟨hf, hz⟩ := (hsp f).1 huf
         exact ⟨f, ⟨htm', hf⟩, huniq_w hz hsep⟩
       · rintro ⟨f, ⟨ht, hf⟩, huq⟩
         obtain ⟨u, hu, htb, huf⟩ := hufs.2 t ht w.tt hw0.1 f hf huq
         exact ⟨u, hu, htb, f, huf, huq.1⟩
     · intro f; rw [hy]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
       constructor
       · rintro ⟨u, hu, t, htb, huf, hsep⟩
         obtain ⟨t', _, htm', htb', hsp⟩ := hufs.1 u hu
         rw [htb', inj_shl] at htb; subst htb
         obtain ⟨hf, hz⟩ := (hsp f).1 huf
         exact ⟨t', ⟨htm', hf⟩, huniq_w hz hsep⟩
       · rintro ⟨t, ⟨ht, hf⟩, huq⟩
         obtain ⟨u, hu, htb, huf⟩ := hufs.2 t ht w.tt hw0.1 f hf huq
         exact ⟨u, hu, t, htb, huf, huq.1⟩
   · exact hok a ha
lemma mkXsF_spec {tm fm : ℕ} {S : Finset ℕ} {ufs : List UF}
   (hufs : zeu tm fm S {f | fm.testBit f = true} ufs) :
   ∀ (v : List W) (k : List X → Bool),
   (∀ w ∈ v, w.tt ∈ S ∧ w.aux = zai true tm w.tt) →
   ∃ xs, ze8 ufs v k = k xs ∧ xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
 intro v
 induction v with
 | nil => intro k _; exact ⟨[], rfl, rfl, by simp⟩
 | cons w ws ih =>
   intro k hw
   have hw0 := hw w (by simp)
   have hstep : ze8 ufs (w :: ws) k = zb2 w.tt w.aux ufs 0 0 (fun x y => ze8 ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) := rfl
   obtain ⟨x, y, hxy, hx, hy⟩ := zeg hw0.1 hw0.2 ufs 0 0 (fun x y => ze8 ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) (fun u hu => by
     obtain ⟨f, _, hfm, hfb, hsp⟩ := hufs.1 u hu; exact ⟨f, hfm, hfb, hsp⟩)
   simp only [hstep, hxy]
   obtain ⟨rest, hrest, hmap, hok⟩ := ih (fun rest => k (⟨w, x, y⟩ :: rest)) (fun u hu => hw u (by simp [hu]))
   have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
     constructor
     · intro he; have := congrArg (fun n => n.testBit a) he; rw [za2, za2] at this; simpa using this
     · rintro rfl; rfl
   have huniq_w : ∀ {t f}, (∃ z ∈ S, Uq S z t f) → Sep w.tt t f → Uq S w.tt t f := by
     rintro t f ⟨z, _, huz⟩ hsw
     by_cases e : w.tt = z
     · exact e ▸ huz
     · exact absurd hsw (huz.2 w.tt hw0.1 e)
   refine ⟨⟨w, x, y⟩ :: rest, hrest, by simp [hmap], fun a ha => ?_⟩
   rcases List.mem_cons.1 ha with rfl | ha
   · constructor
     · intro t; rw [hx]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
       constructor
       · rintro ⟨u, hu, f, hfb, hut, hsep⟩
         obtain ⟨f', _, hfm', hfb', hsp⟩ := hufs.1 u hu
         rw [hfb', inj_shl] at hfb; subst hfb
         obtain ⟨ht, hz⟩ := (hsp t).1 hut
         exact ⟨f', ⟨ht, hfm'⟩, huniq_w hz hsep⟩
       · rintro ⟨f, ⟨ht, hf⟩, huq⟩
         obtain ⟨u, hu, hfb, hut⟩ := hufs.2 f hf w.tt hw0.1 t ht huq
         exact ⟨u, hu, f, hfb, hut, huq.1⟩
     · intro f; rw [hy]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
       constructor
       · rintro ⟨u, hu, hfb, t, hut, hsep⟩
         obtain ⟨f', _, hfm', hfb', hsp⟩ := hufs.1 u hu
         rw [hfb', inj_shl] at hfb; subst hfb
         obtain ⟨ht, hz⟩ := (hsp t).1 hut
         exact ⟨t, ⟨ht, hfm'⟩, huniq_w hz hsep⟩
       · rintro ⟨t, ⟨ht, hf⟩, huq⟩
         obtain ⟨u, hu, hfb, hut⟩ := hufs.2 f hf w.tt hw0.1 t ht huq
         exact ⟨u, hu, hfb, t, hut, huq.1⟩
   · exact hok a ha
lemma zev {mz tm fm : ℕ} (hmz : mz < 2 ^ za1) (htm_eq : tm = Nat.land T mz)
   (hfm_eq : fm = Nat.xor mz tm) (mode : Bool)
   {v : List W} {S : Finset ℕ} (hrep : Rep v S)
   (haux : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt)
   (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) (k : List X → Bool) :
   ∃ xs, zdr mode (bif mode then tm else fm) (bif mode then za0 fm else za0 tm) v k = k xs ∧
     xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
 have htm_lt : tm < 2 ^ za1 := by rw [htm_eq]; exact lt_of_le_of_lt Nat.and_le_right hmz
 have hfm_lt : fm < 2 ^ za1 := by
   rw [hfm_eq]; exact Nat.xor_lt_two_pow hmz htm_lt
 cases mode with
 | false =>
   simp only [zdr, Bool.cond_false]
   have hbits : ∀ b ∈ za0 tm, ∃ t, tm.testBit t = true ∧ b = 1 <<< t := fun b hb => by
     obtain ⟨t, _, ht, rfl⟩ := (zar tm b).1 hb; exact ⟨t, ht, rfl⟩
   have hset : ∅ ∪ {t | (1 <<< t) ∈ za0 tm} = {t | tm.testBit t = true} := by
     ext t; simp only [Set.empty_union, Set.mem_ofPred_eq, zar tm]
     constructor
     · rintro ⟨i, _, hi, he⟩
       have : t = i := by
         have := congrArg (fun n => n.testBit t) he
         rw [za2, za2] at this; simpa using this
       exact this ▸ hi
     · intro ht; exact ⟨t, zbv htm_lt ht, ht, rfl⟩
   have haux' : ∀ w ∈ v, w.aux = zai false fm w.tt := haux
   obtain ⟨ufs, hbu, hok⟩ := zdp hrep haux' hcov (za0 tm) ∅ [] (fun ufs => ze7 ufs v k) hbits ⟨by simp, by simp⟩
   simp only [hbu]; rw [hset] at hok
   exact mkXsT_spec hok v k fun w hw => ⟨hrep.mem.2 ⟨w, hw, rfl⟩, haux w hw⟩
 | true =>
   simp only [zdr, Bool.cond_true]
   have hbits : ∀ b ∈ za0 fm, ∃ f, fm.testBit f = true ∧ b = 1 <<< f := fun b hb => by
     obtain ⟨f, _, hf, rfl⟩ := (zar fm b).1 hb; exact ⟨f, hf, rfl⟩
   have hset : ∅ ∪ {f | (1 <<< f) ∈ za0 fm} = {f | fm.testBit f = true} := by
     ext f; simp only [Set.empty_union, Set.mem_ofPred_eq, zar fm]
     constructor
     · rintro ⟨i, _, hi, he⟩
       have : f = i := by
         have := congrArg (fun n => n.testBit f) he
         rw [za2, za2] at this; simpa using this
       exact this ▸ hi
     · intro hf; exact ⟨f, zbv hfm_lt hf, hf, rfl⟩
   have haux' : ∀ w ∈ v, w.aux = zai true tm w.tt := haux
   obtain ⟨ufs, hbu, hok⟩ := zdq hrep haux' hcov (za0 fm) ∅ [] (fun ufs => ze8 ufs v k) hbits ⟨by simp, by simp⟩
   simp only [hbu]; rw [hset] at hok
   exact mkXsF_spec hok v k fun w hw => ⟨hrep.mem.2 ⟨w, hw, rfl⟩, haux w hw⟩
lemma zb0 {α : Type} (n : ℕ) (f : ℕ → α) : stA n f = f n := by cases n <;> rfl
lemma mask36_bit (i : ℕ) : (0xfffffffff : ℕ).testBit i = decide (i < 36) := by
 have heq : (0xfffffffff : ℕ) = 2 ^ 36 - 1 := by decide
 rw [heq, Nat.testBit_two_pow_sub_one]
lemma zbn {z1 z2 : ℕ} (h1 : z1 < 2 ^ 36) :
   Nat.land (Nat.lor z1 (Nat.shiftLeft z2 36)) 0xfffffffff = z1 := by
 apply Nat.eq_of_testBit_eq; intro i
 change ((z1 ||| (z2 <<< 36)) &&& 0xfffffffff).testBit i = z1.testBit i
 rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, mask36_bit]
 by_cases hi : i < 36
 · have hge : ¬ (36 ≤ i) := by omega
   simp [hi, hge]
 · have hge : 36 ≤ i := by omega
   have hz1 : z1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hge))
   simp [hi, hz1]
lemma zbo {z1 z2 : ℕ} (h1 : z1 < 2 ^ 36) :
   Nat.shiftRight (Nat.lor z1 (Nat.shiftLeft z2 36)) 36 = z2 := by
 apply Nat.eq_of_testBit_eq; intro i
 change ((z1 ||| (z2 <<< 36)) >>> 36).testBit i = z2.testBit i
 rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
 have hge : 36 ≤ 36 + i := by omega
 have hz1 : z1.testBit (36 + i) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hge))
 have hsub : 36 + i - 36 = i := by omega
 simp [hz1, hge, hsub]
lemma zag {a b n : ℕ} (hb : b < 2 ^ n) : (a &&& b) < 2 ^ n :=
 lt_of_le_of_lt Nat.and_le_right hb
lemma auxOf_lt36 {mode : Bool} {dom tt : ℕ} (hd : dom < 2 ^ 36) : zai mode dom tt < 2 ^ 36 := by
 cases mode
 · change (dom ^^^ (tt &&& dom)) < 2 ^ 36
   exact Nat.xor_lt_two_pow hd (zag hd)
 · change (tt &&& dom) < 2 ^ 36
   exact zag hd
lemma scanTD_eq (tb : ℕ) : ∀ (v : List W), (∀ w ∈ v, w.aux < 2 ^ 36) →
   ∀ z1 z2, z1 < 2 ^ 36 → z2 < 2 ^ 36 →
   ∃ z1' z2', z1' < 2 ^ 36 ∧ z2' < 2 ^ 36 ∧
     zcv tb v z1 z2 = Nat.lor z1' (Nat.shiftLeft z2' 36) ∧
     ∀ k, zda tb v z1 z2 k = k z1' z2' := by
 intro v
 induction v with
 | nil => intro _ z1 z2 h1 h2; exact ⟨z1, z2, h1, h2, rfl, fun _ => rfl⟩
 | cons w ws ih =>
   intro haux z1 z2 h1 h2
   have hw : w.aux < 2 ^ 36 := haux w (by simp)
   have hws : ∀ u ∈ ws, u.aux < 2 ^ 36 := fun u hu => haux u (by simp [hu])
   change ∃ z1' z2', z1' < 2 ^ 36 ∧ z2' < 2 ^ 36 ∧
     Bool.rec (motive := fun _ => ℕ)
       (stA (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
         stA (Nat.lor z1 w.aux) fun z1' => zcv tb ws z1' z2')
       (zcv tb ws z1 z2) (Nat.beq (Nat.land w.tt tb) 0) = _ ∧ _
   cases hb : Nat.beq (Nat.land w.tt tb) 0 with
   | true =>
     obtain ⟨z1', z2', q1, q2, heq, hk⟩ := ih hws z1 z2 h1 h2
     refine ⟨z1', z2', q1, q2, heq, fun k => ?_⟩
     change Bool.rec (motive := fun _ => Bool) _ (zda tb ws z1 z2 k) (Nat.beq (Nat.land w.tt tb) 0) = _
     rw [hb]; exact hk k
   | false =>
     simp only [zb0]
     have hz1' : Nat.lor z1 w.aux < 2 ^ 36 := Nat.or_lt_two_pow h1 hw
     have hz2' : Nat.lor z2 (Nat.land z1 w.aux) < 2 ^ 36 := Nat.or_lt_two_pow h2 (zag hw)
     obtain ⟨z1', z2', q1, q2, heq, hk⟩ := ih hws (Nat.lor z1 w.aux) (Nat.lor z2 (Nat.land z1 w.aux)) hz1' hz2'
     refine ⟨z1', z2', q1, q2, heq, fun k => ?_⟩
     change Bool.rec (motive := fun _ => Bool)
       (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
         st (Nat.lor z1 w.aux) fun z1' => zda tb ws z1' z2' k)
       (zda tb ws z1 z2 k) (Nat.beq (Nat.land w.tt tb) 0) = _
     rw [hb]; simp only [zaf]; exact hk k
lemma zeb (fm : ℕ) (v : List W) (haux : ∀ w ∈ v, w.aux < 2 ^ 36) :
   ∀ (tBits : List ℕ) (acc : List UF) (k : List UF → Bool),
     Option.rec (motive := fun _ => Bool) false k (zav fm tBits v acc) = zap fm tBits v acc k := by
 intro tBits
 induction tBits with
 | nil => intro acc k; rfl
 | cons tb rest ih =>
   intro acc k
   obtain ⟨z1', z2', h1, _, heq, hsc⟩ := scanTD_eq tb v haux 0 0 (by decide) (by decide)
   change Option.rec (motive := fun _ => Bool) false k
     (stA (zcv tb v 0 0) fun p =>
       Bool.rec (motive := fun _ => Option (List UF))
         none
         (stA (Nat.xor fm (Nat.shiftRight p 36)) fun uf =>
           Bool.rec (motive := fun _ => Option (List UF))
             (zav fm rest v (⟨tb, uf⟩ :: acc))
             (zav fm rest v acc)
             (Nat.beq uf 0))
         (Nat.beq (Nat.land p 0xfffffffff) fm)) =
     zda tb v 0 0 fun z1 z2 =>
       Bool.rec (motive := fun _ => Bool)
         false
         (st (Nat.xor fm z2) fun uf =>
           Bool.rec (motive := fun _ => Bool)
             (zap fm rest v (⟨tb, uf⟩ :: acc) k)
             (zap fm rest v acc k)
             (Nat.beq uf 0))
         (Nat.beq z1 fm)
   rw [zb0, heq, zbn h1, zbo h1, hsc]
   cases Nat.beq z1' fm with
   | false => rfl
   | true =>
     simp only [zb0, zaf]
     cases Nat.beq (Nat.xor fm z2') 0 with
     | false => exact ih (⟨tb, Nat.xor fm z2'⟩ :: acc) k
     | true => exact ih acc k
lemma zd4 (fm : ℕ) (v : List W) :
   ∀ (tBits : List ℕ) (acc : List UF) (ufs : List UF),
     (∀ b ∈ tBits, b < 2 ^ 36) → (∀ u ∈ acc, u.tb < 2 ^ 36) →
     zav fm tBits v acc = some ufs → ∀ u ∈ ufs, u.tb < 2 ^ 36 := by
 intro tBits
 induction tBits with
 | nil => intro acc ufs _ hacc h; injection h with h; subst h; exact hacc
 | cons tb rest ih =>
   intro acc ufs htb hacc h
   change stA (zcv tb v 0 0) (fun p =>
     Bool.rec (motive := fun _ => Option (List UF))
       none
       (stA (Nat.xor fm (Nat.shiftRight p 36)) fun uf =>
         Bool.rec (motive := fun _ => Option (List UF))
           (zav fm rest v (⟨tb, uf⟩ :: acc))
           (zav fm rest v acc)
           (Nat.beq uf 0))
       (Nat.beq (Nat.land p 0xfffffffff) fm)) = some ufs at h
   rw [zb0] at h
   cases h1 : Nat.beq (Nat.land (zcv tb v 0 0) 0xfffffffff) fm with
   | false => rw [h1] at h; simp at h
   | true =>
     rw [h1] at h; simp only [zb0] at h
     cases h2 : Nat.beq (Nat.xor fm (Nat.shiftRight (zcv tb v 0 0) 36)) 0 with
     | false =>
       rw [h2] at h
       refine ih (⟨tb, _⟩ :: acc) ufs (fun b hb => htb b (by simp [hb])) ?_ h
       intro u hu; rcases List.mem_cons.1 hu with rfl | hu
       · exact htb tb (by simp)
       · exact hacc u hu
     | true =>
       rw [h2] at h
       exact ih acc ufs (fun b hb => htb b (by simp [hb])) hacc h
lemma zew (tt aux : ℕ) : ∀ (ufs : List UF), (∀ u ∈ ufs, u.tb < 2 ^ 36) →
   ∀ x y, x < 2 ^ 36 →
   ∃ x' y', x' < 2 ^ 36 ∧
     zc0 tt aux ufs x y = Nat.lor x' (Nat.shiftLeft y' 36) ∧
     ∀ k, zb1 tt aux ufs x y k = k x' y' := by
 intro ufs
 induction ufs with
 | nil => intro _ x y hx; exact ⟨x, y, hx, rfl, fun _ => rfl⟩
 | cons u us ih =>
   intro hutb x y hx
   have hu : u.tb < 2 ^ 36 := hutb u (by simp)
   have hus : ∀ u' ∈ us, u'.tb < 2 ^ 36 := fun u' hu' => hutb u' (by simp [hu'])
   change ∃ x' y', x' < 2 ^ 36 ∧
     Bool.rec (motive := fun _ => ℕ)
       (stA (Nat.land u.uf aux) fun uniq =>
         Bool.rec (motive := fun _ => ℕ)
           (zc0 tt aux us (Nat.lor x u.tb) (Nat.lor y uniq))
           (zc0 tt aux us x y)
           (Nat.beq uniq 0))
       (zc0 tt aux us x y)
       (Nat.beq (Nat.land tt u.tb) 0) = _ ∧ _
   cases h1 : Nat.beq (Nat.land tt u.tb) 0 with
   | true =>
     obtain ⟨x', y', hx', heq, hk⟩ := ih hus x y hx
     refine ⟨x', y', hx', heq, fun k => ?_⟩
     change Bool.rec (motive := fun _ => Bool) _ (zb1 tt aux us x y k) (Nat.beq (Nat.land tt u.tb) 0) = _
     rw [h1]; exact hk k
   | false =>
     simp only [zb0]
     cases h2 : Nat.beq (Nat.land u.uf aux) 0 with
     | true =>
       obtain ⟨x', y', hx', heq, hk⟩ := ih hus x y hx
       refine ⟨x', y', hx', heq, fun k => ?_⟩
       change Bool.rec (motive := fun _ => Bool)
         (st (Nat.land u.uf aux) fun uniq =>
           Bool.rec (motive := fun _ => Bool) _ (zb1 tt aux us x y k) (Nat.beq uniq 0))
         _ (Nat.beq (Nat.land tt u.tb) 0) = _
       rw [h1]; simp only [zaf, h2]; exact hk k
     | false =>
       obtain ⟨x', y', hx', heq, hk⟩ := ih hus (Nat.lor x u.tb) (Nat.lor y (Nat.land u.uf aux)) (Nat.or_lt_two_pow hx hu)
       refine ⟨x', y', hx', heq, fun k => ?_⟩
       change Bool.rec (motive := fun _ => Bool)
         (st (Nat.land u.uf aux) fun uniq =>
           Bool.rec (motive := fun _ => Bool)
             (st (Nat.lor x u.tb) fun x' => st (Nat.lor y uniq) fun y' => zb1 tt aux us x' y' k)
             _ (Nat.beq uniq 0))
         _ (Nat.beq (Nat.land tt u.tb) 0) = _
       rw [h1]; simp only [zaf, h2]; exact hk k
lemma mkXsTD_eq (ufs : List UF) (hutb : ∀ u ∈ ufs, u.tb < 2 ^ 36) :
   ∀ (v : List W) (k : List X → Bool), k (mkXsTD ufs v) = ze7 ufs v k := by
 intro v
 induction v with
 | nil => intro k; rfl
 | cons w ws ih =>
   intro k
   obtain ⟨x', y', hx', heq, hw⟩ := zew w.tt w.aux ufs hutb 0 0 (by decide)
   change k (stA (zc0 w.tt w.aux ufs 0 0) fun p =>
     stA (Nat.land p 0xfffffffff) fun x =>
     stA (Nat.shiftRight p 36) fun y => ⟨w, x, y⟩ :: mkXsTD ufs ws) =
     zb1 w.tt w.aux ufs 0 0 fun x y => ze7 ufs ws fun rest => k (⟨w, x, y⟩ :: rest)
   rw [zb0, heq, zb0, zb0, zbn hx', zbo hx', hw]
   exact ih (fun rest => k (⟨w, x', y'⟩ :: rest))
lemma scanFD_eq (fb : ℕ) : ∀ (v : List W), (∀ w ∈ v, w.aux < 2 ^ 36) →
   ∀ o1 o2, o1 < 2 ^ 36 → o2 < 2 ^ 36 →
   ∃ o1' o2', o1' < 2 ^ 36 ∧ o2' < 2 ^ 36 ∧
     zek fb v o1 o2 = Nat.lor o1' (Nat.shiftLeft o2' 36) ∧
     ∀ k, zdb fb v o1 o2 k = k o1' o2' := by
 intro v
 induction v with
 | nil => intro _ o1 o2 h1 h2; exact ⟨o1, o2, h1, h2, rfl, fun _ => rfl⟩
 | cons w ws ih =>
   intro haux o1 o2 h1 h2
   have hw : w.aux < 2 ^ 36 := haux w (by simp)
   have hws : ∀ u ∈ ws, u.aux < 2 ^ 36 := fun u hu => haux u (by simp [hu])
   change ∃ o1' o2', o1' < 2 ^ 36 ∧ o2' < 2 ^ 36 ∧
     Bool.rec (motive := fun _ => ℕ)
       (zek fb ws o1 o2)
       (stA (Nat.lor o2 (Nat.land o1 w.aux)) fun o2' =>
         stA (Nat.lor o1 w.aux) fun o1' => zek fb ws o1' o2')
       (Nat.beq (Nat.land w.tt fb) 0) = _ ∧ _
   cases hb : Nat.beq (Nat.land w.tt fb) 0 with
   | false =>
     obtain ⟨o1', o2', q1, q2, heq, hk⟩ := ih hws o1 o2 h1 h2
     refine ⟨o1', o2', q1, q2, heq, fun k => ?_⟩
     change Bool.rec (motive := fun _ => Bool) (zdb fb ws o1 o2 k) _ (Nat.beq (Nat.land w.tt fb) 0) = _
     rw [hb]; exact hk k
   | true =>
     simp only [zb0]
     have ho1' : Nat.lor o1 w.aux < 2 ^ 36 := Nat.or_lt_two_pow h1 hw
     have ho2' : Nat.lor o2 (Nat.land o1 w.aux) < 2 ^ 36 := Nat.or_lt_two_pow h2 (zag hw)
     obtain ⟨o1', o2', q1, q2, heq, hk⟩ := ih hws (Nat.lor o1 w.aux) (Nat.lor o2 (Nat.land o1 w.aux)) ho1' ho2'
     refine ⟨o1', o2', q1, q2, heq, fun k => ?_⟩
     change Bool.rec (motive := fun _ => Bool)
       (zdb fb ws o1 o2 k)
       (st (Nat.lor o2 (Nat.land o1 w.aux)) fun o2' =>
         st (Nat.lor o1 w.aux) fun o1' => zdb fb ws o1' o2' k)
       (Nat.beq (Nat.land w.tt fb) 0) = _
     rw [hb]; simp only [zaf]; exact hk k
lemma zec (tm : ℕ) (v : List W) (haux : ∀ w ∈ v, w.aux < 2 ^ 36) :
   ∀ (fBits : List ℕ) (acc : List UF) (k : List UF → Bool),
     Option.rec (motive := fun _ => Bool) false k (zbm tm fBits v acc) = zaq tm fBits v acc k := by
 intro fBits
 induction fBits with
 | nil => intro acc k; rfl
 | cons fb rest ih =>
   intro acc k
   obtain ⟨o1', o2', h1, _, heq, hsc⟩ := scanFD_eq fb v haux 0 0 (by decide) (by decide)
   change Option.rec (motive := fun _ => Bool) false k
     (stA (zek fb v 0 0) fun p =>
       Bool.rec (motive := fun _ => Option (List UF))
         none
         (stA (Nat.xor tm (Nat.shiftRight p 36)) fun ut =>
           Bool.rec (motive := fun _ => Option (List UF))
             (zbm tm rest v (⟨fb, ut⟩ :: acc))
             (zbm tm rest v acc)
             (Nat.beq ut 0))
         (Nat.beq (Nat.land p 0xfffffffff) tm)) =
     zdb fb v 0 0 fun o1 o2 =>
       Bool.rec (motive := fun _ => Bool)
         false
         (st (Nat.xor tm o2) fun ut =>
           Bool.rec (motive := fun _ => Bool)
             (zaq tm rest v (⟨fb, ut⟩ :: acc) k)
             (zaq tm rest v acc k)
             (Nat.beq ut 0))
         (Nat.beq o1 tm)
   rw [zb0, heq, zbn h1, zbo h1, hsc]
   cases Nat.beq o1' tm with
   | false => rfl
   | true =>
     simp only [zb0, zaf]
     cases Nat.beq (Nat.xor tm o2') 0 with
     | false => exact ih (⟨fb, Nat.xor tm o2'⟩ :: acc) k
     | true => exact ih acc k
lemma zex (tt aux : ℕ) (haux : aux < 2 ^ 36) : ∀ (ufs : List UF),
   ∀ x y, x < 2 ^ 36 →
   ∃ x' y', x' < 2 ^ 36 ∧
     zc1 tt aux ufs x y = Nat.lor x' (Nat.shiftLeft y' 36) ∧
     ∀ k, zb2 tt aux ufs x y k = k x' y' := by
 intro ufs
 induction ufs with
 | nil => intro x y hx; exact ⟨x, y, hx, rfl, fun _ => rfl⟩
 | cons u us ih =>
   intro x y hx
   change ∃ x' y', x' < 2 ^ 36 ∧
     Bool.rec (motive := fun _ => ℕ)
       (zc1 tt aux us x y)
       (stA (Nat.land u.uf aux) fun uniq =>
         Bool.rec (motive := fun _ => ℕ)
           (zc1 tt aux us (Nat.lor x uniq) (Nat.lor y u.tb))
           (zc1 tt aux us x y)
           (Nat.beq uniq 0))
       (Nat.beq (Nat.land tt u.tb) 0) = _ ∧ _
   cases h1 : Nat.beq (Nat.land tt u.tb) 0 with
   | false =>
     obtain ⟨x', y', hx', heq, hk⟩ := ih x y hx
     refine ⟨x', y', hx', heq, fun k => ?_⟩
     change Bool.rec (motive := fun _ => Bool) (zb2 tt aux us x y k) _ (Nat.beq (Nat.land tt u.tb) 0) = _
     rw [h1]; exact hk k
   | true =>
     simp only [zb0]
     cases h2 : Nat.beq (Nat.land u.uf aux) 0 with
     | true =>
       obtain ⟨x', y', hx', heq, hk⟩ := ih x y hx
       refine ⟨x', y', hx', heq, fun k => ?_⟩
       change Bool.rec (motive := fun _ => Bool) _
         (st (Nat.land u.uf aux) fun uniq =>
           Bool.rec (motive := fun _ => Bool) _ (zb2 tt aux us x y k) (Nat.beq uniq 0))
         (Nat.beq (Nat.land tt u.tb) 0) = _
       rw [h1]; simp only [zaf, h2]; exact hk k
     | false =>
       obtain ⟨x', y', hx', heq, hk⟩ := ih (Nat.lor x (Nat.land u.uf aux)) (Nat.lor y u.tb)
         (Nat.or_lt_two_pow hx (zag haux))
       refine ⟨x', y', hx', heq, fun k => ?_⟩
       change Bool.rec (motive := fun _ => Bool) _
         (st (Nat.land u.uf aux) fun uniq =>
           Bool.rec (motive := fun _ => Bool)
             (st (Nat.lor x uniq) fun x' => st (Nat.lor y u.tb) fun y' => zb2 tt aux us x' y' k)
             _ (Nat.beq uniq 0))
         (Nat.beq (Nat.land tt u.tb) 0) = _
       rw [h1]; simp only [zaf, h2]; exact hk k
lemma mkXsFD_eq (ufs : List UF) :
   ∀ (v : List W), (∀ w ∈ v, w.aux < 2 ^ 36) → ∀ (k : List X → Bool), k (mkXsFD ufs v) = ze8 ufs v k := by
 intro v
 induction v with
 | nil => intro _ k; rfl
 | cons w ws ih =>
   intro haux k
   obtain ⟨x', y', hx', heq, hw⟩ := zex w.tt w.aux (haux w (by simp)) ufs 0 0 (by decide)
   change k (stA (zc1 w.tt w.aux ufs 0 0) fun p =>
     stA (Nat.land p 0xfffffffff) fun x =>
     stA (Nat.shiftRight p 36) fun y => ⟨w, x, y⟩ :: mkXsFD ufs ws) =
     zb2 w.tt w.aux ufs 0 0 fun x y => ze8 ufs ws fun rest => k (⟨w, x, y⟩ :: rest)
   rw [zb0, heq, zb0, zb0, zbn hx', zbo hx', hw]
   exact ih (fun u hu => haux u (by simp [hu])) (fun rest => k (⟨w, x', y'⟩ :: rest))
lemma zas {mz tm fm : ℕ} (hmz : mz < 2 ^ za1) (htm_eq : tm = Nat.land T mz)
   (hfm_eq : fm = Nat.xor mz tm) (mode : Bool)
   {v : List W} {S : Finset ℕ} (hrep : Rep v S)
   (haux : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt)
   (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) (k : List X → Bool) :
   ∃ xs, zan mode (bif mode then tm else fm) (bif mode then za0 fm else za0 tm) v k = k xs ∧
     xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
 have htm_lt : tm < 2 ^ 36 := by rw [htm_eq]; exact lt_of_le_of_lt Nat.and_le_right hmz
 have hfm_lt : fm < 2 ^ 36 := by rw [hfm_eq]; exact Nat.xor_lt_two_pow hmz htm_lt
 have haux_lt : ∀ w ∈ v, w.aux < 2 ^ 36 := fun w hw => by
   rw [haux w hw]; cases mode <;> exact auxOf_lt36 (by assumption)
 have heq : zan mode (bif mode then tm else fm) (bif mode then za0 fm else za0 tm) v k =
     zdr mode (bif mode then tm else fm) (bif mode then za0 fm else za0 tm) v k := by
   cases mode with
   | false =>
     simp only [zan, zdr, Bool.cond_false]
     have htb_lt : ∀ b ∈ za0 tm, b < 2 ^ 36 := fun b hb => by
       obtain ⟨t, ht, _, rfl⟩ := (zar tm b).1 hb
       rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) ht
     rw [← zeb fm v haux_lt (za0 tm) [] (fun ufs => ze7 ufs v k)]
     cases hbu : zav fm (za0 tm) v [] with
     | none => rfl
     | some ufs =>
       exact mkXsTD_eq ufs (zd4 fm v (za0 tm) [] ufs htb_lt (by simp) hbu) v k
   | true =>
     simp only [zan, zdr, Bool.cond_true]
     rw [← zec tm v haux_lt (za0 fm) [] (fun ufs => ze8 ufs v k)]
     cases hbu : zbm tm (za0 fm) v [] with
     | none => rfl
     | some ufs => exact mkXsFD_eq ufs v haux_lt k
 rw [heq]
 exact zev hmz htm_eq hfm_eq mode hrep haux hcov k
lemma zbl {tm fm : ℕ} {S : Finset ℕ} {a b : X}
   (ha : XOk tm fm S a) (hb : XOk tm fm S b) (h : hit a b = true) : Ht tm fm S a.w.tt b.w.tt := by
 unfold hit at h; rw [bR, bR] at h
 cases hx : Nat.beq (Nat.land a.x b.x) 0
 · rw [hx, Bool.cond_false] at h
   cases hy : Nat.beq (Nat.land a.y b.y) 0
   · have hnx : a.x &&& b.x ≠ 0 := fun e => by rw [nl, e, Nat.beq_refl] at hx; simp at hx
     have hny : a.y &&& b.y ≠ 0 := fun e => by rw [nl, e, Nat.beq_refl] at hy; simp at hy
     have hexX : ∃ t, (a.x &&& b.x).testBit t = true := by
       by_contra hc; push Not at hc; apply hnx; apply Nat.eq_of_testBit_eq; intro t
       rw [Nat.zero_testBit]; cases h' : (a.x &&& b.x).testBit t
       · rfl
       · exact absurd h' (hc t)
     have hexY : ∃ f, (a.y &&& b.y).testBit f = true := by
       by_contra hc; push Not at hc; apply hny; apply Nat.eq_of_testBit_eq; intro f
       rw [Nat.zero_testBit]; cases h' : (a.y &&& b.y).testBit f
       · rfl
       · exact absurd h' (hc f)
     obtain ⟨t, ht⟩ := hexX; rw [Nat.testBit_and, Bool.and_eq_true] at ht
     obtain ⟨f1, tf1, u1⟩ := (ha.1 t).1 ht.1
     obtain ⟨f2, tf2, u2⟩ := (hb.1 t).1 ht.2
     obtain ⟨f, hf⟩ := hexY; rw [Nat.testBit_and, Bool.and_eq_true] at hf
     obtain ⟨t1, tf3, u3⟩ := (ha.2 f).1 hf.1
     obtain ⟨t2, tf4, u4⟩ := (hb.2 f).1 hf.2
     exact ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f, t1, t2, tf3, tf4, u3, u4⟩⟩
   · rw [hy] at h; simp at h
 · rw [hx] at h; simp at h
lemma zax (a b : X) : hit a b = hit b a := by
 unfold hit; simp only [nl, Nat.and_comm]
lemma hit_refl {tm fm : ℕ} {S : Finset ℕ} {a : X} (ha : XOk tm fm S a) (hne : a.x ≠ 0) : hit a a = true := by
 have hexX : ∃ t, a.x.testBit t = true := by
   by_contra hc; push Not at hc; apply hne; apply Nat.eq_of_testBit_eq; intro t
   rw [Nat.zero_testBit]; cases h : a.x.testBit t
   · rfl
   · exact absurd h (hc t)
 obtain ⟨t, ht⟩ := hexX
 obtain ⟨f, tf, hu⟩ := (ha.1 t).1 ht
 have hf : a.y.testBit f = true := (ha.2 f).2 ⟨t, tf, hu⟩
 have hny : a.y ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at hf; simp at hf
 have hx0 : Nat.beq (Nat.land a.x a.x) 0 = false := by
   cases h : Nat.beq (Nat.land a.x a.x) 0
   · rfl
   · have := Nat.eq_of_beq_eq_true h; change a.x &&& a.x = 0 at this; rw [Nat.and_self] at this; exact absurd this hne
 have hy0 : Nat.beq (Nat.land a.y a.y) 0 = false := by
   cases h : Nat.beq (Nat.land a.y a.y) 0
   · rfl
   · have := Nat.eq_of_beq_eq_true h; change a.y &&& a.y = 0 at this; rw [Nat.and_self] at this; exact absurd this hny
 unfold hit; rw [bR, bR, hx0, hy0]; rfl
lemma zc4 {f : X} {m : List X} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
 induction m with
 | nil => rfl
 | cons e m ih =>
   change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e)) = false
   rw [bR, h e (by simp), Bool.cond_false]
   exact ih fun e' he' => h e' (by simp [he'])
lemma hits_eq_true {f : X} {m : List X} : hits f m = true ↔ ∃ e ∈ m, hit f e = true := by
 induction m with
 | nil => simp [hits]
 | cons e m ih =>
   change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e)) = true ↔ _
   rw [bR]
   cases h : hit f e <;> simp [ih, h]
lemma rect_false {xs : List X} : ∀ {m : List X},
   xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = false) →
   (∀ a ∈ xs, a.x ≠ 0 → ∀ e ∈ m, hit a e = false) → rect xs m = false := by
 induction xs with
 | nil => intros; rfl
 | cons f xs ih =>
   intro m hp hm
   rw [List.pairwise_cons] at hp
   change (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) (rect xs (f :: m)) true (hits f m))
     (rect xs m) (Nat.beq f.x 0)) = false
   rw [bR]
   cases h0 : Nat.beq f.x 0 with
   | true => exact ih hp.2 fun a ha => hm a (by simp [ha])
   | false =>
     have hne : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
     simp only [Bool.cond_false, zc4 (hm f (by simp) hne)]
     refine ih hp.2 fun a ha ha0 e he => ?_
     rcases List.mem_cons.1 he with rfl | he
     · exact hp.1 a ha hne ha0
     · exact hm a (by simp [ha]) ha0 e he
lemma appX_mem {x y : List X} {e : X} : e ∈ appX x y ↔ e ∈ x ∨ e ∈ y := by
 induction x with
 | nil => simp [appX]
 | cons a x ih => change e ∈ a :: appX x y ↔ _; simp only [List.mem_cons, ih, or_assoc]
lemma zb6 {α β : Type} {f : α → β} {L : List α} (h : (L.map f).Nodup) :
   ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b := by
 induction L with
 | nil => simp
 | cons x xs ih =>
   rw [List.map_cons, List.nodup_cons] at h
   intro a ha b hb he
   rcases List.mem_cons.1 ha with rfl | ha'
   · rcases List.mem_cons.1 hb with rfl | hb'
     · rfl
     · exfalso; exact h.1 (List.mem_map.2 ⟨b, hb', he.symm⟩)
   · rcases List.mem_cons.1 hb with rfl | hb'
     · exfalso; exact h.1 (List.mem_map.2 ⟨a, ha', he⟩)
     · exact ih h.2 a ha' b hb' he
lemma zc5 {x y : List X} (hx : x.Nodup) (hy : y.Nodup) (hd : ∀ e ∈ x, e ∉ y) : (appX x y).Nodup := by
 induction x with
 | nil => exact hy
 | cons a x ih =>
   rw [List.nodup_cons] at hx
   change (a :: appX x y).Nodup
   rw [List.nodup_cons]
   refine ⟨fun hmem => ?_, ih hx.2 (fun e he => hd e (by simp [he]))⟩
   rcases appX_mem.1 hmem with h1 | h2
   · exact hx.1 h1
   · exact hd a (by simp) h2
def CmOk (r : List X) (col : ℕ → ℕ) (c : Cm) : Prop :=
 (∃ κ ≤ 1, (∀ e ∈ c.a, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = κ) ∧ (∀ e ∈ c.b, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = 1 - κ)) ∧
 ((c.b = [] → ∃ x, c.a = [x]) ∧ (c.b ≠ [] → (∀ e ∈ c.a, ∃ e' ∈ c.b, hit e e' = true) ∧ (∀ e' ∈ c.b, ∃ e ∈ c.a, hit e e' = true))) ∧
 c.a.Nodup ∧ c.b.Nodup
def zaw (cs : List Cm) : Prop :=
 cs.Pairwise (fun c1 c2 => ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false)
def zbe (r : List X) : Prop :=
 ∃ w1 w2 w3 w4, w1 ∈ r ∧ w2 ∈ r ∧ w3 ∈ r ∧ w4 ∈ r ∧
   w1.x ≠ 0 ∧ w2.x ≠ 0 ∧ w3.x ≠ 0 ∧ w4.x ≠ 0 ∧
   hit w1 w2 = true ∧ hit w3 w4 = true ∧
   w1.w.tt ≠ w2.w.tt ∧ w3.w.tt ≠ w4.w.tt ∧
   w1.w.tt ≠ w3.w.tt ∧ w1.w.tt ≠ w4.w.tt ∧ w2.w.tt ≠ w3.w.tt ∧ w2.w.tt ≠ w4.w.tt
lemma zdy (f : X) (m : List X) : ∀ k, zce f m k = k (m.filter (hit f)) := by
 induction m with
 | nil => intro k; rfl
 | cons e m ih =>
   intro k
   change (Bool.rec (motive := fun _ => Bool) (zce f m k) (zce f m (fun r => k (e :: r))) (hit f e)) = _
   rw [bR, ih, ih, List.filter_cons]
   cases hit f e <;> rfl
lemma anyE_false {m : List X} (hp : m.Pairwise (fun a b => hit a b = false)) : anyE m = false := by
 induction m with
 | nil => rfl
 | cons f t ih =>
   rw [List.pairwise_cons] at hp
   cases t with
   | nil => rfl
   | cons f1 t1 =>
     change (Bool.rec (motive := fun _ => Bool) (anyE (f1 :: t1)) true (hits f (f1 :: t1))) = false
     rw [bR, zc4 hp.1, Bool.cond_false]
     exact ih hp.2
lemma zf9 {col : X → ℕ} {c0 : ℕ} (hc0 : c0 < 3) :
   ∀ {m : List X},
     (∀ a ∈ m, col a < 3 ∧ col a ≠ c0) →
     m.Pairwise (fun a b => hit a b = true → col a ≠ col b) →
     hasK3 m = false := by
 intro m
 induction m with
 | nil => intros; rfl
 | cons f t ih =>
   intro hc hpw
   rw [List.pairwise_cons] at hpw
   have hc_t : ∀ x ∈ t, col x < 3 ∧ col x ≠ c0 := fun x hx => hc x (by simp [hx])
   have hcf := hc f (by simp)
   cases t with
   | nil => rfl
   | cons f1 t1 =>
     cases t1 with
     | nil => rfl
     | cons f2 t2 =>
       change (Bool.rec (motive := fun _ => Bool) (hasK3 (f1 :: f2 :: t2)) true (zce f (f1 :: f2 :: t2) anyE)) = false
       have ha : anyE ((f1 :: f2 :: t2).filter (hit f)) = false := by
         refine anyE_false ((hpw.2.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab => ?_)
         have ha' := List.mem_filter.1 ha
         have hb' := List.mem_filter.1 hb
         have hca := hc_t a ha'.1
         have hcb := hc_t b hb'.1
         have hfa : col f ≠ col a := hpw.1 a ha'.1 ha'.2
         have hfb : col f ≠ col b := hpw.1 b hb'.1 hb'.2
         cases hh : hit a b with
         | false => rfl
         | true => have := hab hh; omega
       rw [bR, zdy, ha, Bool.cond_false]
       exact ih hc_t hpw.2
lemma zdo {col : X → ℕ} :
   ∀ {xs acc : List X},
     (∀ a ∈ xs ++ acc, col a < 3) →
     xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = true → col b ≠ col a) →
     acc.Pairwise (fun a b => hit a b = true → col a ≠ col b) →
     (∀ a ∈ xs, a.x ≠ 0 → ∀ b ∈ acc, hit a b = true → col a ≠ col b) →
     (∀ b ∈ acc, b.x ≠ 0) →
     zbd xs acc = false := by
 intro xs
 induction xs with
 | nil => intros; rfl
 | cons f xs ih =>
   intro acc hc hpv hpa hva hacc0
   rw [List.pairwise_cons] at hpv
   have hcf : col f < 3 := hc f (by simp)
   have hc' : ∀ x ∈ xs ++ (f :: acc), col x < 3 := fun x hx => hc x (by simp at hx ⊢; tauto)
   change (Bool.rec (motive := fun _ => Bool)
     (List.rec (motive := fun _ => Bool) (zbd xs (f :: acc)) (fun _ t1 _ =>
       List.rec (motive := fun _ => Bool) (zbd xs (f :: acc)) (fun _ t2 _ =>
         List.rec (motive := fun _ => Bool) (zbd xs (f :: acc)) (fun _ _ _ =>
           Bool.rec (motive := fun _ => Bool) (zbd xs (f :: acc)) true (zce f acc hasK3)) t2) t1) acc)
     (zbd xs acc) (Nat.beq f.x 0)) = false
   rw [bR]
   cases h0 : Nat.beq f.x 0 with
   | true =>
     exact ih (fun x hx => hc x (by simp at hx ⊢; tauto)) hpv.2 hpa (fun x hx => hva x (by simp [hx])) hacc0
   | false =>
     have hfx : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
     simp only [Bool.cond_false]
     have hpa' : (f :: acc).Pairwise (fun a b => hit a b = true → col a ≠ col b) :=
       List.pairwise_cons.2 ⟨hva f (by simp) hfx, hpa⟩
     have hva' : ∀ x ∈ xs, x.x ≠ 0 → ∀ b ∈ f :: acc, hit x b = true → col x ≠ col b := by
       intro x hx hxx b hb hh
       rcases List.mem_cons.1 hb with rfl | hb
       · exact hpv.1 x hx hfx hxx hh
       · exact hva x (by simp [hx]) hxx b hb hh
     have hacc0' : ∀ b ∈ f :: acc, b.x ≠ 0 := fun b hb =>
       (List.mem_cons.1 hb).elim (fun e => e ▸ hfx) (hacc0 b)
     cases acc with
     | nil => exact ih hc' hpv.2 hpa' hva' hacc0'
     | cons a1 t1 =>
       cases t1 with
       | nil => exact ih hc' hpv.2 hpa' hva' hacc0'
       | cons a2 t2 =>
         cases t2 with
         | nil => exact ih hc' hpv.2 hpa' hva' hacc0'
         | cons a3 t3 =>
           rw [bR, zdy]
           have hk3 : hasK3 ((a1 :: a2 :: a3 :: t3).filter (hit f)) = false := by
             refine zf9 hcf ?_ (hpa.sublist List.filter_sublist)
             intro x hx
             have hx' := List.mem_filter.1 hx
             exact ⟨hc x (by simp [hx'.1]), (hva f (by simp) hfx x hx'.1 hx'.2).symm⟩
           rw [hk3, Bool.cond_false]
           exact ih hc' hpv.2 hpa' hva' hacc0'
lemma za5 {mz tm : ℕ} (htm : tm = T &&& mz) {f : ℕ} (hf : (mz ^^^ tm).testBit f = true) :
   tm.testBit f = false := by
 rw [Nat.testBit_xor] at hf
 cases h : tm.testBit f
 · rfl
 · have hmz : mz.testBit f = true := by rw [htm, Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
   rw [hmz, h] at hf; simp at hf
def NK (R : ℕ → ℕ) (m tg k' : ℕ) (S : Finset ℕ) : Prop :=
 ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m tg k0 S1 → S1.card < S.card
lemma nk_ok {mz tm fm k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
   {v : List W} {xs : List X} {S : Finset ℕ}
   (hrep : Rep v S) (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (hm : Min R mz tm k' S) (hx : k' ≤ S.card) (htwo : zbe xs) :
   NK R mz tm k' S := by
 have hfm_f : ∀ f, fm.testBit f = true → tm.testBit f = false := fun f hf =>
   za5 htm (hfm ▸ hf)
 have hmemS : ∀ a ∈ xs, a.w.tt ∈ S := fun a ha =>
   hrep.mem.2 ⟨a.w, hmap ▸ List.mem_map_of_mem ha, rfl⟩
 obtain ⟨w1, w2, w3, w4, hw1, hw2, hw3, hw4, _, _, _, _, hh12, hh34, n12, n34, n13, n14, n23, n24⟩ := htwo
 have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht tm fm S p q := by
   intro a _
   by_cases h1 : a = w1.w.tt ∨ a = w2.w.tt
   · have ha3 : w3.w.tt ≠ a := by rcases h1 with rfl | rfl; exacts [n13.symm, n23.symm]
     have ha4 : w4.w.tt ≠ a := by rcases h1 with rfl | rfl; exacts [n14.symm, n24.symm]
     exact ⟨w3.w.tt, w4.w.tt, hmemS w3 hw3, hmemS w4 hw4, n34, ha3, ha4, zbl (hxok w3 hw3) (hxok w4 hw4) hh34⟩
   · push Not at h1
     exact ⟨w1.w.tt, w2.w.tt, hmemS w1 hw1, hmemS w2 hw2, n12, h1.1.symm, h1.2.symm, zbl (hxok w1 hw1) (hxok w2 hw2) hh12⟩
 have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R mz tm k0 S1 →
     ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
   rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
   have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (zbp _ _ (by simpa using h))
   have hf : op d a b ∉ U := fun h => hfS (by simp [h])
   have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
   obtain ⟨x, f, h1, h2, h3⟩ := chrom (fun _ h => h) hfm_f hl (hb.min hl hm.2).2
   rw [Finset.card_insert_of_notMem hf] at h1
   rw [eS, Finset.card_insert_of_notMem hbU] at hx
   obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
   have mapU : ∀ {u t0 f0}, u ≠ a → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
       Uq (insert (op d a b) U) (if u = b then op d a b else u) t0 f0 := by
     intro u t0 f0 hua htf hu
     have hres := zfe htf.1 (hfm_f f0 htf.2) hl (fun e => absurd e hua) (fun _ => hbU) hu
     have eif : (if u = a ∨ u = b then op d a b else u) = (if u = b then op d a b else u) := by
       by_cases hub : u = b <;> simp [hua, hub]
     rwa [eif] at hres
   have hht' : Ht tm fm (insert (op d a b) U) (if p = b then op d a b else p) (if q = b then op d a b else q) := by
     obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
     exact ⟨⟨t, f1, f2, tf1, tf2, mapU hpa tf1 u1, mapU hqa tf2 u2⟩,
            ⟨f0, t1, t2, tf3, tf4, mapU hpa tf3 u3, mapU hqa tf4 u4⟩⟩
   have mp : (if p = b then op d a b else p) ∈ insert (op d a b) U := by
     rw [eS, Finset.mem_insert] at hp; split_ifs with hpb
     · simp
     · exact Finset.mem_insert_of_mem (hp.resolve_left hpb)
   have mq : (if q = b then op d a b else q) ∈ insert (op d a b) U := by
     rw [eS, Finset.mem_insert] at hq; split_ifs with hqb
     · simp
     · exact Finset.mem_insert_of_mem (hq.resolve_left hqb)
   have hne : (if p = b then op d a b else p) ≠ (if q = b then op d a b else q) := by
     rw [eS, Finset.mem_insert] at hp hq
     split_ifs with r s s
     · exact absurd (r.trans s.symm) hpq
     · intro e; exact hf (e ▸ hq.resolve_left s)
     · intro e; exact hf (e.symm ▸ hp.resolve_left r)
     · exact hpq
   have k1 := h3 _ mp _ mq hne hht'; have c1 := h2 _ mp; have c2 := h2 _ mq; omega
 intro d a b S1 k0 hk' hb hl
 by_contra hc
 obtain ⟨hab, U, e1, e2, _⟩ := id hb
 have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (zbp _ _ (by simpa using h))
 have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
 have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size
 have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
 by_cases ha : a ∈ U
 · by_cases hbU : b ∈ U
   · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
     rw [this] at hx; omega
   · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
 · by_cases hbU : b ∈ U
   · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, zb9]) hbU ha
   · have : S.card = U.card + 2 := by rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
     omega
def za4 (tm fm : ℕ) (S : Finset ℕ) (x : ℕ) : Prop :=
 ∃ p q, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ x ∧ q ≠ x ∧ Ht tm fm S p q
def zco (tm fm : ℕ) (S : Finset ℕ) (x y : ℕ) : Prop :=
 ∃ p q, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ x ∧ q ≠ x ∧ p ≠ y ∧ q ≠ y ∧ Ht tm fm S p q
lemma kb_avoid {mz tm fm k0 : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
   {d : Bool} {a b : ℕ} {S S1 : Finset ℕ}
   (hm : Min R mz tm (k0 + 1) S) (hb : Bi R d a b S S1) (hl : Live R mz tm k0 S1)
   (hcard : S.card = k0 + 1) (haS1 : a ∈ S1) (hbS1 : b ∉ S1) (hav : za4 tm fm S a) : False := by
 have hfm_f : ∀ f, fm.testBit f = true → tm.testBit f = false := fun f hf => za5 htm (hfm ▸ hf)
 obtain ⟨hab, U, e1, e2, _⟩ := id hb
 have hfS : op d a b ∉ S := fun h => hb.fresh hl hm.2 (zbp _ _ (by simpa using h))
 have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
 have hba : op d a b ≠ a := fun e => hfS (by rw [e, e1]; simp)
 have haU : a ∈ U := by rw [e2, Finset.mem_insert] at haS1; exact haS1.resolve_left hba.symm
 have hbU : b ∉ U := fun h => hbS1 (by rw [e2]; simp [h])
 have eS : S = insert b U := by rw [e1, Finset.insert_comm, Finset.insert_eq_of_mem haU]
 obtain ⟨x, f, h1, h2, h3⟩ := chrom (fun _ h => h) hfm_f hl (hb.min hl hm.2).2
 rw [e2, Finset.card_insert_of_notMem hf] at h1
 rw [eS, Finset.card_insert_of_notMem hbU] at hcard
 obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := hav
 have mapU : ∀ {u t0 f0}, u ≠ a → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
     Uq (insert (op d a b) U) (if u = b then op d a b else u) t0 f0 := by
   intro u t0 f0 hua htf hu
   have hres := zfe htf.1 (hfm_f f0 htf.2) (e2 ▸ hl) (fun e => absurd e hua) (fun _ => hbU) hu
   have eif : (if u = a ∨ u = b then op d a b else u) = (if u = b then op d a b else u) := by
     by_cases hub : u = b <;> simp [hua, hub]
   rwa [eif] at hres
 have hht' : Ht tm fm S1 (if p = b then op d a b else p) (if q = b then op d a b else q) := by
   rw [e2]; rw [e1] at hh
   obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
   exact ⟨⟨t, f1, f2, tf1, tf2, mapU hpa tf1 u1, mapU hqa tf2 u2⟩,
          ⟨f0, t1, t2, tf3, tf4, mapU hpa tf3 u3, mapU hqa tf4 u4⟩⟩
 have mp : (if p = b then op d a b else p) ∈ S1 := by
   rw [e2]; rw [eS, Finset.mem_insert] at hp; split_ifs with hpb
   · simp
   · exact Finset.mem_insert_of_mem (hp.resolve_left hpb)
 have mq : (if q = b then op d a b else q) ∈ S1 := by
   rw [e2]; rw [eS, Finset.mem_insert] at hq; split_ifs with hqb
   · simp
   · exact Finset.mem_insert_of_mem (hq.resolve_left hqb)
 have hne : (if p = b then op d a b else p) ≠ (if q = b then op d a b else q) := by
   rw [eS, Finset.mem_insert] at hp hq
   split_ifs with r s s
   · exact absurd (r.trans s.symm) hpq
   · intro e; exact hf (e ▸ hq.resolve_left s)
   · intro e; exact hf (e.symm ▸ hp.resolve_left r)
   · exact hpq
 have k1 := h3 _ mp _ mq hne hht'; have c1 := h2 _ mp; have c2 := h2 _ mq; omega
lemma kb_avoid2 {mz tm fm k0 : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
   {d : Bool} {a b : ℕ} {S S1 : Finset ℕ}
   (hm : Min R mz tm (k0 + 1) S) (hb : Bi R d a b S S1) (hl : Live R mz tm k0 S1)
   (hcard : S.card = k0) (haS1 : a ∈ S1) (hbS1 : b ∈ S1) (hav : zco tm fm S a b) : False := by
 have hfm_f : ∀ f, fm.testBit f = true → tm.testBit f = false := fun f hf => za5 htm (hfm ▸ hf)
 obtain ⟨hab, U, e1, e2, _⟩ := id hb
 have hfS : op d a b ∉ S := fun h => hb.fresh hl hm.2 (zbp _ _ (by simpa using h))
 have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
 have hba : op d a b ≠ a := fun e => hfS (by rw [e, e1]; simp)
 have hbb : op d a b ≠ b := fun e => hfS (by rw [e, e1]; simp)
 have haU : a ∈ U := by rw [e2, Finset.mem_insert] at haS1; exact haS1.resolve_left hba.symm
 have hbU : b ∈ U := by rw [e2, Finset.mem_insert] at hbS1; exact hbS1.resolve_left hbb.symm
 have eS : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
 obtain ⟨x, f, h1, h2, h3⟩ := chrom (fun _ h => h) hfm_f hl (hb.min hl hm.2).2
 rw [e2, Finset.card_insert_of_notMem hf] at h1
 rw [eS] at hcard
 obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hpb, hqb, hh⟩ := hav
 have mapU : ∀ {u t0 f0}, u ≠ a → u ≠ b → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
     Uq (insert (op d a b) U) u t0 f0 := by
   intro u t0 f0 hua hub htf hu
   have hres := zfe htf.1 (hfm_f f0 htf.2) (e2 ▸ hl) (fun e => absurd e hua) (fun e => absurd e hub) hu
   rwa [ite_eq_right (by rintro (rfl | rfl); exacts [hua rfl, hub rfl])] at hres
 have hht' : Ht tm fm S1 p q := by
   rw [e2]; rw [e1] at hh
   obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
   exact ⟨⟨t, f1, f2, tf1, tf2, mapU hpa hpb tf1 u1, mapU hqa hqb tf2 u2⟩,
          ⟨f0, t1, t2, tf3, tf4, mapU hpa hpb tf3 u3, mapU hqa hqb tf4 u4⟩⟩
 have mp : p ∈ S1 := by rw [e2]; rw [eS] at hp; simp [hp]
 have mq : q ∈ S1 := by rw [e2]; rw [eS] at hq; simp [hq]
 have k1 := h3 _ mp _ mq hpq hht'; have c1 := h2 _ mp; have c2 := h2 _ mq; omega
lemma zfb {fm t : ℕ} {cov : List X} (haux : ∀ e ∈ cov, e.w.aux = zai false fm e.w.tt) (f : ℕ) :
   (zbg (1 <<< t) cov).testBit f = true ↔ fm.testBit f = true ∧ ∃ e ∈ cov, Sep e.w.tt t f := by
 induction cov with
 | nil => simp [zbg]
 | cons e es ih =>
   have haux_e := haux e (by simp)
   have ih' := ih fun e' he' => haux e' (by simp [he'])
   change (Bool.rec (motive := fun _ => ℕ) (Nat.lor e.w.aux (zbg (1 <<< t) es)) (zbg (1 <<< t) es)
     (Nat.beq (Nat.land e.w.tt (1 <<< t)) 0)).testBit f = true ↔ _
   rw [za7]
   cases het : e.w.tt.testBit t with
   | false =>
     simp only [Bool.not_false, ih']
     constructor
     · rintro ⟨hf, e', he', hs⟩; exact ⟨hf, e', by simp [he'], hs⟩
     · rintro ⟨hf, e', he', hs⟩
       rcases List.mem_cons.1 he' with rfl | he'
       · exact absurd hs.1 (by simp [het])
       · exact ⟨hf, e', he', hs⟩
   | true =>
     simp only [Bool.not_true]
     change (e.w.aux ||| zbg (1 <<< t) es).testBit f = true ↔ _
     rw [Nat.testBit_or, Bool.or_eq_true, haux_e, zbc, ih']
     simp only [Bool.and_eq_true, Bool.not_eq_true']
     constructor
     · rintro (⟨hf, hef⟩ | ⟨hf, e', he', hs⟩)
       · exact ⟨hf, e, by simp, het, hef⟩
       · exact ⟨hf, e', by simp [he'], hs⟩
     · rintro ⟨hf, e', he', hs⟩
       rcases List.mem_cons.1 he' with rfl | he'
       · exact Or.inl ⟨hf, hs.2⟩
       · exact Or.inr ⟨hf, e', he', hs⟩
lemma zfc {tm f : ℕ} {cov : List X} (haux : ∀ e ∈ cov, e.w.aux = zai true tm e.w.tt) (t : ℕ) :
   (zbh (1 <<< f) cov).testBit t = true ↔ tm.testBit t = true ∧ ∃ e ∈ cov, Sep e.w.tt t f := by
 induction cov with
 | nil => simp [zbh]
 | cons e es ih =>
   have haux_e := haux e (by simp)
   have ih' := ih fun e' he' => haux e' (by simp [he'])
   change (Bool.rec (motive := fun _ => ℕ) (zbh (1 <<< f) es) (Nat.lor e.w.aux (zbh (1 <<< f) es))
     (Nat.beq (Nat.land e.w.tt (1 <<< f)) 0)).testBit t = true ↔ _
   rw [za7]
   cases hef : e.w.tt.testBit f with
   | true =>
     simp only [Bool.not_true, ih']
     constructor
     · rintro ⟨ht, e', he', hs⟩; exact ⟨ht, e', by simp [he'], hs⟩
     · rintro ⟨ht, e', he', hs⟩
       rcases List.mem_cons.1 he' with rfl | he'
       · exact absurd hs.2 (by simp [hef])
       · exact ⟨ht, e', he', hs⟩
   | false =>
     simp only [Bool.not_false]
     change (e.w.aux ||| zbh (1 <<< f) es).testBit t = true ↔ _
     rw [Nat.testBit_or, Bool.or_eq_true, haux_e, zbi, ih']
     simp only [Bool.and_eq_true]
     constructor
     · rintro (⟨het, ht⟩ | ⟨ht, e', he', hs⟩)
       · exact ⟨ht, e, by simp, het, hef⟩
       · exact ⟨ht, e', by simp [he'], hs⟩
     · rintro ⟨ht, e', he', hs⟩
       rcases List.mem_cons.1 he' with rfl | he'
       · exact Or.inl ⟨hs.1, ht⟩
       · exact Or.inr ⟨ht, e', he', hs⟩
lemma zad {tm fm : ℕ} {S : Finset ℕ} {j n : ℕ}
   {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ} {Pi : ℕ → ℕ → ℕ → Prop}
   (hKS : KS tm fm S j f env c Pi) (hn : 1 ≤ n)
   {mode : Bool} {Xm Ym : ℕ} {cov : List X}
   (haux : ∀ e ∈ cov, e.w.aux = zai mode (bif mode then tm else fm) e.w.tt)
   (hX : ∀ t, Xm.testBit t = true → ∃ a ∈ S, c a = n ∧ ∃ i, TF tm fm t i ∧ Uq S a t i)
   (hY : ∀ i, Ym.testBit i = true → ∃ b ∈ S, c b = n ∧ ∃ t, TF tm fm t i ∧ Uq S b t i)
   (hcov : ∀ y ∈ S, 1 ≤ c y → c y ≤ n → ∃ e ∈ cov, e.w.tt = y) :
   za6 mode (bif mode then za0 fm else za0 tm) Xm Ym cov = true := by
 have hpi : ∀ t i, Xm.testBit t = true → Ym.testBit i = true →
     TF tm fm t i ∧ ∃ e ∈ cov, Sep e.w.tt t i := by
   intro t i ht hi
   obtain ⟨a, haS, hca, i1, tf1, u1⟩ := hX t ht
   obtain ⟨b, hbS, hcb, t1, tf2, u2⟩ := hY i hi
   have hp1 : Pi n t i1 := hca ▸ hKS.s2 a haS (by omega) t i1 (hKS.uq_env tf1 u1)
   have hp2 : Pi n t1 i := hcb ▸ hKS.s2 b hbS (by omega) t1 i (hKS.uq_env tf2 u2)
   have hpt : Pi n t i := hKS.piR n t i1 t1 i hp1 hp2
   obtain ⟨y, hyS, hc1, hc2, hsep⟩ := hKS.s3 n t i hn hpt
   obtain ⟨e, hec, hey⟩ := hcov y hyS hc1 hc2
   exact ⟨⟨tf1.1, tf2.2⟩, e, hec, hey ▸ hsep⟩
 cases mode with
 | false =>
   simp only [za6, Bool.cond_false]
   unfold rectCovT; rw [bR]
   cases Nat.beq Xm 0 with
   | true => rfl
   | false =>
     simp only [Bool.cond_false]
     have aux : ∀ bs : List ℕ, (∀ b ∈ bs, ∃ t, b = 1 <<< t) →
         List.rec (motive := fun _ => Bool) true
           (fun tb _ ih => Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false ih (Nat.beq (Nat.land Ym (zbg tb cov)) Ym))
             ih (Nat.beq (Nat.land Xm tb) 0)) bs = true := by
       intro bs hbs
       induction bs with
       | nil => rfl
       | cons tb rest ih =>
         obtain ⟨t, rfl⟩ := hbs tb (by simp)
         change Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false _ (Nat.beq (Nat.land Ym (zbg (1 <<< t) cov)) Ym))
           _ (Nat.beq (Nat.land Xm (1 <<< t)) 0) = true
         rw [za7]
         cases hxt : Xm.testBit t with
         | false => exact ih fun b hb => hbs b (by simp [hb])
         | true =>
           have heq : Nat.land Ym (zbg (1 <<< t) cov) = Ym := by
             apply Nat.eq_of_testBit_eq; intro i
             change (Ym &&& zbg (1 <<< t) cov).testBit i = Ym.testBit i
             rw [Nat.testBit_and]
             cases hyi : Ym.testBit i with
             | false => simp
             | true =>
               obtain ⟨tf, e, hec, hsep⟩ := hpi t i hxt hyi
               have hcr := (zfb haux i).2 ⟨tf.2, e, hec, hsep⟩
               simp [hcr]
           rw [heq, Nat.beq_refl]; exact ih fun b hb => hbs b (by simp [hb])
     exact aux (za0 tm) fun b hb => by obtain ⟨t, _, _, rfl⟩ := (zar tm b).1 hb; exact ⟨t, rfl⟩
 | true =>
   simp only [za6, Bool.cond_true]
   unfold rectCovF; rw [bR]
   cases Nat.beq Ym 0 with
   | true => rfl
   | false =>
     simp only [Bool.cond_false]
     have aux : ∀ bs : List ℕ, (∀ b ∈ bs, ∃ i, b = 1 <<< i) →
         List.rec (motive := fun _ => Bool) true
           (fun fb _ ih => Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false ih (Nat.beq (Nat.land Xm (zbh fb cov)) Xm))
             ih (Nat.beq (Nat.land Ym fb) 0)) bs = true := by
       intro bs hbs
       induction bs with
       | nil => rfl
       | cons fb rest ih =>
         obtain ⟨i, rfl⟩ := hbs fb (by simp)
         change Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false _ (Nat.beq (Nat.land Xm (zbh (1 <<< i) cov)) Xm))
           _ (Nat.beq (Nat.land Ym (1 <<< i)) 0) = true
         rw [za7]
         cases hyi : Ym.testBit i with
         | false => exact ih fun b hb => hbs b (by simp [hb])
         | true =>
           have heq : Nat.land Xm (zbh (1 <<< i) cov) = Xm := by
             apply Nat.eq_of_testBit_eq; intro t
             change (Xm &&& zbh (1 <<< i) cov).testBit t = Xm.testBit t
             rw [Nat.testBit_and]
             cases hxt : Xm.testBit t with
             | false => simp
             | true =>
               obtain ⟨tf, e, hec, hsep⟩ := hpi t i hxt hyi
               have hcr := (zfc haux t).2 ⟨tf.1, e, hec, hsep⟩
               simp [hcr]
           rw [heq, Nat.beq_refl]; exact ih fun b hb => hbs b (by simp [hb])
     exact aux (za0 fm) fun b hb => by obtain ⟨i, _, _, rfl⟩ := (zar fm b).1 hb; exact ⟨i, rfl⟩
lemma orX_bit {l : List X} {t : ℕ} : (orX l).testBit t = true ↔ ∃ e ∈ l, e.x.testBit t = true := by
 induction l with
 | nil => simp [orX]
 | cons e es ih =>
   change (e.x ||| orX es).testBit t = true ↔ _
   rw [Nat.testBit_or, Bool.or_eq_true, ih]
   simp
lemma orY_bit {l : List X} {f : ℕ} : (orY l).testBit f = true ↔ ∃ e ∈ l, e.y.testBit f = true := by
 induction l with
 | nil => simp [orY]
 | cons e es ih =>
   change (e.y ||| orY es).testBit f = true ↔ _
   rw [Nat.testBit_or, Bool.or_eq_true, ih]
   simp
lemma collectFree_mem {xs : List X} {e : X} : e ∈ zal xs ↔ e ∈ xs ∧ e.x = 0 := by
 induction xs with
 | nil => simp [zal]
 | cons a rest ih =>
   change e ∈ Bool.rec (motive := fun _ => List X) (zal rest) (a :: zal rest) (Nat.beq a.x 0) ↔ _
   cases h0 : Nat.beq a.x 0 with
   | true =>
     have ha0 : a.x = 0 := Nat.eq_of_beq_eq_true h0
     simp only [List.mem_cons, ih]
     constructor
     · rintro (rfl | ⟨h1, h2⟩); exact ⟨Or.inl rfl, ha0⟩; exact ⟨Or.inr h1, h2⟩
     · rintro ⟨rfl | h1, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2⟩
   | false =>
     have ha0 : a.x ≠ 0 := fun h => by rw [h, Nat.beq_refl] at h0; simp at h0
     simp only [ih, List.mem_cons]
     constructor
     · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
     · rintro ⟨rfl | h1, h2⟩; exact absurd h2 ha0; exact ⟨h1, h2⟩
lemma zei {r : List X} {col : ℕ → ℕ} :
   ∀ (cs : List Cm) (free : List X) (nt : List Cm),
     (∀ e ∈ free, e ∈ r) →
     (∀ c ∈ cs, CmOk r col c) → zaw cs →
     (∀ c ∈ nt, CmOk r col c ∧ c.b ≠ []) → zaw nt →
     (∀ c1 ∈ cs, ∀ c2 ∈ nt, ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false) →
     let pr := zey cs free nt
     (∀ e ∈ pr.1, e ∈ r) ∧ (∀ e ∈ free, e ∈ pr.1) ∧
     (∀ c ∈ cs, c.b = [] → ∀ e ∈ c.a, e ∈ pr.1) ∧
     (∀ c ∈ cs, c.b ≠ [] → c ∈ pr.2) ∧ (∀ c ∈ nt, c ∈ pr.2) ∧
     (∀ c ∈ pr.2, CmOk r col c ∧ c.b ≠ []) ∧ zaw pr.2 := by
 intro cs
 induction cs with
 | nil =>
   intro free nt hfr _ _ hnt hntd _
   exact ⟨hfr, fun _ h => h, by simp, by simp, fun _ h => h, hnt, hntd⟩
 | cons c rest ih =>
   intro free nt hfr hcs hcsd hnt hntd hcross
   have hc := hcs c (by simp)
   have hrest : ∀ c' ∈ rest, CmOk r col c' := fun c' hc' => hcs c' (by simp [hc'])
   rw [zaw, List.pairwise_cons] at hcsd
   rcases c with ⟨ca, cb⟩
   cases cb with
   | nil =>
     have hfr' : ∀ e ∈ appX ca free, e ∈ r := fun e he => by
       rcases appX_mem.1 he with h1 | h2
       · obtain ⟨⟨_, _, hca, _⟩, _⟩ := hc; exact (hca e h1).1
       · exact hfr e h2
     obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := ih (appX ca free) nt hfr' hrest hcsd.2 hnt hntd
       (fun c1 hc1 c2 hc2 => hcross c1 (by simp [hc1]) c2 hc2)
     refine ⟨q1, fun e he => q2 e (appX_mem.2 (Or.inr he)), ?_, ?_, q5, q6, q7⟩
     · intro c' hc' hc'b e he
       rcases List.mem_cons.1 hc' with rfl | hc'
       · exact q2 e (appX_mem.2 (Or.inl he))
       · exact q3 c' hc' hc'b e he
     · intro c' hc' hc'b
       rcases List.mem_cons.1 hc' with rfl | hc'
       · exact absurd rfl hc'b
       · exact q4 c' hc' hc'b
   | cons b1 tb =>
     have hcne : (b1 :: tb) ≠ [] := by simp
     have hnt' : ∀ c' ∈ (⟨ca, b1 :: tb⟩ : Cm) :: nt, CmOk r col c' ∧ c'.b ≠ [] := fun c' hc' =>
       (List.mem_cons.1 hc').elim (fun e => e ▸ ⟨hc, hcne⟩) (hnt c')
     have hntd' : zaw (⟨ca, b1 :: tb⟩ :: nt) := List.pairwise_cons.2 ⟨fun c2 hc2 => hcross ⟨ca, b1 :: tb⟩ (by simp) c2 hc2, hntd⟩
     have hcross' : ∀ c1 ∈ rest, ∀ c2 ∈ (⟨ca, b1 :: tb⟩ : Cm) :: nt, ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false := by
       intro c1 hc1 c2 hc2 e1 he1 e2 he2
       rcases List.mem_cons.1 hc2 with rfl | hc2
       · rw [zax]; exact hcsd.1 c1 hc1 e2 he2 e1 he1
       · exact hcross c1 (by simp [hc1]) c2 hc2 e1 he1 e2 he2
     obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := ih free (⟨ca, b1 :: tb⟩ :: nt) hfr hrest hcsd.2 hnt' hntd' hcross'
     refine ⟨q1, q2, ?_, ?_, fun c' hc' => q5 c' (by simp [hc']), q6, q7⟩
     · intro c' hc' hc'b
       rcases List.mem_cons.1 hc' with rfl | hc'
       · exact absurd hc'b hcne
       · exact q3 c' hc' hc'b
     · intro c' hc' hc'b
       rcases List.mem_cons.1 hc' with rfl | hc'
       · exact q5 ⟨ca, b1 :: tb⟩ (by simp)
       · exact q4 c' hc' hc'b
lemma zcf {tm fm : ℕ} {S : Finset ℕ}
   {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ} {Pi : ℕ → ℕ → ℕ → Prop}
   (hKS : KS tm fm S 1 f env c Pi) {mode : Bool}
   {v : List W} {xs : List X} (hrep : Rep v S) (hmap : xs.map X.w = v)
   (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (haux : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt) :
   ∀ (nt : List Cm) (x1 y1 : ℕ) (cov : List X),
     (∀ cm ∈ nt, CmOk xs c cm) →
     (∀ e ∈ cov, e ∈ xs) →
     (∀ e ∈ xs, c e.w.tt = 1 → e ∈ cov ∨ ∃ cm ∈ nt, e ∈ cm.a ∨ e ∈ cm.b) →
     (∀ t, x1.testBit t = true → ∃ a ∈ S, c a = 1 ∧ ∃ i, TF tm fm t i ∧ Uq S a t i) →
     (∀ i, y1.testBit i = true → ∃ a ∈ S, c a = 1 ∧ ∃ t, TF tm fm t i ∧ Uq S a t i) →
     za9 mode (bif mode then za0 fm else za0 tm) nt x1 y1 cov = true := by
 intro nt
 have hauxX : ∀ e ∈ xs, e.w.aux = zai mode (bif mode then tm else fm) e.w.tt := fun e he =>
   haux e.w (hmap ▸ List.mem_map_of_mem he)
 have hmemS : ∀ e ∈ xs, e.w.tt ∈ S := fun e he => hrep.mem.2 ⟨e.w, hmap ▸ List.mem_map_of_mem he, rfl⟩
 induction nt with
 | nil =>
   intro x1 y1 cov _ hcovsub hcov1 hx1 hy1
   refine zad hKS (by omega) (fun e he => hauxX e (hcovsub e he)) hx1 hy1 ?_
   intro y hyS hc1 hc2
   have hcy : c y = 1 := by omega
   obtain ⟨w, hwv, rfl⟩ := hrep.mem.1 hyS
   obtain ⟨e, hexs, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hwv)
   rcases hcov1 e hexs hcy with hec | ⟨cm, hcm, _⟩
   · exact ⟨e, hec, rfl⟩
   · simp at hcm
 | cons cm rest ih =>
   intro x1 y1 cov hnt hcovsub hcov1 hx1 hy1
   obtain ⟨⟨κ, hκ, hca, hcb⟩, _⟩ := hnt cm (by simp)
   have hrest : ∀ cm' ∈ rest, CmOk xs c cm' := fun cm' h' => hnt cm' (by simp [h'])
   change (stA (orX cm.a) fun xa => stA (orY cm.a) fun ya =>
     stA (orX cm.b) fun xb => stA (orY cm.b) fun yb =>
     fun x1 y1 cov =>
       Bool.rec (motive := fun _ => Bool)
         (za9 mode (bif mode then za0 fm else za0 tm) rest (Nat.lor x1 xb) (Nat.lor y1 yb) (appX cm.b cov))
         true
         (za9 mode (bif mode then za0 fm else za0 tm) rest (Nat.lor x1 xa) (Nat.lor y1 ya) (appX cm.a cov))) x1 y1 cov = true
   simp only [zb0]
   by_cases hκ1 : κ = 1
   · subst hκ1
     have hA : za9 mode (bif mode then za0 fm else za0 tm) rest
         (Nat.lor x1 (orX cm.a)) (Nat.lor y1 (orY cm.a)) (appX cm.a cov) = true := by
       refine ih _ _ _ hrest (fun e he => (appX_mem.1 he).elim (fun h => (hca e h).1) (hcovsub e)) ?_ ?_ ?_
       · intro e he hce
         rcases hcov1 e he hce with hec | ⟨cm', hcm', hecm'⟩
         · exact Or.inl (appX_mem.2 (Or.inr hec))
         · rcases List.mem_cons.1 hcm' with rfl | hcm'
           · rcases hecm' with ha | hb
             · exact Or.inl (appX_mem.2 (Or.inl ha))
             · have := (hcb e hb).2.2; omega
           · exact Or.inr ⟨cm', hcm', hecm'⟩
       · intro t ht; change (x1 ||| orX cm.a).testBit t = true at ht
         rw [Nat.testBit_or, Bool.or_eq_true, orX_bit] at ht
         rcases ht with ht | ⟨e, hea, het⟩
         · exact hx1 t ht
         · obtain ⟨hexs, _, hce⟩ := hca e hea
           exact ⟨e.w.tt, hmemS e hexs, hce, ((hxok e hexs).1 t).1 het⟩
       · intro i hi; change (y1 ||| orY cm.a).testBit i = true at hi
         rw [Nat.testBit_or, Bool.or_eq_true, orY_bit] at hi
         rcases hi with hi | ⟨e, hea, hei⟩
         · exact hy1 i hi
         · obtain ⟨hexs, _, hce⟩ := hca e hea
           exact ⟨e.w.tt, hmemS e hexs, hce, ((hxok e hexs).2 i).1 hei⟩
     rw [hA]
   · have hκ0 : κ = 0 := by omega
     subst hκ0
     have hB : za9 mode (bif mode then za0 fm else za0 tm) rest
         (Nat.lor x1 (orX cm.b)) (Nat.lor y1 (orY cm.b)) (appX cm.b cov) = true := by
       refine ih _ _ _ hrest (fun e he => (appX_mem.1 he).elim (fun h => (hcb e h).1) (hcovsub e)) ?_ ?_ ?_
       · intro e he hce
         rcases hcov1 e he hce with hec | ⟨cm', hcm', hecm'⟩
         · exact Or.inl (appX_mem.2 (Or.inr hec))
         · rcases List.mem_cons.1 hcm' with rfl | hcm'
           · rcases hecm' with ha | hb
             · have := (hca e ha).2.2; omega
             · exact Or.inl (appX_mem.2 (Or.inl hb))
           · exact Or.inr ⟨cm', hcm', hecm'⟩
       · intro t ht; change (x1 ||| orX cm.b).testBit t = true at ht
         rw [Nat.testBit_or, Bool.or_eq_true, orX_bit] at ht
         rcases ht with ht | ⟨e, heb, het⟩
         · exact hx1 t ht
         · obtain ⟨hexs, _, hce⟩ := hcb e heb
           exact ⟨e.w.tt, hmemS e hexs, hce, ((hxok e hexs).1 t).1 het⟩
       · intro i hi; change (y1 ||| orY cm.b).testBit i = true at hi
         rw [Nat.testBit_or, Bool.or_eq_true, orY_bit] at hi
         rcases hi with hi | ⟨e, heb, hei⟩
         · exact hy1 i hi
         · obtain ⟨hexs, _, hce⟩ := hcb e heb
           exact ⟨e.w.tt, hmemS e hexs, hce, ((hxok e hexs).2 i).1 hei⟩
     rw [hB]; cases za9 mode (bif mode then za0 fm else za0 tm) rest
       (Nat.lor x1 (orX cm.a)) (Nat.lor y1 (orY cm.a)) (appX cm.a cov) <;> rfl
lemma zdm {tm fm : ℕ} {S : Finset ℕ} {xs : List X} {col : ℕ → ℕ} {nt : List Cm}
   (hmemS : ∀ e ∈ xs, e.w.tt ∈ S)
   (h0S : 0 ∉ S)
   (hinj : ∀ e1 ∈ xs, ∀ e2 ∈ xs, e1.w.tt = e2.w.tt → e1 = e2)
   (hrefl : ∀ e ∈ xs, e.x ≠ 0 → hit e e = true)
   (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (hnt : ∀ c ∈ nt, CmOk xs col c ∧ c.b ≠ []) (hntd : zaw nt) :
   let vc := zch nt
   (vc.1 = 0 ∧ zbe xs) ∨
   (vc.1 ≠ 0 ∧ ∀ x ∈ S, za8 vc.1 vc.2 x = false → za4 tm fm S x) := by
 have hne_col : ∀ {κ : ℕ} {w1 w2 : X}, κ ≤ 1 → col w1.w.tt = κ → col w2.w.tt = 1 - κ → w1.w.tt ≠ w2.w.tt :=
   fun {_ w1 w2} hκ c1 c2 e => by rw [e] at c1; omega
 have hne_f : ∀ {w1 w2 : X}, w1 ∈ xs → w2 ∈ xs → w1 ≠ w2 → w1.w.tt ≠ w2.w.tt :=
   fun {w1 w2} hw1 hw2 hne e => hne (hinj w1 hw1 w2 hw2 e)
 cases nt with
 | nil =>
   right; refine ⟨by decide, fun x _ hf => ?_⟩
   simp [zch, za8] at hf
 | cons c rest =>
   cases rest with
   | cons c2 t =>
     left; refine ⟨rfl, ?_⟩
     obtain ⟨⟨⟨κ1, hκ1, ha1, hb1⟩, ⟨_, hconn1⟩, _, _⟩, hne1⟩ := hnt c (by simp)
     obtain ⟨⟨⟨κ2, hκ2, ha2, hb2⟩, ⟨_, hconn2⟩, _, _⟩, hne2⟩ := hnt c2 (by simp)
     obtain ⟨b1, hb1m⟩ := List.exists_mem_of_ne_nil c.b hne1
     obtain ⟨a1, ha1m, hh1⟩ := (hconn1 hne1).2 b1 hb1m
     obtain ⟨b2, hb2m⟩ := List.exists_mem_of_ne_nil c2.b hne2
     obtain ⟨a2, ha2m, hh2⟩ := (hconn2 hne2).2 b2 hb2m
     obtain ⟨ra1, xa1, ca1⟩ := ha1 a1 ha1m
     obtain ⟨rb1, xb1, cb1⟩ := hb1 b1 hb1m
     obtain ⟨ra2, xa2, ca2⟩ := ha2 a2 ha2m
     obtain ⟨rb2, xb2, cb2⟩ := hb2 b2 hb2m
     rw [zaw, List.pairwise_cons] at hntd
     have hdis := hntd.1 c2 (by simp)
     have mkNe : ∀ {e1 e2 : X}, e1 ∈ c.a ++ c.b → e2 ∈ c2.a ++ c2.b → e1 ∈ xs → e2 ∈ xs → e1.x ≠ 0 → e1.w.tt ≠ e2.w.tt := by
       intro e1 e2 hm1 hm2 hr1 hr2 hx1
       have hnh := hdis e1 hm1 e2 hm2
       have hne : e1 ≠ e2 := fun e => by rw [← e, hrefl e1 hr1 hx1] at hnh; simp at hnh
       exact hne_f hr1 hr2 hne
     exact ⟨a1, b1, a2, b2, ra1, rb1, ra2, rb2, xa1, xb1, xa2, xb2, hh1, hh2,
       hne_col hκ1 ca1 cb1, hne_col hκ2 ca2 cb2,
       mkNe (List.mem_append_left _ ha1m) (List.mem_append_left _ ha2m) ra1 ra2 xa1,
       mkNe (List.mem_append_left _ ha1m) (List.mem_append_right _ hb2m) ra1 rb2 xa1,
       mkNe (List.mem_append_right _ hb1m) (List.mem_append_left _ ha2m) rb1 ra2 xb1,
       mkNe (List.mem_append_right _ hb1m) (List.mem_append_right _ hb2m) rb1 rb2 xb1⟩
   | nil =>
     obtain ⟨⟨⟨κ, hκ, hca, hcb⟩, ⟨_, hconn⟩, hnda, hndb⟩, hcne⟩ := hnt c (by simp)
     obtain ⟨hconnA, hconnB⟩ := hconn hcne
     rcases c with ⟨ca, cb⟩
     dsimp only at hca hcb hconnA hconnB hnda hndb hcne
     cases ca with
     | nil =>
       obtain ⟨b1, hb1⟩ := List.exists_mem_of_ne_nil cb hcne
       obtain ⟨a1, ha1, _⟩ := hconnB b1 hb1
       simp at ha1
     | cons a1 ta =>
       cases cb with
       | nil => exact absurd rfl hcne
       | cons b1 tb =>
         have ha1m : a1 ∈ a1 :: ta := by simp
         have hb1m : b1 ∈ b1 :: tb := by simp
         obtain ⟨ra1, xa1, ca1⟩ := hca a1 ha1m
         obtain ⟨rb1, xb1, cb1⟩ := hcb b1 hb1m
         have ha1ne0 : a1.w.tt ≠ 0 := fun e => h0S (e ▸ hmemS a1 ra1)
         have hb1ne0 : b1.w.tt ≠ 0 := fun e => h0S (e ▸ hmemS b1 rb1)
         cases ta with
         | nil =>
           cases tb with
           | nil =>
             right
             change a1.w.tt ≠ 0 ∧ ∀ x ∈ S, za8 a1.w.tt b1.w.tt x = false → za4 tm fm S x
             refine ⟨ha1ne0, fun x _ hfa => ?_⟩
             have hne_ab : a1.w.tt ≠ b1.w.tt := hne_col hκ ca1 cb1
             obtain ⟨b', hb', hh⟩ := hconnA a1 ha1m
             rw [List.mem_singleton] at hb'; rw [hb'] at hh
             unfold za8 at hfa; simp only [bR] at hfa
             have hxa : x ≠ a1.w.tt := by
               intro e; subst e
               cases h1 : Nat.beq a1.w.tt 1 <;> simp [h1] at hfa
             have hxb : x ≠ b1.w.tt := by
               intro e; subst e
               cases h1 : Nat.beq a1.w.tt 1 <;> cases h2 : Nat.beq b1.w.tt a1.w.tt <;> simp [h1, h2] at hfa
             exact ⟨a1.w.tt, b1.w.tt, hmemS a1 ra1, hmemS b1 rb1, hne_ab, hxa.symm, hxb.symm,
               zbl (hxok a1 ra1) (hxok b1 rb1) hh⟩
           | cons b2 tb2 =>
             right
             change a1.w.tt ≠ 0 ∧ ∀ x ∈ S, za8 a1.w.tt 0 x = false → za4 tm fm S x
             refine ⟨ha1ne0, fun x _ hfa => ?_⟩
             have hb2m : b2 ∈ b1 :: b2 :: tb2 := by simp
             obtain ⟨rb2, xb2, cb2⟩ := hcb b2 hb2m
             have hnb12 : b1 ≠ b2 := by rw [List.nodup_cons] at hndb; intro e; exact hndb.1 (by simp [e])
             have hnb12t : b1.w.tt ≠ b2.w.tt := hne_f rb1 rb2 hnb12
             have hxa : x ≠ a1.w.tt := by
               unfold za8 at hfa; simp only [bR] at hfa
               intro e; subst e; cases h1 : Nat.beq a1.w.tt 1 <;> simp [h1] at hfa
             obtain ⟨a', ha', hh1⟩ := hconnB b1 hb1m
             rw [List.mem_singleton] at ha'; rw [ha'] at hh1
             obtain ⟨a'', ha'', hh2⟩ := hconnB b2 hb2m
             rw [List.mem_singleton] at ha''; rw [ha''] at hh2
             by_cases hxb1 : x = b1.w.tt
             · exact ⟨a1.w.tt, b2.w.tt, hmemS a1 ra1, hmemS b2 rb2, hne_col hκ ca1 cb2, hxa.symm,
                 fun e => hnb12t (hxb1.symm.trans e.symm), zbl (hxok a1 ra1) (hxok b2 rb2) hh2⟩
             · exact ⟨a1.w.tt, b1.w.tt, hmemS a1 ra1, hmemS b1 rb1, hne_col hκ ca1 cb1, hxa.symm,
                 fun e => hxb1 e.symm, zbl (hxok a1 ra1) (hxok b1 rb1) hh1⟩
         | cons a2 ta2 =>
           have ha2m : a2 ∈ a1 :: a2 :: ta2 := by simp
           obtain ⟨ra2, xa2, ca2⟩ := hca a2 ha2m
           have hna12 : a1 ≠ a2 := by rw [List.nodup_cons] at hnda; intro e; exact hnda.1 (by simp [e])
           have hna12t : a1.w.tt ≠ a2.w.tt := hne_f ra1 ra2 hna12
           cases tb with
           | nil =>
             right
             change b1.w.tt ≠ 0 ∧ ∀ x ∈ S, za8 b1.w.tt 0 x = false → za4 tm fm S x
             refine ⟨hb1ne0, fun x _ hfa => ?_⟩
             have hxb : x ≠ b1.w.tt := by
               unfold za8 at hfa; simp only [bR] at hfa
               intro e; subst e; cases h1 : Nat.beq b1.w.tt 1 <;> simp [h1] at hfa
             obtain ⟨b', hb', hh1⟩ := hconnA a1 ha1m
             rw [List.mem_singleton] at hb'; rw [hb'] at hh1
             obtain ⟨b'', hb'', hh2⟩ := hconnA a2 ha2m
             rw [List.mem_singleton] at hb''; rw [hb''] at hh2
             by_cases hxa1 : x = a1.w.tt
             · exact ⟨a2.w.tt, b1.w.tt, hmemS a2 ra2, hmemS b1 rb1, hne_col hκ ca2 cb1,
                 fun e => hna12t (hxa1.symm.trans e.symm), hxb.symm, zbl (hxok a2 ra2) (hxok b1 rb1) hh2⟩
             · exact ⟨a1.w.tt, b1.w.tt, hmemS a1 ra1, hmemS b1 rb1, hne_col hκ ca1 cb1,
                 fun e => hxa1 e.symm, hxb.symm, zbl (hxok a1 ra1) (hxok b1 rb1) hh1⟩
           | cons b2 tb2 =>
             left
             change (0 : ℕ) = 0 ∧ zbe xs
             refine ⟨rfl, ?_⟩
             have hb2m : b2 ∈ b1 :: b2 :: tb2 := by simp
             have hnb12 : b1 ≠ b2 := by rw [List.nodup_cons] at hndb; intro e; exact hndb.1 (by simp [e])
             obtain ⟨y1, hy1, h1⟩ := hconnA a1 ha1m
             obtain ⟨y2, hy2, h2⟩ := hconnA a2 ha2m
             have mkPair : ∀ {p1 p2 q1 q2 : X}, p1 ∈ a1 :: a2 :: ta2 → p2 ∈ a1 :: a2 :: ta2 → q1 ∈ b1 :: b2 :: tb2 → q2 ∈ b1 :: b2 :: tb2 →
                 p1 ≠ p2 → q1 ≠ q2 → hit p1 q1 = true → hit p2 q2 = true → zbe xs := by
               intro p1 p2 q1 q2 hp1 hp2 hq1 hq2 hnp hnq hh1 hh2
               obtain ⟨r1, x1, c1⟩ := hca p1 hp1
               obtain ⟨r2, x2, c2⟩ := hcb q1 hq1
               obtain ⟨r3, x3, c3⟩ := hca p2 hp2
               obtain ⟨r4, x4, c4⟩ := hcb q2 hq2
               exact ⟨p1, q1, p2, q2, r1, r2, r3, r4, x1, x2, x3, x4, hh1, hh2,
                 hne_col hκ c1 c2, hne_col hκ c3 c4, hne_f r1 r3 hnp, hne_col hκ c1 c4,
                 (hne_col hκ c3 c2).symm, hne_f r2 r4 hnq⟩
             by_cases hy12 : y1 = y2
             · obtain ⟨y3, hy3, hne_y13⟩ : ∃ y3 ∈ b1 :: b2 :: tb2, y1 ≠ y3 := by
                 by_cases e : y1 = b1
                 · exact ⟨b2, hb2m, by rw [e]; exact hnb12⟩
                 · exact ⟨b1, hb1m, e⟩
               obtain ⟨x3, hx3, h3⟩ := hconnB y3 hy3
               by_cases hx13 : a1 = x3
               · subst hx13; exact mkPair ha1m ha2m hy3 hy2 hna12 (by rw [← hy12]; exact hne_y13.symm) h3 h2
               · exact mkPair ha1m hx3 hy1 hy3 hx13 hne_y13 h1 h3
             · exact mkPair ha1m ha2m hy1 hy2 hna12 hy12 h1 h2
lemma zed {col : ℕ → ℕ} :
   ∀ (xs r : List X) (cs : List Cm),
     (∀ w ∈ xs, col w.w.tt ≤ 1) →
     (∀ e1 ∈ xs ++ r, ∀ e2 ∈ xs ++ r, e1.w.tt = e2.w.tt → e1 = e2) →
     (∀ e ∈ xs ++ r, e.x ≠ 0 → hit e e = true) →
     (∀ c ∈ cs, CmOk r col c) → zaw cs →
     (∀ e ∈ r, e.x ≠ 0 → ∃ c ∈ cs, e ∈ c.a ∨ e ∈ c.b) →
     (∀ w ∈ xs, ∀ w' ∈ r, w.x ≠ 0 → w'.x ≠ 0 → hit w w' = true → col w.w.tt ≠ col w'.w.tt) →
     xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = true → col b.w.tt ≠ col a.w.tt) →
     ∃ cs', (∀ k : List Cm → Bool,
         List.rec (motive := fun _ => List Cm → Bool) k
           (fun f _ ih cs => Bool.rec (motive := fun _ => Bool) (zf7 ih f cs [f] [] []) (ih cs) (Nat.beq f.x 0))
           xs cs = k cs') ∧
       (∀ c ∈ cs', CmOk (xs ++ r) col c) ∧ zaw cs' ∧
       (∀ e ∈ xs ++ r, e.x ≠ 0 → ∃ c ∈ cs', e ∈ c.a ∨ e ∈ c.b) := by
 intro xs
 induction xs with
 | nil => intro r cs _ _ _ h2 h2d hcov _ _; exact ⟨cs, fun _ => rfl, h2, h2d, hcov⟩
 | cons f xs ih =>
   intro r cs h1 hinj hrefl h2 h2d hcov h3 h4
   rw [List.pairwise_cons] at h4
   have hinj' : ∀ e1 ∈ xs ++ (f :: r), ∀ e2 ∈ xs ++ (f :: r), e1.w.tt = e2.w.tt → e1 = e2 := fun e1 he1 e2 he2 =>
     hinj e1 (by simp at he1 ⊢; tauto) e2 (by simp at he2 ⊢; tauto)
   have hrefl' : ∀ e ∈ xs ++ (f :: r), e.x ≠ 0 → hit e e = true := fun e he => hrefl e (by simp at he ⊢; tauto)
   have mv : ∀ x, x ∈ xs ++ (f :: r) ↔ x ∈ (f :: xs) ++ r := fun x => by simp; tauto
   have liftCm : ∀ {c : Cm}, CmOk (xs ++ (f :: r)) col c → CmOk ((f :: xs) ++ r) col c := fun {c} h => by
     obtain ⟨⟨κ, hκ, ha, hb⟩, rest⟩ := h
     exact ⟨⟨κ, hκ, fun e he => by obtain ⟨q1, q2, q3⟩ := ha e he; exact ⟨(mv e).1 q1, q2, q3⟩,
                   fun e he => by obtain ⟨q1, q2, q3⟩ := hb e he; exact ⟨(mv e).1 q1, q2, q3⟩⟩, rest⟩
   cases h0 : Nat.beq f.x 0 with
   | true =>
     have hfx0 : f.x = 0 := Nat.eq_of_beq_eq_true h0
     have liftC : ∀ c ∈ cs, CmOk (f :: r) col c := fun c hc => by
       obtain ⟨⟨κ, hκ, ha, hb⟩, hrest⟩ := h2 c hc
       exact ⟨⟨κ, hκ, fun e he => by obtain ⟨q1, q2, q3⟩ := ha e he; exact ⟨by simp [q1], q2, q3⟩,
                     fun e he => by obtain ⟨q1, q2, q3⟩ := hb e he; exact ⟨by simp [q1], q2, q3⟩⟩, hrest⟩
     have hcov' : ∀ e ∈ f :: r, e.x ≠ 0 → ∃ c ∈ cs, e ∈ c.a ∨ e ∈ c.b := fun e he hex => by
       rcases List.mem_cons.1 he with rfl | he
       · exact absurd hfx0 hex
       · exact hcov e he hex
     obtain ⟨cs', hk, hcm, hd, hcov2⟩ := ih (f :: r) cs (fun x hx => h1 x (by simp [hx])) hinj' hrefl' liftC h2d hcov'
       (fun x hx w' hw' => by
         simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
         · intro _ hfx; exact absurd hfx0 hfx
         · exact h3 x (by simp [hx]) w' hw') h4.2
     refine ⟨cs', fun k => ?_, fun c hc => liftCm (hcm c hc), hd, fun e he hex => hcov2 e ((mv e).2 he) hex⟩
     change Bool.rec (motive := fun _ => Bool) _ _ (Nat.beq f.x 0) = _
     rw [h0]; exact hk k
   | false =>
     have hfx : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
     have hf1 : col f.w.tt ≤ 1 := h1 f (by simp)
     have hstep : ∀ (cs0 : List Cm) (S O : List X) (Q : List Cm),
         (∀ c ∈ cs0, CmOk r col c) → zaw cs0 →
         (∀ c ∈ Q, CmOk (f :: r) col c) → zaw Q →
         (∀ c1 ∈ cs0, ∀ c2 ∈ Q, ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false) →
         (∀ e ∈ S, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = col f.w.tt) →
         (∀ e ∈ O, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = 1 - col f.w.tt) →
         S.Nodup → O.Nodup → f ∈ S →
         (O = [] → S = [f]) →
         (O ≠ [] → (∀ e ∈ S, ∃ e' ∈ O, hit e e' = true) ∧ (∀ e' ∈ O, ∃ e ∈ S, hit e e' = true)) →
         (∀ c ∈ cs0, ∀ e1 ∈ c.a ++ c.b, (∀ e2 ∈ O, hit e1 e2 = false) ∧ (∀ e2 ∈ S, e2 ≠ f → hit e1 e2 = false)) →
         (∀ c ∈ Q, ∀ e1 ∈ c.a ++ c.b, ∀ e2 ∈ S ++ O, hit e1 e2 = false) →
         (∀ e ∈ f :: r, e.x ≠ 0 → e ∈ S ∨ e ∈ O ∨ (∃ c ∈ cs0, e ∈ c.a ∨ e ∈ c.b) ∨ (∃ c ∈ Q, e ∈ c.a ∨ e ∈ c.b)) →
         ∃ cs', (∀ k : List Cm → Bool, zf7 k f cs0 S O Q = k cs') ∧
           (∀ c ∈ cs', CmOk (f :: r) col c) ∧ zaw cs' ∧
           (∀ e ∈ f :: r, e.x ≠ 0 → ∃ c ∈ cs', e ∈ c.a ∨ e ∈ c.b) := by
       intro cs0
       induction cs0 with
       | nil =>
         intro S O Q _ _ hQ hQd _ hS hO hSnd hOnd hfS hO0 hO1 _ hQSO hcov0
         refine ⟨⟨S, O⟩ :: Q, fun _ => rfl, ?_, ?_, ?_⟩
         · intro c hc; rcases List.mem_cons.1 hc with rfl | hc
           · exact ⟨⟨col f.w.tt, hf1, hS, hO⟩, ⟨fun h0' => ⟨f, hO0 h0'⟩, hO1⟩, hSnd, hOnd⟩
           · exact hQ c hc
         · rw [zaw, List.pairwise_cons]
           exact ⟨fun c2 hc2 e1 he1 e2 he2 => by rw [zax]; exact hQSO c2 hc2 e2 he2 e1 he1, hQd⟩
         · intro e he hex
           rcases hcov0 e he hex with h | h | ⟨c, hc, _⟩ | ⟨c, hc, hce⟩
           · exact ⟨⟨S, O⟩, by simp, Or.inl h⟩
           · exact ⟨⟨S, O⟩, by simp, Or.inr h⟩
           · simp at hc
           · exact ⟨c, by simp [hc], hce⟩
       | cons c cs0 ih0 =>
         intro S O Q hcs0 hcsd0 hQ hQd hcsQ hS hO hSnd hOnd hfS hO0 hO1 hcsSO hQSO hcov0
         have hc := hcs0 c (by simp)
         have hcs' : ∀ c' ∈ cs0, CmOk r col c' := fun c' h' => hcs0 c' (by simp [h'])
         rw [zaw, List.pairwise_cons] at hcsd0
         obtain ⟨⟨κ, hκ, ha, hb⟩, ⟨hcb0, hcb1⟩, hnda, hndb⟩ := hc
         have hA : hits f c.a = true → κ = 1 - col f.w.tt := by
           intro h; obtain ⟨x, hx, hhx⟩ := hits_eq_true.1 h; obtain ⟨xr, xx, xc⟩ := ha x hx
           have := h3 f (by simp) x xr hfx xx hhx; omega
         have hB : hits f c.b = true → κ = col f.w.tt := by
           intro h; obtain ⟨x, hx, hhx⟩ := hits_eq_true.1 h; obtain ⟨xr, xx, xc⟩ := hb x hx
           have := h3 f (by simp) x xr hfx xx hhx; omega
         have up : ∀ {κ' : ℕ} {L : List X}, (∀ e ∈ L, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = κ') → ∀ e ∈ L, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = κ' := by
           intro κ' L h e he; obtain ⟨q1, q2, q3⟩ := h e he; exact ⟨by simp [q1], q2, q3⟩
         have hc_refl : ∀ e ∈ c.a ++ c.b, hit e e = true := by
           intro e he; rw [List.mem_append] at he
           rcases he with ha' | hb'
           · obtain ⟨er, ex, _⟩ := ha e ha'; exact hrefl e (by simp [er]) ex
           · obtain ⟨er, ex, _⟩ := hb e hb'; exact hrefl e (by simp [er]) ex
         have hcs_so : ∀ c' ∈ cs0, ∀ e1 ∈ c'.a ++ c'.b, ∀ e2 ∈ c.a ++ c.b, hit e1 e2 = false := fun c' hc' e1 he1 e2 he2 => by
           rw [zax]; exact hcsd0.1 c' hc' e2 he2 e1 he1
         have hdisjO : ∀ e ∈ c.a ++ c.b, e ∉ O := fun e he hm => by
           have := (hcsSO c (by simp) e he).1 e hm; rw [hc_refl e he] at this; simp at this
         have hnohit_mem : ∀ {L : List X}, hits f L = false → ∀ e ∈ L, hit f e = false := by
           intro L hnh e he
           cases h' : hit f e
           · rfl
           · exfalso; have := hits_eq_true.2 ⟨e, he, h'⟩; rw [this] at hnh; simp at hnh
         have hdisjS_of_nohit : ∀ {L : List X}, (∀ e ∈ L, e ∈ c.a ++ c.b) → hits f L = false → ∀ e ∈ L, e ∉ S := by
           intro L hsub hnh e he hm
           by_cases hef : e = f
           · subst hef; have := hnohit_mem hnh e he; rw [hc_refl e (hsub e he)] at this; simp at this
           · have := (hcsSO c (by simp) e (hsub e he)).2 e hm hef; rw [hc_refl e (hsub e he)] at this; simp at this
         have hconn_old : ∀ {S' O' : List X}, (∀ e ∈ S, e ∈ S') → (∀ e ∈ O, e ∈ O') →
             (∃ e' ∈ O', hit f e' = true) →
             (∀ e ∈ S, ∃ e' ∈ O', hit e e' = true) ∧ (∀ e' ∈ O, ∃ e ∈ S', hit e e' = true) := by
           intro S' O' hSS hOO hfe'
           by_cases hO_empty : O = []
           · subst hO_empty; rw [hO0 rfl]
             exact ⟨fun e he => by simp at he; subst he; exact hfe', by simp⟩
           · obtain ⟨q1, q2⟩ := hO1 hO_empty
             exact ⟨fun e he => by obtain ⟨e', he', hh⟩ := q1 e he; exact ⟨e', hOO e' he', hh⟩,
                    fun e' he' => by obtain ⟨e, he, hh⟩ := q2 e' he'; exact ⟨e, hSS e he, hh⟩⟩
         cases hha : hits f c.a with
         | true =>
           have hκe := hA hha
           have hhb : hits f c.b = false := by
             cases h' : hits f c.b
             · rfl
             · exfalso; have := hB h'; omega
           have h1k : 1 - κ = col f.w.tt := by omega
           obtain ⟨x0, hx0, hfx0⟩ := hits_eq_true.1 hha
           have hc_ne : c.b ≠ [] → (∀ e ∈ c.a, ∃ e' ∈ c.b, hit e e' = true) ∧ (∀ e' ∈ c.b, ∃ e ∈ c.a, hit e e' = true) := hcb1
           have hO_ne : ∀ e ∈ appX c.b S, ∃ e' ∈ appX c.a O, hit e e' = true := by
             intro e he
             rcases appX_mem.1 he with h1' | h2'
             · have hne : c.b ≠ [] := fun e' => by rw [e'] at h1'; simp at h1'
               obtain ⟨e', he', hh⟩ := (hc_ne hne).2 e h1'
               exact ⟨e', appX_mem.2 (Or.inl he'), by rw [zax]; exact hh⟩
             · exact (hconn_old (S' := appX c.b S) (O' := appX c.a O) (fun e' h => appX_mem.2 (Or.inr h)) (fun e' h => appX_mem.2 (Or.inr h)) ⟨x0, appX_mem.2 (Or.inl hx0), hfx0⟩).1 e h2'
           have hS_ne : ∀ e' ∈ appX c.a O, ∃ e ∈ appX c.b S, hit e e' = true := by
             intro e' he'
             rcases appX_mem.1 he' with h1' | h2'
             · by_cases hne : c.b = []
               · obtain ⟨u, hu⟩ := hcb0 hne
                 rw [hu, List.mem_singleton] at h1' hx0
                 subst h1' hx0
                 exact ⟨f, appX_mem.2 (Or.inr hfS), hfx0⟩
               · obtain ⟨e, he, hh⟩ := (hc_ne hne).1 e' h1'
                 exact ⟨e, appX_mem.2 (Or.inl he), by rw [zax]; exact hh⟩
             · exact (hconn_old (S' := appX c.b S) (O' := appX c.a O) (fun e' h => appX_mem.2 (Or.inr h)) (fun e' h => appX_mem.2 (Or.inr h)) ⟨x0, appX_mem.2 (Or.inl hx0), hfx0⟩).2 e' h2'
           obtain ⟨cs', hk, hcm', hd', hcov'⟩ := ih0 (appX c.b S) (appX c.a O) Q hcs' hcsd0.2 hQ hQd
             (fun c1 hc1 c2 hc2 => hcsQ c1 (by simp [hc1]) c2 hc2)
             (fun e he => (appX_mem.1 he).elim (fun h => by rw [← h1k]; exact up hb e h) (hS e))
             (fun e he => (appX_mem.1 he).elim (fun h => by rw [← hκe]; exact up ha e h) (hO e))
             (zc5 hndb hSnd (hdisjS_of_nohit (fun e h => List.mem_append_right _ h) hhb))
             (zc5 hnda hOnd (fun e h => hdisjO e (List.mem_append_left _ h)))
             (appX_mem.2 (Or.inr hfS))
             (fun h => by exfalso; have : x0 ∈ appX c.a O := appX_mem.2 (Or.inl hx0); rw [h] at this; simp at this)
             (fun _ => ⟨hO_ne, hS_ne⟩)
             (fun c' hc' e1 he1 => ⟨fun e2 he2 => (appX_mem.1 he2).elim
                 (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h))
                 ((hcsSO c' (by simp [hc']) e1 he1).1 e2),
               fun e2 he2 hne => (appX_mem.1 he2).elim
                 (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h))
                 (fun h => (hcsSO c' (by simp [hc']) e1 he1).2 e2 h hne)⟩)
             (fun c' hc' e1 he1 e2 he2 => by
               rw [List.mem_append] at he2
               rcases he2 with h | h <;> rcases appX_mem.1 h with h1' | h2'
               · rw [zax]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_right _ h1') e1 he1
               · exact hQSO c' hc' e1 he1 e2 (List.mem_append_left _ h2')
               · rw [zax]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_left _ h1') e1 he1
               · exact hQSO c' hc' e1 he1 e2 (List.mem_append_right _ h2'))
             (fun e he hex => by
               rcases hcov0 e he hex with h | h | ⟨c', hc', hce⟩ | ⟨c', hc', hce⟩
               · exact Or.inl (appX_mem.2 (Or.inr h))
               · exact Or.inr (Or.inl (appX_mem.2 (Or.inr h)))
               · rcases List.mem_cons.1 hc' with rfl | hc'
                 · rcases hce with h1' | h2'
                   · exact Or.inr (Or.inl (appX_mem.2 (Or.inl h1')))
                   · exact Or.inl (appX_mem.2 (Or.inl h2'))
                 · exact Or.inr (Or.inr (Or.inl ⟨c', hc', hce⟩))
               · exact Or.inr (Or.inr (Or.inr ⟨c', hc', hce⟩)))
           refine ⟨cs', fun k => ?_, hcm', hd', hcov'⟩
           change Bool.rec (motive := fun _ => Bool) _
             (Bool.rec (motive := fun _ => Bool) (zf7 k f cs0 (appX c.b S) (appX c.a O) Q) false (hits f c.b))
             (hits f c.a) = k cs'
           rw [hha, hhb]; exact hk k
         | false =>
           cases hhb : hits f c.b with
           | true =>
             have hκe := hB hhb
             have h1k : 1 - κ = 1 - col f.w.tt := by omega
             obtain ⟨x0, hx0, hfx0⟩ := hits_eq_true.1 hhb
             have hne : c.b ≠ [] := fun e' => by rw [e'] at hx0; simp at hx0
             have hO_ne : ∀ e ∈ appX c.a S, ∃ e' ∈ appX c.b O, hit e e' = true := by
               intro e he
               rcases appX_mem.1 he with h1' | h2'
               · obtain ⟨e', he', hh⟩ := (hcb1 hne).1 e h1'
                 exact ⟨e', appX_mem.2 (Or.inl he'), hh⟩
               · exact (hconn_old (S' := appX c.a S) (O' := appX c.b O) (fun e' h => appX_mem.2 (Or.inr h)) (fun e' h => appX_mem.2 (Or.inr h)) ⟨x0, appX_mem.2 (Or.inl hx0), hfx0⟩).1 e h2'
             have hS_ne : ∀ e' ∈ appX c.b O, ∃ e ∈ appX c.a S, hit e e' = true := by
               intro e' he'
               rcases appX_mem.1 he' with h1' | h2'
               · obtain ⟨e, he, hh⟩ := (hcb1 hne).2 e' h1'
                 exact ⟨e, appX_mem.2 (Or.inl he), hh⟩
               · exact (hconn_old (S' := appX c.a S) (O' := appX c.b O) (fun e' h => appX_mem.2 (Or.inr h)) (fun e' h => appX_mem.2 (Or.inr h)) ⟨x0, appX_mem.2 (Or.inl hx0), hfx0⟩).2 e' h2'
             obtain ⟨cs', hk, hcm', hd', hcov'⟩ := ih0 (appX c.a S) (appX c.b O) Q hcs' hcsd0.2 hQ hQd
               (fun c1 hc1 c2 hc2 => hcsQ c1 (by simp [hc1]) c2 hc2)
               (fun e he => (appX_mem.1 he).elim (fun h => by rw [← hκe]; exact up ha e h) (hS e))
               (fun e he => (appX_mem.1 he).elim (fun h => by rw [← h1k]; exact up hb e h) (hO e))
               (zc5 hnda hSnd (hdisjS_of_nohit (fun e h => List.mem_append_left _ h) hha))
               (zc5 hndb hOnd (fun e h => hdisjO e (List.mem_append_right _ h)))
               (appX_mem.2 (Or.inr hfS))
               (fun h => by exfalso; have : x0 ∈ appX c.b O := appX_mem.2 (Or.inl hx0); rw [h] at this; simp at this)
               (fun _ => ⟨hO_ne, hS_ne⟩)
               (fun c' hc' e1 he1 => ⟨fun e2 he2 => (appX_mem.1 he2).elim
                   (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h))
                   ((hcsSO c' (by simp [hc']) e1 he1).1 e2),
                 fun e2 he2 hne => (appX_mem.1 he2).elim
                   (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h))
                   (fun h => (hcsSO c' (by simp [hc']) e1 he1).2 e2 h hne)⟩)
               (fun c' hc' e1 he1 e2 he2 => by
                 rw [List.mem_append] at he2
                 rcases he2 with h | h <;> rcases appX_mem.1 h with h1' | h2'
                 · rw [zax]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_left _ h1') e1 he1
                 · exact hQSO c' hc' e1 he1 e2 (List.mem_append_left _ h2')
                 · rw [zax]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_right _ h1') e1 he1
                 · exact hQSO c' hc' e1 he1 e2 (List.mem_append_right _ h2'))
               (fun e he hex => by
                 rcases hcov0 e he hex with h | h | ⟨c', hc', hce⟩ | ⟨c', hc', hce⟩
                 · exact Or.inl (appX_mem.2 (Or.inr h))
                 · exact Or.inr (Or.inl (appX_mem.2 (Or.inr h)))
                 · rcases List.mem_cons.1 hc' with rfl | hc'
                   · rcases hce with h1' | h2'
                     · exact Or.inl (appX_mem.2 (Or.inl h1'))
                     · exact Or.inr (Or.inl (appX_mem.2 (Or.inl h2')))
                   · exact Or.inr (Or.inr (Or.inl ⟨c', hc', hce⟩))
                 · exact Or.inr (Or.inr (Or.inr ⟨c', hc', hce⟩)))
             refine ⟨cs', fun k => ?_, hcm', hd', hcov'⟩
             change Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool) _ (zf7 k f cs0 (appX c.a S) (appX c.b O) Q) (hits f c.b))
               _ (hits f c.a) = k cs'
             rw [hha, hhb]; exact hk k
           | false =>
             have hc_up : CmOk (f :: r) col c := ⟨⟨κ, hκ, up ha, up hb⟩, ⟨hcb0, hcb1⟩, hnda, hndb⟩
             have hQ' : ∀ c' ∈ c :: Q, CmOk (f :: r) col c' := fun c' hc' =>
               (List.mem_cons.1 hc').elim (fun e => e ▸ hc_up) (hQ c')
             have hQd' : zaw (c :: Q) := List.pairwise_cons.2 ⟨fun c2 hc2 => hcsQ c (by simp) c2 hc2, hQd⟩
             have hcsQ' : ∀ c1 ∈ cs0, ∀ c2 ∈ c :: Q, ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false := fun c1 hc1 c2 hc2 e1 he1 e2 he2 => by
               rcases List.mem_cons.1 hc2 with rfl | hc2
               · exact hcs_so c1 hc1 e1 he1 e2 he2
               · exact hcsQ c1 (by simp [hc1]) c2 hc2 e1 he1 e2 he2
             have hQSO' : ∀ c' ∈ c :: Q, ∀ e1 ∈ c'.a ++ c'.b, ∀ e2 ∈ S ++ O, hit e1 e2 = false := fun c' hc' e1 he1 e2 he2 => by
               rcases List.mem_cons.1 hc' with rfl | hc'
               · rw [List.mem_append] at he2
                 rcases he2 with hS' | hO'
                 · by_cases hef : e2 = f
                   · subst hef; rw [zax]
                     rw [List.mem_append] at he1
                     exact he1.elim (hnohit_mem hha e1) (hnohit_mem hhb e1)
                   · exact (hcsSO c' (by simp) e1 he1).2 e2 hS' hef
                 · exact (hcsSO c' (by simp) e1 he1).1 e2 hO'
               · exact hQSO c' hc' e1 he1 e2 he2
             obtain ⟨cs', hk, hcm', hd', hcov'⟩ := ih0 S O (c :: Q) hcs' hcsd0.2 hQ' hQd' hcsQ' hS hO hSnd hOnd hfS hO0 hO1
               (fun c' hc' => hcsSO c' (by simp [hc'])) hQSO'
               (fun e he hex => by
                 rcases hcov0 e he hex with h | h | ⟨c', hc', hce⟩ | ⟨c', hc', hce⟩
                 · exact Or.inl h
                 · exact Or.inr (Or.inl h)
                 · rcases List.mem_cons.1 hc' with rfl | hc'
                   · exact Or.inr (Or.inr (Or.inr ⟨c', by simp, hce⟩))
                   · exact Or.inr (Or.inr (Or.inl ⟨c', hc', hce⟩))
                 · exact Or.inr (Or.inr (Or.inr ⟨c', by simp [hc'], hce⟩)))
             refine ⟨cs', fun k => ?_, hcm', hd', hcov'⟩
             change Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool) (zf7 k f cs0 S O (c :: Q)) _ (hits f c.b))
               _ (hits f c.a) = k cs'
             rw [hha, hhb]; exact hk k
     obtain ⟨cs1, hk1, hcm1, hd1, hcov1⟩ := hstep cs [f] [] [] h2 h2d (by simp) (by simp [zaw]) (by simp)
       (fun e he => by simp at he; subst he; exact ⟨by simp, hfx, rfl⟩)
       (by simp) (by simp) (by simp) (by simp) (fun _ => rfl) (by simp)
       (fun c hc e1 he1 => ⟨by simp, fun e2 he2 hne => by simp at he2; exact absurd he2 hne⟩)
       (by simp)
       (fun e he hex => by
         rcases List.mem_cons.1 he with rfl | he
         · exact Or.inl (by simp)
         · exact Or.inr (Or.inr (Or.inl (hcov e he hex))))
     obtain ⟨cs2, hk2, hcm2, hd2, hcov2⟩ := ih (f :: r) cs1 (fun x hx => h1 x (by simp [hx])) hinj' hrefl' hcm1 hd1 hcov1
       (fun x hx w' hw' hxx hwx hh => by
         rcases List.mem_cons.1 hw' with rfl | hw'
         · exact h4.1 x hx hfx hxx hh
         · exact h3 x (by simp [hx]) w' hw' hxx hwx hh) h4.2
     refine ⟨cs2, fun k => ?_, fun c hc => liftCm (hcm2 c hc), hd2, fun e he hex => hcov2 e ((mv e).2 he) hex⟩
     change Bool.rec (motive := fun _ => Bool) (zf7 _ f cs [f] [] []) _ (Nat.beq f.x 0) = _
     rw [h0, hk1]; exact hk2 k
lemma insDeg_mem {p : ℕ × X} {l : List (ℕ × X)} {q : ℕ × X} : q ∈ zc7 p l ↔ q = p ∨ q ∈ l := by
 induction l with
 | nil => simp [zc7]
 | cons a t ih =>
   change q ∈ Bool.rec (motive := fun _ => List (ℕ × X)) (p :: a :: t) (a :: zc7 p t) (Nat.ble p.1 a.1) ↔ _
   cases Nat.ble p.1 a.1 <;> simp [ih]; tauto
lemma zeo {p : ℕ × X} {l : List (ℕ × X)} (hnd : (l.map Prod.snd).Nodup) (hp : p.2 ∉ l.map Prod.snd) :
   ((zc7 p l).map Prod.snd).Nodup := by
 induction l with
 | nil => simp [zc7]
 | cons a t ih =>
   rw [List.map_cons, List.nodup_cons] at hnd
   simp only [List.map_cons, List.mem_cons, not_or] at hp
   change ((Bool.rec (motive := fun _ => List (ℕ × X)) (p :: a :: t) (a :: zc7 p t) (Nat.ble p.1 a.1)).map Prod.snd).Nodup
   cases Nat.ble p.1 a.1 with
   | false =>
     rw [List.map_cons, List.nodup_cons]
     exact ⟨fun hm => by simp only [List.map_cons, List.mem_cons] at hm; exact hm.elim hp.1 hp.2,
            List.nodup_cons.2 ⟨hnd.1, hnd.2⟩⟩
   | true =>
     rw [List.map_cons, List.nodup_cons]
     refine ⟨fun hm => ?_, ih hnd.2 hp.2⟩
     obtain ⟨q, hq, hqa⟩ := List.mem_map.1 hm
     rcases insDeg_mem.1 hq with rfl | hqt
     · exact hp.1 hqa
     · exact hnd.1 (List.mem_map.2 ⟨q, hqt, hqa⟩)
lemma zcj (all : List X) :
   ∀ (xs : List X) (js : List (ℕ × X)) (fr : List X),
     xs.Nodup → (js.map Prod.snd).Nodup →
     (∀ e ∈ xs, e ∉ js.map Prod.snd) →
     let pr := zbq xs all js fr
     pr.1.Nodup ∧
     (∀ e ∈ pr.1, e ∈ xs ∨ e ∈ js.map Prod.snd) ∧
     (∀ e ∈ pr.2, e ∈ xs ∨ e ∈ fr) ∧
     (∀ e ∈ xs, e ∈ pr.1 ∨ e ∈ pr.2) ∧
     (∀ e ∈ js.map Prod.snd, e ∈ pr.1) ∧
     (∀ e ∈ fr, e ∈ pr.2) := by
 intro xs
 induction xs with
 | nil =>
   intro js fr _ hjs _
   exact ⟨hjs, fun _ h => Or.inr h, fun _ h => Or.inr h, by simp, fun _ h => h, fun _ h => h⟩
 | cons a rest ih =>
   intro js fr hnd hjs hdisj
   rw [List.nodup_cons] at hnd
   have hrest_disj : ∀ e ∈ rest, e ∉ js.map Prod.snd := fun e he => hdisj e (by simp [he])
   have go_fr : let pr := zbq rest all js (a :: fr)
       pr.1.Nodup ∧ (∀ e ∈ pr.1, e ∈ a :: rest ∨ e ∈ js.map Prod.snd) ∧
       (∀ e ∈ pr.2, e ∈ a :: rest ∨ e ∈ fr) ∧ (∀ e ∈ a :: rest, e ∈ pr.1 ∨ e ∈ pr.2) ∧
       (∀ e ∈ js.map Prod.snd, e ∈ pr.1) ∧ (∀ e ∈ fr, e ∈ pr.2) := by
     obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ih js (a :: fr) hnd.2 hjs hrest_disj
     refine ⟨q1, fun e he => (q2 e he).imp (fun h => by simp [h]) id, ?_, ?_, q5, fun e he => q6 e (by simp [he])⟩
     · intro e he; rcases q3 e he with h | h
       · exact Or.inl (by simp [h])
       · rcases List.mem_cons.1 h with rfl | h; exact Or.inl (by simp); exact Or.inr h
     · intro e he; rcases List.mem_cons.1 he with rfl | he
       · exact Or.inr (q6 e (by simp))
       · exact q4 e he
   dsimp only [zbq]
   cases Nat.beq a.x 0 with
   | true => exact go_fr
   | false =>
     cases Nat.beq (degOf a all) 0 with
     | true => exact go_fr
     | false =>
       have ha_not : a ∉ js.map Prod.snd := hdisj a (by simp)
       have hjs' : ((zc7 (degOf a all, a) js).map Prod.snd).Nodup := zeo hjs ha_not
       have hdisj' : ∀ e ∈ rest, e ∉ (zc7 (degOf a all, a) js).map Prod.snd := fun e he hm => by
         obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
         rcases insDeg_mem.1 hq with rfl | hqj
         · dsimp only at hqe; exact hnd.1 (hqe ▸ he)
         · exact hrest_disj e he (List.mem_map.2 ⟨q, hqj, hqe⟩)
       obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ih (zc7 (degOf a all, a) js) fr hnd.2 hjs' hdisj'
       refine ⟨q1, ?_, fun e he => (q3 e he).imp (fun h => by simp [h]) id, ?_, ?_, q6⟩
       · intro e he; rcases q2 e he with h | h
         · exact Or.inl (by simp [h])
         · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h
           rcases insDeg_mem.1 hq with rfl | hqj
           · exact Or.inl (by simp [← hqe])
           · exact Or.inr (List.mem_map.2 ⟨q, hqj, hqe⟩)
       · intro e he; rcases List.mem_cons.1 he with rfl | he
         · exact Or.inl (q5 e (List.mem_map.2 ⟨(degOf e all, e), insDeg_mem.2 (Or.inl rfl), rfl⟩))
         · exact q4 e he
       · intro e he
         obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
         exact q5 q.2 (List.mem_map.2 ⟨q, insDeg_mem.2 (Or.inr hq), rfl⟩)
lemma zer {tm fm : ℕ} {S : Finset ℕ}
   {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ} {Pi : ℕ → ℕ → ℕ → Prop}
   (hKS : KS tm fm S 2 f env c Pi) {mode : Bool}
   {v : List W} {xs free : List X} (hrep : Rep v S) (hmap : xs.map X.w = v)
   (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (haux : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt)
   (hfrsub : ∀ e ∈ free, e ∈ xs) :
   ∀ (jobs l0 l1 : List X) (x1 y1 : ℕ) (l2 : List X) (x2 y2 : ℕ),
     jobs.Nodup → (∀ e ∈ jobs, e ∈ xs) →
     (∀ e ∈ jobs, e ∉ l0 ∧ e ∉ l1 ∧ e ∉ l2) →
     (∀ e ∈ l0, e ∈ xs ∧ c e.w.tt = 0) →
     (∀ e ∈ l1, e ∈ xs ∧ c e.w.tt = 1) →
     (∀ e ∈ l2, e ∈ xs ∧ c e.w.tt = 2) →
     (∀ e ∈ xs, c e.w.tt = 1 → e ∈ l1 ∨ e ∈ jobs ∨ e ∈ free) →
     (∀ e ∈ xs, c e.w.tt = 2 → e ∈ l2 ∨ e ∈ jobs ∨ e ∈ free) →
     (∀ t, x1.testBit t = true → ∃ a ∈ S, c a = 1 ∧ ∃ i, TF tm fm t i ∧ Uq S a t i) →
     (∀ i, y1.testBit i = true → ∃ a ∈ S, c a = 1 ∧ ∃ t, TF tm fm t i ∧ Uq S a t i) →
     (∀ t, x2.testBit t = true → ∃ a ∈ S, c a = 2 ∧ ∃ i, TF tm fm t i ∧ Uq S a t i) →
     (∀ i, y2.testBit i = true → ∃ a ∈ S, c a = 2 ∧ ∃ t, TF tm fm t i ∧ Uq S a t i) →
     zcr mode (bif mode then za0 fm else za0 tm) free jobs l0 l1 x1 y1 l2 x2 y2 = true := by
 intro jobs
 have hauxX : ∀ e ∈ xs, e.w.aux = zai mode (bif mode then tm else fm) e.w.tt := fun e he =>
   haux e.w (hmap ▸ List.mem_map_of_mem he)
 have hmemS : ∀ e ∈ xs, e.w.tt ∈ S := fun e he => hrep.mem.2 ⟨e.w, hmap ▸ List.mem_map_of_mem he, rfl⟩
 have hndX : (xs.map (fun a => a.w.tt)).Nodup := by
   have : xs.map (fun a => a.w.tt) = v.map W.tt := by rw [← hmap, List.map_map]; rfl
   rw [this]; exact hrep.1
 have hinj : ∀ e1 ∈ xs, ∀ e2 ∈ xs, e1.w.tt = e2.w.tt → e1 = e2 := zb6 hndX
 have noHit : ∀ {a : X} {L : List X} {k : ℕ}, a ∈ xs → a ∉ L → c a.w.tt = k →
     (∀ e ∈ L, e ∈ xs ∧ c e.w.tt = k) → hits a L = false := by
   intro a L k haxs haL hca hL
   refine zc4 fun e he => ?_
   cases hh : hit a e with
   | false => rfl
   | true =>
     exfalso
     obtain ⟨hexs, hce⟩ := hL e he
     have hne : a.w.tt ≠ e.w.tt := fun eq => haL (hinj a haxs e hexs eq ▸ he)
     exact hKS.ht_ne (hmemS a haxs) (hmemS e hexs) hne (zbl (hxok a haxs) (hxok e hexs) hh) (hca.trans hce.symm)
 induction jobs with
 | nil => intros; rfl
 | cons a rest ih =>
   intro l0 l1 x1 y1 l2 x2 y2 hnd hsub hdisj hl0 hl1 hl2 hc1 hc2 hx1 hy1 hx2 hy2
   rw [List.nodup_cons] at hnd
   have haxs : a ∈ xs := hsub a (by simp)
   have hrest : ∀ e ∈ rest, e ∈ xs := fun e he => hsub e (by simp [he])
   have ha_c := hKS.lab a.w.tt (hmemS a haxs)
   have hbase : ∀ e ∈ appX rest free, e ∈ xs := fun e he => (appX_mem.1 he).elim (hrest e) (hfrsub e)
   have hcov1 : ∀ {L1 : List X}, (∀ e ∈ L1, e ∈ xs) → (∀ e ∈ xs, c e.w.tt = 1 → e ∈ L1 ∨ e ∈ rest ∨ e ∈ free) →
       ∀ y ∈ S, 1 ≤ c y → c y ≤ 1 → ∃ e ∈ appX L1 (appX rest free), e.w.tt = y := by
     intro L1 _ hL1 y hyS hc_lo hc_hi
     have hcy : c y = 1 := by omega
     obtain ⟨w, hwv, rfl⟩ := hrep.mem.1 hyS
     obtain ⟨e, hexs, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hwv)
     rcases hL1 e hexs hcy with h1 | h2 | h3
     · exact ⟨e, appX_mem.2 (Or.inl h1), rfl⟩
     · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h2))), rfl⟩
     · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr h3))), rfl⟩
   have hcov2 : ∀ {L1 L2 : List X}, (∀ e ∈ L1, e ∈ xs) → (∀ e ∈ L2, e ∈ xs) →
       (∀ e ∈ xs, c e.w.tt = 1 → e ∈ L1 ∨ e ∈ rest ∨ e ∈ free) →
       (∀ e ∈ xs, c e.w.tt = 2 → e ∈ L2 ∨ e ∈ rest ∨ e ∈ free) →
       ∀ y ∈ S, 1 ≤ c y → c y ≤ 2 → ∃ e ∈ appX L2 (appX L1 (appX rest free)), e.w.tt = y := by
     intro L1 L2 _ _ hL1 hL2 y hyS hc_lo hc_hi
     obtain ⟨w, hwv, rfl⟩ := hrep.mem.1 hyS
     obtain ⟨e, hexs, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hwv)
     have hcy : c e.w.tt = 1 ∨ c e.w.tt = 2 := by omega
     rcases hcy with hcy | hcy
     · rcases hL1 e hexs hcy with h1 | h2 | h3
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h1))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h2))))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr h3))))), rfl⟩
     · rcases hL2 e hexs hcy with h1 | h2 | h3
       · exact ⟨e, appX_mem.2 (Or.inl h1), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h2))))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr h3))))), rfl⟩
   have liftX : ∀ {xm : ℕ} {k : ℕ}, c a.w.tt = k →
       (∀ t, xm.testBit t = true → ∃ u ∈ S, c u = k ∧ ∃ i, TF tm fm t i ∧ Uq S u t i) →
       ∀ t, (Nat.lor xm a.x).testBit t = true → ∃ u ∈ S, c u = k ∧ ∃ i, TF tm fm t i ∧ Uq S u t i := by
     intro xm k hca' hxm t ht
     change (xm ||| a.x).testBit t = true at ht
     rw [Nat.testBit_or, Bool.or_eq_true] at ht
     rcases ht with ht | ht
     · exact hxm t ht
     · exact ⟨a.w.tt, hmemS a haxs, hca', ((hxok a haxs).1 t).1 ht⟩
   have liftY : ∀ {ym : ℕ} {k : ℕ}, c a.w.tt = k →
       (∀ i, ym.testBit i = true → ∃ u ∈ S, c u = k ∧ ∃ t, TF tm fm t i ∧ Uq S u t i) →
       ∀ i, (Nat.lor ym a.y).testBit i = true → ∃ u ∈ S, c u = k ∧ ∃ t, TF tm fm t i ∧ Uq S u t i := by
     intro ym k hca' hym i hi
     change (ym ||| a.y).testBit i = true at hi
     rw [Nat.testBit_or, Bool.or_eq_true] at hi
     rcases hi with hi | hi
     · exact hym i hi
     · exact ⟨a.w.tt, hmemS a haxs, hca', ((hxok a haxs).2 i).1 hi⟩
   have hdisj_rest : ∀ e ∈ rest, e ∉ l0 ∧ e ∉ l1 ∧ e ∉ l2 := fun e he => hdisj e (by simp [he])
   have hc1_not_a : c a.w.tt ≠ 1 → ∀ e ∈ xs, c e.w.tt = 1 → e ∈ l1 ∨ e ∈ rest ∨ e ∈ free := fun hne e he hce => by
     rcases hc1 e he hce with h1 | h2 | h3
     · exact Or.inl h1
     · rcases List.mem_cons.1 h2 with rfl | h2; exact absurd hce hne; exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
   have hc2_not_a : c a.w.tt ≠ 2 → ∀ e ∈ xs, c e.w.tt = 2 → e ∈ l2 ∨ e ∈ rest ∨ e ∈ free := fun hne e he hce => by
     rcases hc2 e he hce with h1 | h2 | h3
     · exact Or.inl h1
     · rcases List.mem_cons.1 h2 with rfl | h2; exact absurd hce hne; exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
   have hcases : c a.w.tt = 0 ∨ c a.w.tt = 1 ∨ c a.w.tt = 2 := by omega
   rcases hcases with hca0 | hca1 | hca2
   · have hh0 : hits a l0 = false := noHit haxs (hdisj a (by simp)).1 hca0 hl0
     have hc1' := hc1_not_a (by omega)
     have hc2' := hc2_not_a (by omega)
     have hr1 : za6 mode (bif mode then za0 fm else za0 tm) x1 y1 (appX l1 (appX rest free)) = true :=
       zad hKS (by omega) (fun e he => hauxX e ((appX_mem.1 he).elim (fun h => (hl1 e h).1) (hbase e)))
         hx1 hy1 (hcov1 (fun e h => (hl1 e h).1) hc1')
     have hr2 : za6 mode (bif mode then za0 fm else za0 tm) x2 y2 (appX l2 (appX l1 (appX rest free))) = true :=
       zad hKS (by omega) (fun e he => hauxX e ((appX_mem.1 he).elim (fun h => (hl2 e h).1)
           (fun h => (appX_mem.1 h).elim (fun h' => (hl1 e h').1) (hbase e))))
         hx2 hy2 (hcov2 (fun e h => (hl1 e h).1) (fun e h => (hl2 e h).1) hc1' hc2')
     have hrec := ih (a :: l0) l1 x1 y1 l2 x2 y2 hnd.2 hrest
       (fun e he => ⟨fun hm => (List.mem_cons.1 hm).elim (fun eq => hnd.1 (eq ▸ he)) (hdisj_rest e he).1,
         (hdisj_rest e he).2.1, (hdisj_rest e he).2.2⟩)
       (fun e he => (List.mem_cons.1 he).elim (fun eq => eq ▸ ⟨haxs, hca0⟩) (hl0 e)) hl1 hl2
       hc1' hc2' hx1 hy1 hx2 hy2
     change Bool.rec (motive := fun _ => Bool) _ true
       (Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (zcr mode (bif mode then za0 fm else za0 tm) free rest (a :: l0) l1 x1 y1 l2 x2 y2)
             (za6 mode _ x2 y2 _))
           (za6 mode _ x1 y1 _))
         false (hits a l0)) = true
     rw [hh0, hr1, hr2, hrec]
   · have hh1 : hits a l1 = false := noHit haxs (hdisj a (by simp)).2.1 hca1 hl1
     have hc1' : ∀ e ∈ xs, c e.w.tt = 1 → e ∈ a :: l1 ∨ e ∈ rest ∨ e ∈ free := fun e he hce => by
       rcases hc1 e he hce with h1 | h2 | h3
       · exact Or.inl (by simp [h1])
       · rcases List.mem_cons.1 h2 with rfl | h2; exact Or.inl (by simp); exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr h3)
     have hc2' := hc2_not_a (by omega)
     have hl1' : ∀ e ∈ a :: l1, e ∈ xs ∧ c e.w.tt = 1 := fun e he => (List.mem_cons.1 he).elim (fun eq => eq ▸ ⟨haxs, hca1⟩) (hl1 e)
     have hx1' := liftX hca1 hx1
     have hy1' := liftY hca1 hy1
     have hr1 : za6 mode (bif mode then za0 fm else za0 tm) (Nat.lor x1 a.x) (Nat.lor y1 a.y)
         (appX (a :: l1) (appX rest free)) = true :=
       zad hKS (by omega) (fun e he => hauxX e ((appX_mem.1 he).elim (fun h => (hl1' e h).1) (hbase e)))
         hx1' hy1' (hcov1 (fun e h => (hl1' e h).1) hc1')
     have hrec := ih l0 (a :: l1) (Nat.lor x1 a.x) (Nat.lor y1 a.y) l2 x2 y2 hnd.2 hrest
       (fun e he => ⟨(hdisj_rest e he).1,
         fun hm => (List.mem_cons.1 hm).elim (fun eq => hnd.1 (eq ▸ he)) (hdisj_rest e he).2.1,
         (hdisj_rest e he).2.2⟩)
       hl0 hl1' hl2 hc1' hc2' hx1' hy1' hx2 hy2
     change Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool) _ true
         (Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false
             (zcr mode (bif mode then za0 fm else za0 tm) free rest l0 (a :: l1) (Nat.lor x1 a.x) (Nat.lor y1 a.y) l2 x2 y2)
             (za6 mode _ (Nat.lor x1 a.x) (Nat.lor y1 a.y) _))
           false (hits a l1)))
       true _ = true
     rw [hh1, hr1, hrec]
     cases Bool.rec (motive := fun _ => Bool) _ false (hits a l0) <;> rfl
   · have hh2 : hits a l2 = false := noHit haxs (hdisj a (by simp)).2.2 hca2 hl2
     have hc1' := hc1_not_a (by omega)
     have hc2' : ∀ e ∈ xs, c e.w.tt = 2 → e ∈ a :: l2 ∨ e ∈ rest ∨ e ∈ free := fun e he hce => by
       rcases hc2 e he hce with h1 | h2 | h3
       · exact Or.inl (by simp [h1])
       · rcases List.mem_cons.1 h2 with rfl | h2; exact Or.inl (by simp); exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr h3)
     have hl2' : ∀ e ∈ a :: l2, e ∈ xs ∧ c e.w.tt = 2 := fun e he => (List.mem_cons.1 he).elim (fun eq => eq ▸ ⟨haxs, hca2⟩) (hl2 e)
     have hx2' := liftX hca2 hx2
     have hy2' := liftY hca2 hy2
     have hr1 : za6 mode (bif mode then za0 fm else za0 tm) x1 y1 (appX l1 (appX rest free)) = true :=
       zad hKS (by omega) (fun e he => hauxX e ((appX_mem.1 he).elim (fun h => (hl1 e h).1) (hbase e)))
         hx1 hy1 (hcov1 (fun e h => (hl1 e h).1) hc1')
     have hr2 : za6 mode (bif mode then za0 fm else za0 tm) (Nat.lor x2 a.x) (Nat.lor y2 a.y)
         (appX (a :: l2) (appX l1 (appX rest free))) = true :=
       zad hKS (by omega) (fun e he => hauxX e ((appX_mem.1 he).elim (fun h => (hl2' e h).1)
           (fun h => (appX_mem.1 h).elim (fun h' => (hl1 e h').1) (hbase e))))
         hx2' hy2' (hcov2 (fun e h => (hl1 e h).1) (fun e h => (hl2' e h).1) hc1' hc2')
     have hrec := ih l0 l1 x1 y1 (a :: l2) (Nat.lor x2 a.x) (Nat.lor y2 a.y) hnd.2 hrest
       (fun e he => ⟨(hdisj_rest e he).1, (hdisj_rest e he).2.1,
         fun hm => (List.mem_cons.1 hm).elim (fun eq => hnd.1 (eq ▸ he)) (hdisj_rest e he).2.2⟩)
       hl0 hl1 hl2' hc1' hc2' hx1 hy1 hx2' hy2'
     change Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false
             (Bool.rec (motive := fun _ => Bool) false
               (zcr mode (bif mode then za0 fm else za0 tm) free rest l0 l1 x1 y1 (a :: l2) (Nat.lor x2 a.x) (Nat.lor y2 a.y))
               (za6 mode _ x1 y1 _))
             (za6 mode _ (Nat.lor x2 a.x) (Nat.lor y2 a.y) _))
           false (hits a l2))
         true _)
       true _ = true
     rw [hh2, hr2, hr1, hrec]
     cases Bool.rec (motive := fun _ => Bool) _ false (hits a l0) <;>
       cases Bool.rec (motive := fun _ => Bool) _ false (hits a l1) <;> rfl
lemma zeq {tm fm : ℕ} {S : Finset ℕ}
   {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ} {Pi : ℕ → ℕ → ℕ → Prop}
   (hKS : KS tm fm S 3 f env c Pi) {mode : Bool}
   {v : List W} {xs free : List X} (hrep : Rep v S) (hmap : xs.map X.w = v)
   (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (haux : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt)
   (hfrsub : ∀ e ∈ free, e ∈ xs) :
   ∀ (jobs l0 l1 : List X) (x1 y1 : ℕ) (l2 : List X) (x2 y2 : ℕ) (l3 : List X) (x3 y3 : ℕ),
     jobs.Nodup → (∀ e ∈ jobs, e ∈ xs) →
     (∀ e ∈ jobs, e ∉ l0 ∧ e ∉ l1 ∧ e ∉ l2 ∧ e ∉ l3) →
     (∀ e ∈ l0, e ∈ xs ∧ c e.w.tt = 0) →
     (∀ e ∈ l1, e ∈ xs ∧ c e.w.tt = 1) →
     (∀ e ∈ l2, e ∈ xs ∧ c e.w.tt = 2) →
     (∀ e ∈ l3, e ∈ xs ∧ c e.w.tt = 3) →
     (∀ e ∈ xs, c e.w.tt = 1 → e ∈ l1 ∨ e ∈ jobs ∨ e ∈ free) →
     (∀ e ∈ xs, c e.w.tt = 2 → e ∈ l2 ∨ e ∈ jobs ∨ e ∈ free) →
     (∀ e ∈ xs, c e.w.tt = 3 → e ∈ l3 ∨ e ∈ jobs ∨ e ∈ free) →
     (∀ t, x1.testBit t = true → ∃ a ∈ S, c a = 1 ∧ ∃ i, TF tm fm t i ∧ Uq S a t i) →
     (∀ i, y1.testBit i = true → ∃ a ∈ S, c a = 1 ∧ ∃ t, TF tm fm t i ∧ Uq S a t i) →
     (∀ t, x2.testBit t = true → ∃ a ∈ S, c a = 2 ∧ ∃ i, TF tm fm t i ∧ Uq S a t i) →
     (∀ i, y2.testBit i = true → ∃ a ∈ S, c a = 2 ∧ ∃ t, TF tm fm t i ∧ Uq S a t i) →
     (∀ t, x3.testBit t = true → ∃ a ∈ S, c a = 3 ∧ ∃ i, TF tm fm t i ∧ Uq S a t i) →
     (∀ i, y3.testBit i = true → ∃ a ∈ S, c a = 3 ∧ ∃ t, TF tm fm t i ∧ Uq S a t i) →
     zcg mode (bif mode then za0 fm else za0 tm) free jobs l0 l1 x1 y1 l2 x2 y2 l3 x3 y3 = true := by
 intro jobs
 have hauxX : ∀ e ∈ xs, e.w.aux = zai mode (bif mode then tm else fm) e.w.tt := fun e he =>
   haux e.w (hmap ▸ List.mem_map_of_mem he)
 have hmemS : ∀ e ∈ xs, e.w.tt ∈ S := fun e he => hrep.mem.2 ⟨e.w, hmap ▸ List.mem_map_of_mem he, rfl⟩
 have hndX : (xs.map (fun a => a.w.tt)).Nodup := by
   have : xs.map (fun a => a.w.tt) = v.map W.tt := by rw [← hmap, List.map_map]; rfl
   rw [this]; exact hrep.1
 have hinj : ∀ e1 ∈ xs, ∀ e2 ∈ xs, e1.w.tt = e2.w.tt → e1 = e2 := zb6 hndX
 have noHit : ∀ {a : X} {L : List X} {k : ℕ}, a ∈ xs → a ∉ L → c a.w.tt = k →
     (∀ e ∈ L, e ∈ xs ∧ c e.w.tt = k) → hits a L = false := by
   intro a L k haxs haL hca hL
   refine zc4 fun e he => ?_
   cases hh : hit a e with
   | false => rfl
   | true =>
     exfalso
     obtain ⟨hexs, hce⟩ := hL e he
     have hne : a.w.tt ≠ e.w.tt := fun eq => haL (hinj a haxs e hexs eq ▸ he)
     exact hKS.ht_ne (hmemS a haxs) (hmemS e hexs) hne (zbl (hxok a haxs) (hxok e hexs) hh) (hca.trans hce.symm)
 induction jobs with
 | nil => intros; rfl
 | cons a rest ih =>
   intro l0 l1 x1 y1 l2 x2 y2 l3 x3 y3 hnd hsub hdisj hl0 hl1 hl2 hl3 hc1 hc2 hc3 hx1 hy1 hx2 hy2 hx3 hy3
   rw [List.nodup_cons] at hnd
   have haxs : a ∈ xs := hsub a (by simp)
   have hrest : ∀ e ∈ rest, e ∈ xs := fun e he => hsub e (by simp [he])
   have ha_c := hKS.lab a.w.tt (hmemS a haxs)
   have hbase : ∀ e ∈ appX rest free, e ∈ xs := fun e he => (appX_mem.1 he).elim (hrest e) (hfrsub e)
   have hrc1 : ∀ {L1 : List X} {X1 Y1 : ℕ}, (∀ e ∈ L1, e ∈ xs) →
       (∀ e ∈ xs, c e.w.tt = 1 → e ∈ L1 ∨ e ∈ rest ∨ e ∈ free) →
       (∀ t, X1.testBit t = true → ∃ u ∈ S, c u = 1 ∧ ∃ i, TF tm fm t i ∧ Uq S u t i) →
       (∀ i, Y1.testBit i = true → ∃ u ∈ S, c u = 1 ∧ ∃ t, TF tm fm t i ∧ Uq S u t i) →
       za6 mode (bif mode then za0 fm else za0 tm) X1 Y1 (appX L1 (appX rest free)) = true := by
     intro L1 X1 Y1 h1s h1c hX1 hY1
     have c1sub : ∀ e ∈ appX L1 (appX rest free), e ∈ xs := fun e he => (appX_mem.1 he).elim (h1s e) (hbase e)
     refine zad hKS (by omega) (fun e he => hauxX e (c1sub e he)) hX1 hY1 fun y hyS lo hi => ?_
     obtain ⟨w, hwv, rfl⟩ := hrep.mem.1 hyS
     obtain ⟨e, hexs, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hwv)
     rcases h1c e hexs (by omega) with h | h | h
     · exact ⟨e, appX_mem.2 (Or.inl h), rfl⟩
     · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h))), rfl⟩
     · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr h))), rfl⟩
   have hrc2 : ∀ {L1 L2 : List X} {X2 Y2 : ℕ}, (∀ e ∈ L1, e ∈ xs) → (∀ e ∈ L2, e ∈ xs) →
       (∀ e ∈ xs, c e.w.tt = 1 → e ∈ L1 ∨ e ∈ rest ∨ e ∈ free) →
       (∀ e ∈ xs, c e.w.tt = 2 → e ∈ L2 ∨ e ∈ rest ∨ e ∈ free) →
       (∀ t, X2.testBit t = true → ∃ u ∈ S, c u = 2 ∧ ∃ i, TF tm fm t i ∧ Uq S u t i) →
       (∀ i, Y2.testBit i = true → ∃ u ∈ S, c u = 2 ∧ ∃ t, TF tm fm t i ∧ Uq S u t i) →
       za6 mode (bif mode then za0 fm else za0 tm) X2 Y2 (appX L2 (appX L1 (appX rest free))) = true := by
     intro L1 L2 X2 Y2 h1s h2s h1c h2c hX2 hY2
     have c1sub : ∀ e ∈ appX L1 (appX rest free), e ∈ xs := fun e he => (appX_mem.1 he).elim (h1s e) (hbase e)
     have c2sub : ∀ e ∈ appX L2 (appX L1 (appX rest free)), e ∈ xs := fun e he => (appX_mem.1 he).elim (h2s e) (c1sub e)
     refine zad hKS (by omega) (fun e he => hauxX e (c2sub e he)) hX2 hY2 fun y hyS lo hi => ?_
     obtain ⟨w, hwv, rfl⟩ := hrep.mem.1 hyS
     obtain ⟨e, hexs, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hwv)
     have : c e.w.tt = 1 ∨ c e.w.tt = 2 := by omega
     rcases this with hcy | hcy
     · rcases h1c e hexs hcy with h | h | h
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h))))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr h))))), rfl⟩
     · rcases h2c e hexs hcy with h | h | h
       · exact ⟨e, appX_mem.2 (Or.inl h), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h))))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr h))))), rfl⟩
   have hrc3 : ∀ {L1 L2 L3 : List X} {X3 Y3 : ℕ}, (∀ e ∈ L1, e ∈ xs) → (∀ e ∈ L2, e ∈ xs) → (∀ e ∈ L3, e ∈ xs) →
       (∀ e ∈ xs, c e.w.tt = 1 → e ∈ L1 ∨ e ∈ rest ∨ e ∈ free) →
       (∀ e ∈ xs, c e.w.tt = 2 → e ∈ L2 ∨ e ∈ rest ∨ e ∈ free) →
       (∀ e ∈ xs, c e.w.tt = 3 → e ∈ L3 ∨ e ∈ rest ∨ e ∈ free) →
       (∀ t, X3.testBit t = true → ∃ u ∈ S, c u = 3 ∧ ∃ i, TF tm fm t i ∧ Uq S u t i) →
       (∀ i, Y3.testBit i = true → ∃ u ∈ S, c u = 3 ∧ ∃ t, TF tm fm t i ∧ Uq S u t i) →
       za6 mode (bif mode then za0 fm else za0 tm) X3 Y3 (appX L3 (appX L2 (appX L1 (appX rest free)))) = true := by
     intro L1 L2 L3 X3 Y3 h1s h2s h3s h1c h2c h3c hX3 hY3
     have c1sub : ∀ e ∈ appX L1 (appX rest free), e ∈ xs := fun e he => (appX_mem.1 he).elim (h1s e) (hbase e)
     have c2sub : ∀ e ∈ appX L2 (appX L1 (appX rest free)), e ∈ xs := fun e he => (appX_mem.1 he).elim (h2s e) (c1sub e)
     have c3sub : ∀ e ∈ appX L3 (appX L2 (appX L1 (appX rest free))), e ∈ xs := fun e he => (appX_mem.1 he).elim (h3s e) (c2sub e)
     refine zad hKS (by omega) (fun e he => hauxX e (c3sub e he)) hX3 hY3 fun y hyS lo hi => ?_
     obtain ⟨w, hwv, rfl⟩ := hrep.mem.1 hyS
     obtain ⟨e, hexs, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hwv)
     have : c e.w.tt = 1 ∨ c e.w.tt = 2 ∨ c e.w.tt = 3 := by omega
     rcases this with hcy | hcy | hcy
     · rcases h1c e hexs hcy with h | h | h
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h))))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h))))))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr h))))))), rfl⟩
     · rcases h2c e hexs hcy with h | h | h
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h))))))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr h))))))), rfl⟩
     · rcases h3c e hexs hcy with h | h | h
       · exact ⟨e, appX_mem.2 (Or.inl h), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inl h))))))), rfl⟩
       · exact ⟨e, appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr (appX_mem.2 (Or.inr h))))))), rfl⟩
   have liftX : ∀ {xm : ℕ} {k : ℕ}, c a.w.tt = k →
       (∀ t, xm.testBit t = true → ∃ u ∈ S, c u = k ∧ ∃ i, TF tm fm t i ∧ Uq S u t i) →
       ∀ t, (Nat.lor xm a.x).testBit t = true → ∃ u ∈ S, c u = k ∧ ∃ i, TF tm fm t i ∧ Uq S u t i := by
     intro xm k hca' hxm t ht
     change (xm ||| a.x).testBit t = true at ht
     rw [Nat.testBit_or, Bool.or_eq_true] at ht
     rcases ht with ht | ht; exact hxm t ht; exact ⟨a.w.tt, hmemS a haxs, hca', ((hxok a haxs).1 t).1 ht⟩
   have liftY : ∀ {ym : ℕ} {k : ℕ}, c a.w.tt = k →
       (∀ i, ym.testBit i = true → ∃ u ∈ S, c u = k ∧ ∃ t, TF tm fm t i ∧ Uq S u t i) →
       ∀ i, (Nat.lor ym a.y).testBit i = true → ∃ u ∈ S, c u = k ∧ ∃ t, TF tm fm t i ∧ Uq S u t i := by
     intro ym k hca' hym i hi
     change (ym ||| a.y).testBit i = true at hi
     rw [Nat.testBit_or, Bool.or_eq_true] at hi
     rcases hi with hi | hi; exact hym i hi; exact ⟨a.w.tt, hmemS a haxs, hca', ((hxok a haxs).2 i).1 hi⟩
   have hdisj_rest : ∀ e ∈ rest, e ∉ l0 ∧ e ∉ l1 ∧ e ∉ l2 ∧ e ∉ l3 := fun e he => hdisj e (by simp [he])
   have hc1_na : c a.w.tt ≠ 1 → ∀ e ∈ xs, c e.w.tt = 1 → e ∈ l1 ∨ e ∈ rest ∨ e ∈ free := fun hne e he hce => by
     rcases hc1 e he hce with h1 | h2 | h3; exact Or.inl h1
     · rcases List.mem_cons.1 h2 with rfl | h2; exact absurd hce hne; exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
   have hc2_na : c a.w.tt ≠ 2 → ∀ e ∈ xs, c e.w.tt = 2 → e ∈ l2 ∨ e ∈ rest ∨ e ∈ free := fun hne e he hce => by
     rcases hc2 e he hce with h1 | h2 | h3; exact Or.inl h1
     · rcases List.mem_cons.1 h2 with rfl | h2; exact absurd hce hne; exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
   have hc3_na : c a.w.tt ≠ 3 → ∀ e ∈ xs, c e.w.tt = 3 → e ∈ l3 ∨ e ∈ rest ∨ e ∈ free := fun hne e he hce => by
     rcases hc3 e he hce with h1 | h2 | h3; exact Or.inl h1
     · rcases List.mem_cons.1 h2 with rfl | h2; exact absurd hce hne; exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
   have hcases : c a.w.tt = 0 ∨ c a.w.tt = 1 ∨ c a.w.tt = 2 ∨ c a.w.tt = 3 := by omega
   rcases hcases with hca0 | hca1 | hca2 | hca3
   · have hh0 := noHit haxs (hdisj a (by simp)).1 hca0 hl0
     have hc1' := hc1_na (by omega); have hc2' := hc2_na (by omega); have hc3' := hc3_na (by omega)
     have r1 := hrc1 (fun e h => (hl1 e h).1) hc1' hx1 hy1
     have r2 := hrc2 (fun e h => (hl1 e h).1) (fun e h => (hl2 e h).1) hc1' hc2' hx2 hy2
     have r3 := hrc3 (fun e h => (hl1 e h).1) (fun e h => (hl2 e h).1) (fun e h => (hl3 e h).1) hc1' hc2' hc3' hx3 hy3
     have hrec := ih (a :: l0) l1 x1 y1 l2 x2 y2 l3 x3 y3 hnd.2 hrest
       (fun e he => ⟨fun hm => (List.mem_cons.1 hm).elim (fun eq => hnd.1 (eq ▸ he)) (hdisj_rest e he).1,
         (hdisj_rest e he).2.1, (hdisj_rest e he).2.2.1, (hdisj_rest e he).2.2.2⟩)
       (fun e he => (List.mem_cons.1 he).elim (fun eq => eq ▸ ⟨haxs, hca0⟩) (hl0 e)) hl1 hl2 hl3
       hc1' hc2' hc3' hx1 hy1 hx2 hy2 hx3 hy3
     change Bool.rec (motive := fun _ => Bool) _ true
       (Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (Bool.rec (motive := fun _ => Bool) false
               (zcg mode (bif mode then za0 fm else za0 tm) free rest (a :: l0) l1 x1 y1 l2 x2 y2 l3 x3 y3)
               (za6 mode _ x3 y3 _))
             (za6 mode _ x2 y2 _))
           (za6 mode _ x1 y1 _))
         false (hits a l0)) = true
     rw [hh0, r1, r2, r3, hrec]
   · have hh1 := noHit haxs (hdisj a (by simp)).2.1 hca1 hl1
     have hc1' : ∀ e ∈ xs, c e.w.tt = 1 → e ∈ a :: l1 ∨ e ∈ rest ∨ e ∈ free := fun e he hce => by
       rcases hc1 e he hce with h1 | h2 | h3; exact Or.inl (by simp [h1])
       · rcases List.mem_cons.1 h2 with rfl | h2; exact Or.inl (by simp); exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr h3)
     have hc2' := hc2_na (by omega); have hc3' := hc3_na (by omega)
     have hl1' : ∀ e ∈ a :: l1, e ∈ xs ∧ c e.w.tt = 1 := fun e he => (List.mem_cons.1 he).elim (fun eq => eq ▸ ⟨haxs, hca1⟩) (hl1 e)
     have hx1' := liftX hca1 hx1; have hy1' := liftY hca1 hy1
     have r1 := hrc1 (fun e h => (hl1' e h).1) hc1' hx1' hy1'
     have hrec := ih l0 (a :: l1) (Nat.lor x1 a.x) (Nat.lor y1 a.y) l2 x2 y2 l3 x3 y3 hnd.2 hrest
       (fun e he => ⟨(hdisj_rest e he).1,
         fun hm => (List.mem_cons.1 hm).elim (fun eq => hnd.1 (eq ▸ he)) (hdisj_rest e he).2.1,
         (hdisj_rest e he).2.2.1, (hdisj_rest e he).2.2.2⟩)
       hl0 hl1' hl2 hl3 hc1' hc2' hc3' hx1' hy1' hx2 hy2 hx3 hy3
     change Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool) _ true
         (Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false
             (zcg mode (bif mode then za0 fm else za0 tm) free rest l0 (a :: l1) (Nat.lor x1 a.x) (Nat.lor y1 a.y) l2 x2 y2 l3 x3 y3)
             (za6 mode _ (Nat.lor x1 a.x) (Nat.lor y1 a.y) _))
           false (hits a l1))) true _ = true
     rw [hh1, r1, hrec]
     cases Bool.rec (motive := fun _ => Bool) _ false (hits a l0) <;> rfl
   · have hh2 := noHit haxs (hdisj a (by simp)).2.2.1 hca2 hl2
     have hc1' := hc1_na (by omega); have hc3' := hc3_na (by omega)
     have hc2' : ∀ e ∈ xs, c e.w.tt = 2 → e ∈ a :: l2 ∨ e ∈ rest ∨ e ∈ free := fun e he hce => by
       rcases hc2 e he hce with h1 | h2 | h3; exact Or.inl (by simp [h1])
       · rcases List.mem_cons.1 h2 with rfl | h2; exact Or.inl (by simp); exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr h3)
     have hl2' : ∀ e ∈ a :: l2, e ∈ xs ∧ c e.w.tt = 2 := fun e he => (List.mem_cons.1 he).elim (fun eq => eq ▸ ⟨haxs, hca2⟩) (hl2 e)
     have hx2' := liftX hca2 hx2; have hy2' := liftY hca2 hy2
     have r1 := hrc1 (fun e h => (hl1 e h).1) hc1' hx1 hy1
     have r2 := hrc2 (fun e h => (hl1 e h).1) (fun e h => (hl2' e h).1) hc1' hc2' hx2' hy2'
     have hrec := ih l0 l1 x1 y1 (a :: l2) (Nat.lor x2 a.x) (Nat.lor y2 a.y) l3 x3 y3 hnd.2 hrest
       (fun e he => ⟨(hdisj_rest e he).1, (hdisj_rest e he).2.1,
         fun hm => (List.mem_cons.1 hm).elim (fun eq => hnd.1 (eq ▸ he)) (hdisj_rest e he).2.2.1,
         (hdisj_rest e he).2.2.2⟩)
       hl0 hl1 hl2' hl3 hc1' hc2' hc3' hx1 hy1 hx2' hy2' hx3 hy3
     change Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) _ true
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false
               (Bool.rec (motive := fun _ => Bool) false
                 (zcg mode (bif mode then za0 fm else za0 tm) free rest l0 l1 x1 y1 (a :: l2) (Nat.lor x2 a.x) (Nat.lor y2 a.y) l3 x3 y3)
                 (za6 mode _ x1 y1 _))
               (za6 mode _ (Nat.lor x2 a.x) (Nat.lor y2 a.y) _))
             false (hits a l2))) true _) true _ = true
     rw [hh2, r2, r1, hrec]
     cases Bool.rec (motive := fun _ => Bool) _ false (hits a l0) <;>
       cases Bool.rec (motive := fun _ => Bool) _ false (hits a l1) <;> rfl
   · have hh3 := noHit haxs (hdisj a (by simp)).2.2.2 hca3 hl3
     have hc1' := hc1_na (by omega); have hc2' := hc2_na (by omega)
     have hc3' : ∀ e ∈ xs, c e.w.tt = 3 → e ∈ a :: l3 ∨ e ∈ rest ∨ e ∈ free := fun e he hce => by
       rcases hc3 e he hce with h1 | h2 | h3; exact Or.inl (by simp [h1])
       · rcases List.mem_cons.1 h2 with rfl | h2; exact Or.inl (by simp); exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr h3)
     have hl3' : ∀ e ∈ a :: l3, e ∈ xs ∧ c e.w.tt = 3 := fun e he => (List.mem_cons.1 he).elim (fun eq => eq ▸ ⟨haxs, hca3⟩) (hl3 e)
     have hx3' := liftX hca3 hx3; have hy3' := liftY hca3 hy3
     have r1 := hrc1 (fun e h => (hl1 e h).1) hc1' hx1 hy1
     have r2 := hrc2 (fun e h => (hl1 e h).1) (fun e h => (hl2 e h).1) hc1' hc2' hx2 hy2
     have r3 := hrc3 (fun e h => (hl1 e h).1) (fun e h => (hl2 e h).1) (fun e h => (hl3' e h).1) hc1' hc2' hc3' hx3' hy3'
     have hrec := ih l0 l1 x1 y1 l2 x2 y2 (a :: l3) (Nat.lor x3 a.x) (Nat.lor y3 a.y) hnd.2 hrest
       (fun e he => ⟨(hdisj_rest e he).1, (hdisj_rest e he).2.1, (hdisj_rest e he).2.2.1,
         fun hm => (List.mem_cons.1 hm).elim (fun eq => hnd.1 (eq ▸ he)) (hdisj_rest e he).2.2.2⟩)
       hl0 hl1 hl2 hl3' hc1' hc2' hc3' hx1 hy1 hx2 hy2 hx3' hy3'
     change Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) false
               (Bool.rec (motive := fun _ => Bool) false
                 (Bool.rec (motive := fun _ => Bool) false
                   (zcg mode (bif mode then za0 fm else za0 tm) free rest l0 l1 x1 y1 l2 x2 y2 (a :: l3) (Nat.lor x3 a.x) (Nat.lor y3 a.y))
                   (za6 mode _ x1 y1 _))
                 (za6 mode _ x2 y2 _))
               (za6 mode _ (Nat.lor x3 a.x) (Nat.lor y3 a.y) _))
             false (hits a l3)) true _) true _) true _ = true
     rw [hh3, r3, r2, r1, hrec]
     cases Bool.rec (motive := fun _ => Bool) _ false (hits a l0) <;>
       cases Bool.rec (motive := fun _ => Bool) _ false (hits a l1) <;>
       cases Bool.rec (motive := fun _ => Bool) _ false (hits a l2) <;> rfl
lemma zcq {tm fm a c : ℕ} {S : Finset ℕ} :
   ∀ (xs m : List X),
     (xs.map (fun e => e.w.tt)).Nodup →
     (∀ e ∈ xs, ∀ u ∈ m, e.w.tt ≠ u.w.tt) →
     (∀ e ∈ xs, e.w.tt ∈ S ∧ XOk tm fm S e) →
     (∀ e ∈ m, e.w.tt ∈ S ∧ XOk tm fm S e ∧ e.w.tt ≠ a ∧ e.w.tt ≠ c) →
     zab a c xs m = false → zco tm fm S a c := by
 intro xs
 induction xs with
 | nil => intro m _ _ _ _ h; simp [zab] at h
 | cons f rest ih =>
   intro m hnd hdisj hxs hm h
   rw [List.map_cons, List.nodup_cons] at hnd
   have hrest_xs : ∀ e ∈ rest, e.w.tt ∈ S ∧ XOk tm fm S e := fun e he => hxs e (by simp [he])
   have hrest_disj : ∀ e ∈ rest, ∀ u ∈ m, e.w.tt ≠ u.w.tt := fun e he => hdisj e (by simp [he])
   change Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) (zab a c rest (f :: m)) false (hits f m))
         (zab a c rest m) (Nat.beq f.x 0))
       (zab a c rest m) (Nat.beq f.w.tt c))
     (zab a c rest m) (Nat.beq f.w.tt a) = false at h
   cases ha : Nat.beq f.w.tt a with
   | true => rw [ha] at h; exact ih m hnd.2 hrest_disj hrest_xs hm h
   | false =>
     have hfa : f.w.tt ≠ a := fun eq => by rw [eq, Nat.beq_refl] at ha; simp at ha
     rw [ha] at h
     cases hc : Nat.beq f.w.tt c with
     | true => rw [hc] at h; exact ih m hnd.2 hrest_disj hrest_xs hm h
     | false =>
       have hfc : f.w.tt ≠ c := fun eq => by rw [eq, Nat.beq_refl] at hc; simp at hc
       rw [hc] at h
       cases hx0 : Nat.beq f.x 0 with
       | true => rw [hx0] at h; exact ih m hnd.2 hrest_disj hrest_xs hm h
       | false =>
         rw [hx0] at h
         cases hh : hits f m with
         | true =>
           obtain ⟨e, hem, hfe⟩ := hits_eq_true.1 hh
           obtain ⟨hfS, hfok⟩ := hxs f (by simp)
           obtain ⟨heS, heok, hea, hec⟩ := hm e hem
           exact ⟨f.w.tt, e.w.tt, hfS, heS, hdisj f (by simp) e hem, hfa, hea, hfc, hec, zbl hfok heok hfe⟩
         | false =>
           rw [hh] at h
           refine ih (f :: m) hnd.2 ?_ hrest_xs ?_ h
           · intro e he u hu
             rcases List.mem_cons.1 hu with rfl | hu
             · intro eq; exact hnd.1 (List.mem_map.2 ⟨e, he, eq⟩)
             · exact hrest_disj e he u hu
           · intro e he
             rcases List.mem_cons.1 he with rfl | he
             · obtain ⟨hfS, hfok⟩ := hxs e (by simp); exact ⟨hfS, hfok, hfa, hfc⟩
             · exact hm e he
lemma zb7 {mode : Bool} {mz tm fm k k' : ℕ}
   (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm) (hT0 : tm ≠ 0) (hT1 : tm ≠ mz)
   {v : List W} {xs : List X} {S : Finset ℕ}
   (hrep : Rep v S) (hsub : ∀ w ∈ v, w.tt &&& mz = w.tt)
   (haux : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt)
   (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (hm : Min R mz tm k' S) (hk : k' ≤ k) :
   ∃ y v1 v2,
     (∀ F : ℕ → ℕ → ℕ → Bool, zcp mode (bif mode then za0 fm else za0 tm) (k + 1) v.length xs F = F y v1 v2) ∧
     (y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK R mz tm k' S)) ∧
     (v.length = k → y = 0 → ∀ x ∈ S, za8 v1 v2 x = false → za4 tm fm S x) := by
 have hfm_f : ∀ f, fm.testBit f = true → tm.testBit f = false := fun f hf => za5 htm (hfm ▸ hf)
 have hsz := hm.size
 have hcard := hrep.card
 have hndX : (xs.map (fun a => a.w.tt)).Nodup := by
   have : xs.map (fun a => a.w.tt) = v.map W.tt := by rw [← hmap, List.map_map]; rfl
   rw [this]; exact hrep.1
 have hxs_nd : xs.Nodup := List.Nodup.of_map _ hndX
 have hpwX : xs.Pairwise (fun a b => a.w.tt ≠ b.w.tt) := List.pairwise_map.1 hndX
 have hmemS : ∀ a ∈ xs, a.w.tt ∈ S := fun a ha => hrep.mem.2 ⟨a.w, hmap ▸ List.mem_map_of_mem ha, rfl⟩
 have hSsub : ∀ x ∈ S, x &&& mz = x := fun x hx => by
   obtain ⟨w, hwv, rfl⟩ := hrep.mem.1 hx; exact hsub w hwv
 have hTmz : tm &&& mz = tm := by rw [htm, Nat.and_assoc, Nat.and_self]
 have h0S : 0 ∉ S := (Min.proper hTmz hT0 hT1 hSsub hm).1
 have e : ∀ F : ℕ → ℕ → ℕ → Bool, zcp mode (bif mode then za0 fm else za0 tm) (k + 1) v.length xs F =
     bif Nat.beq v.length (k + 1) then (bif rect xs [] then false else F 0 1 1) else
     bif Nat.beq (v.length + 1) (k + 1) then
       zee mode (bif mode then za0 fm else za0 tm) xs
         (fun v1 v2 => F (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq v1 0)) v1 v2) xs [] else
     bif Nat.beq (v.length + 2) (k + 1) then
       (bif zd6 mode (bif mode then za0 fm else za0 tm) xs then F 0 1 1 else false) else
     bif Nat.beq (v.length + 3) (k + 1) then
       (bif ze9 mode (bif mode then za0 fm else za0 tm) xs then F 0 1 1 else false) else
     F 0 1 1 := by
   intro F; unfold zcp; simp only [bR]
 have triv_vc : ∀ x ∈ S, za8 1 1 x = false → za4 tm fm S x := fun x _ h => by simp [za8] at h
 cases h1 : Nat.beq v.length (k + 1) with
 | true =>
   have h1' := Nat.eq_of_beq_eq_true h1
   have hrect : rect xs [] = false := by
     obtain ⟨x, f, q1, q2, q3⟩ := chrom (fun _ h => h) hfm_f hm.1 hm.2
     refine rect_false (hpwX.imp_of_mem fun {a b} ha hb hab _ _ => ?_) (by simp)
     cases hh : hit b a with
     | false => rfl
     | true =>
       have hcol := q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (zbl (hxok b hb) (hxok a ha) hh)
       have ca := q2 a.w.tt (hmemS a ha); have cb := q2 b.w.tt (hmemS b hb); omega
   exact ⟨0, 1, 1, fun F => by rw [e, h1, hrect]; rfl, Or.inl rfl, fun _ _ => triv_vc⟩
 | false =>
   cases h2 : Nat.beq (v.length + 1) (k + 1) with
   | true =>
     have h2' := Nat.eq_of_beq_eq_true h2
     obtain ⟨j, f, env, col, Pi, hKS, hj⟩ := Min.ks (fun _ h => h) hfm_f hm.1 hm.2
     have hj1 : j ≤ 1 := by omega
     have hKS1 : KS tm fm S 1 f env col Pi :=
       ⟨hKS.own, hKS.envR, hKS.envP, hKS.s1, hKS.s2, hKS.piR, hKS.s3, fun x hx => le_trans (hKS.lab x hx) hj1⟩
     have hinj : ∀ e1 ∈ xs, ∀ e2 ∈ xs, e1.w.tt = e2.w.tt → e1 = e2 := zb6 hndX
     have hrefl : ∀ e ∈ xs, e.x ≠ 0 → hit e e = true := fun e he => hit_refl (hxok e he)
     obtain ⟨cs, hcs_eq, hcs_ok, hcs_disj, hcs_cov⟩ := zed (col := col) xs [] []
       (fun w hw => hKS1.lab w.w.tt (hmemS w hw))
       (fun e1 h1 e2 h2 => hinj e1 (by simpa using h1) e2 (by simpa using h2))
       (fun e he => hrefl e (by simpa using he))
       (by simp) (by simp [zaw]) (by simp) (by simp)
       (hpwX.imp_of_mem fun {a b} ha hb hab _ _ hh =>
         hKS1.ht_ne (hmemS b hb) (hmemS a ha) hab.symm (zbl (hxok b hb) (hxok a ha) hh))
     rw [List.append_nil] at hcs_ok hcs_cov
     have hfr_sub : ∀ e ∈ zal xs, e ∈ xs := fun e he => (collectFree_mem.1 he).1
     obtain ⟨q1, q2, q3, q4, _, q6, q7⟩ := zei cs (zal xs) [] hfr_sub hcs_ok hcs_disj (by simp) (by simp [zaw]) (by simp)
     set pr := zey cs (zal xs) []
     have hcov1 : ∀ e ∈ xs, col e.w.tt = 1 → e ∈ pr.1 ∨ ∃ cm ∈ pr.2, e ∈ cm.a ∨ e ∈ cm.b := by
       intro e he _
       by_cases hx0 : e.x = 0
       · exact Or.inl (q2 e (collectFree_mem.2 ⟨he, hx0⟩))
       · obtain ⟨cm, hcm, hecm⟩ := hcs_cov e he hx0
         by_cases hcb : cm.b = []
         · rcases hecm with ha | hb
           · exact Or.inl (q3 cm hcm hcb e ha)
           · rw [hcb] at hb; simp at hb
         · exact Or.inr ⟨cm, q4 cm hcm hcb, hecm⟩
     have hbip : za9 mode (bif mode then za0 fm else za0 tm) pr.2 0 0 pr.1 = true :=
       zcf hKS1 hrep hmap hxok haux pr.2 0 0 pr.1 (fun c hc => (q6 c hc).1) q1 hcov1
         (fun _ h => by simp at h) (fun _ h => by simp at h)
     have hvc_spec := zdm hmemS h0S hinj hrefl hxok q6 q7
     set vc := zch pr.2
     have hbh : ∀ F : ℕ → ℕ → ℕ → Bool,
         zee mode (bif mode then za0 fm else za0 tm) xs
           (fun v1 v2 => F (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq v1 0)) v1 v2) xs [] =
         F (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq vc.1 0)) vc.1 vc.2 := fun F => by
       unfold zee
       rw [hcs_eq]
       dsimp only [pr]
       rw [hbip]
     rcases hvc_spec with ⟨hvc0, htwo⟩ | ⟨hvcne0, hav⟩
     · refine ⟨1, vc.1, vc.2, fun F => ?_, Or.inr ⟨rfl, by omega, nk_ok htm hfm hrep hmap hxok hm (by omega) htwo⟩, fun _ h => by omega⟩
       rw [e, h1, h2]; simp only [Bool.cond_false, Bool.cond_true, hbh, hvc0]; rfl
     · have hbeq0 : Nat.beq vc.1 0 = false := Bool.eq_false_iff.2 fun h => hvcne0 (Nat.eq_of_beq_eq_true h)
       refine ⟨0, vc.1, vc.2, fun F => ?_, Or.inl rfl, fun _ _ => hav⟩
       rw [e, h1, h2]; simp only [Bool.cond_false, Bool.cond_true, hbh, hbeq0]
   | false =>
     cases h3 : Nat.beq (v.length + 2) (k + 1) with
     | true =>
       have h3' := Nat.eq_of_beq_eq_true h3
       obtain ⟨j, f, env, col, Pi, hKS, hj⟩ := Min.ks (fun _ h => h) hfm_f hm.1 hm.2
       have hj2 : j ≤ 2 := by omega
       have hKS2 : KS tm fm S 2 f env col Pi :=
         ⟨hKS.own, hKS.envR, hKS.envP, hKS.s1, hKS.s2, hKS.piR, hKS.s3, fun x hx => le_trans (hKS.lab x hx) hj2⟩
       have hk4 : zbd xs [] = false := by
         refine zdo (col := fun a => col a.w.tt) (acc := []) ?_ ?_ List.Pairwise.nil (by simp) (by simp)
         · intro a ha; simp only [List.append_nil] at ha; have := hKS2.lab a.w.tt (hmemS a ha); omega
         · exact hpwX.imp_of_mem fun {a b} ha hb hab _ _ hh =>
             hKS2.ht_ne (hmemS b hb) (hmemS a ha) hab.symm (zbl (hxok b hb) (hxok a ha) hh)
       obtain ⟨sj1, sj2, sj3, sj4, _, _⟩ := zcj xs xs [] [] hxs_nd List.nodup_nil (by simp)
       set pr := zbq xs xs [] []
       have ha3 : zcr mode (bif mode then za0 fm else za0 tm) pr.2 pr.1 [] [] 0 0 [] 0 0 = true :=
         zer hKS2 hrep hmap hxok haux (fun e he => (sj3 e he).elim id (by simp))
           pr.1 [] [] 0 0 [] 0 0 sj1 (fun e he => (sj2 e he).elim id (by simp))
           (by simp) (by simp) (by simp) (by simp)
           (fun e he _ => Or.inr (sj4 e he)) (fun e he _ => Or.inr (sj4 e he))
           (fun _ h => by simp at h) (fun _ h => by simp at h)
           (fun _ h => by simp at h) (fun _ h => by simp at h)
       have hkw3 : zd6 mode (bif mode then za0 fm else za0 tm) xs = true := by
         unfold zd6; rw [hk4]; exact ha3
       exact ⟨0, 1, 1, fun F => by rw [e, h1, h2, h3, hkw3]; rfl, Or.inl rfl, fun _ _ => triv_vc⟩
     | false =>
       cases h4 : Nat.beq (v.length + 3) (k + 1) with
       | false => exact ⟨0, 1, 1, fun F => by rw [e, h1, h2, h3, h4]; rfl, Or.inl rfl, fun _ _ => triv_vc⟩
       | true =>
         have h4' := Nat.eq_of_beq_eq_true h4
         obtain ⟨j, f, env, col, Pi, hKS, hj⟩ := Min.ks (fun _ h => h) hfm_f hm.1 hm.2
         have hj3 : j ≤ 3 := by omega
         have hKS3 : KS tm fm S 3 f env col Pi :=
           ⟨hKS.own, hKS.envR, hKS.envP, hKS.s1, hKS.s2, hKS.piR, hKS.s3, fun x hx => le_trans (hKS.lab x hx) hj3⟩
         obtain ⟨sj1, sj2, sj3, sj4, _, _⟩ := zcj xs xs [] [] hxs_nd List.nodup_nil (by simp)
         set pr := zbq xs xs [] []
         have ha4 : zcg mode (bif mode then za0 fm else za0 tm) pr.2 pr.1 [] [] 0 0 [] 0 0 [] 0 0 = true :=
           zeq hKS3 hrep hmap hxok haux (fun e he => (sj3 e he).elim id (by simp))
             pr.1 [] [] 0 0 [] 0 0 [] 0 0 sj1 (fun e he => (sj2 e he).elim id (by simp))
             (by simp) (by simp) (by simp) (by simp) (by simp)
             (fun e he _ => Or.inr (sj4 e he)) (fun e he _ => Or.inr (sj4 e he)) (fun e he _ => Or.inr (sj4 e he))
             (fun _ h => by simp at h) (fun _ h => by simp at h)
             (fun _ h => by simp at h) (fun _ h => by simp at h)
             (fun _ h => by simp at h) (fun _ h => by simp at h)
         have hkw4 : ze9 mode (bif mode then za0 fm else za0 tm) xs = true := ha4
         exact ⟨0, 1, 1, fun F => by rw [e, h1, h2, h3, h4, hkw4]; rfl, Or.inl rfl, fun _ _ => triv_vc⟩
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 6 = 0 ∧ i / 6 < n
lemma pk_of {n : ℕ} {x : ℕ} (h : isPk n x) : x = pk n (fun j => (x.testBit (6 * j)).toNat) := by
 apply Nat.eq_of_testBit_eq; intro i
 rw [zac (fun j _ => by cases x.testBit (6 * j) <;> simp)]
 split_ifs with hi
 · by_cases hm : i % 6 = 0
   · have he : 6 * (i / 6) = i := by omega
     rw [hm, he]; cases x.testBit i <;> simp
   · cases hx : x.testBit i
     · cases x.testBit (6 * (i / 6))
       · simp [Nat.zero_testBit]
       · have h1 : (1 : ℕ).testBit (i % 6) = false := by
           cases hb : (1 : ℕ).testBit (i % 6)
           · rfl
           · exact absurd ((Nat.testBit_one_eq_true_iff_self_eq_zero).1 hb) hm
         simpa using h1.symm
     · exact absurd (h i hx).1 hm
 · cases hx : x.testBit i
   · rfl
   · exact absurd (h i hx).2 hi
lemma zea {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) :=
 fun i hi => hx i (by rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.1)
lemma zf8 {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) :=
 fun i hi => by rw [Nat.testBit_or, Bool.or_eq_true] at hi; exact hi.elim (hx i) (hy i)
lemma pk_zero (n : ℕ) : pk n (fun _ => 0) = 0 := by
 induction n with
 | zero => rfl
 | succ n ih => simp [pk, ih]
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) (i : ℕ) :
   (pL L).testBit i = true ↔ (i % 6 = 0 ∧ i / 6 < L.length ∧ L.getD (i / 6) 0 = 1) := by
 have hlt : ∀ j < L.length, L.getD j 0 ≤ 1 := fun j hj => by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact h _ (List.getElem_mem hj)
 rw [pL_pk, zac (fun j hj => by have := hlt j hj; omega)]
 split_ifs with hi
 · have := hlt (i / 6) hi
   generalize L.getD (i / 6) 0 = d at *
   interval_cases d
   · simp
   · simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hi]
 · simp [hi]
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
 have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (6 * j)).toNat
lemma zfa (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (6 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma zay (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma zd8 {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
 pa : isPk P.length w.a
 pb : isPk P.length w.b
 ec : w.c = w.a ||| w.b
 ca : ∀ j < P.length, w.a.testBit (6 * j) = true → w.tt &&& P.getD j 0 = 0
 cb : ∀ j < P.length, w.b.testBit (6 * j) = true → w.tt &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact zf8 h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (6 * j) = true) :
   Cst (P.getD j 0) w.tt := by
 rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
 exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (tm k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
 ∀ j < P.length, ∀ q, q + b j < k → ¬ Sol Z0 (P.getD j 0) (tm &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (mode : Bool) (dom mz : ℕ) (P : List ℕ) (tm k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
 rep : Rep v S
 sub : ∀ w ∈ v, w.tt &&& mz = w.tt
 aux : ∀ w ∈ v, w.aux = zai mode dom w.tt
 wok : ∀ w ∈ v, WOk P w
 bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 31) ∧ Cl P tm k b S ∧ z = pk P.length (fun j => 32 + b j - cnt v j)
structure Ctx (mode : Bool) (dom mz tm fm g : ℕ) (P : List ℕ) : Prop where
 hmz : mz < 2 ^ za1
 htm : tm = T &&& mz
 hfm : fm = mz ^^^ tm
 hdom : dom = bif mode then tm else fm
 hT0 : tm ≠ 0
 hT1 : tm ≠ mz
 hP : ∀ j < P.length, P.getD j 0 &&& mz = P.getD j 0 ∧ tm &&& P.getD j 0 ≠ 0 ∧ tm &&& P.getD j 0 ≠ P.getD j 0
 hg : g = pk P.length (fun _ => 32)
lemma cnt_le {mode : Bool} {dom mz tm fm g k k' : ℕ} {P : List ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ}
   (X : Ctx mode dom mz tm fm g P) (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
   (hc : Cl P tm k b S) (hm : Min R mz tm k' S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
 intro j hj
 obtain ⟨_, p2, p3⟩ := X.hP j hj
 have hcnt_card : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
   have e : cnt v j = (v.filter (fun w => w.c.testBit (6 * j))).length := by
     clear hr hw
     induction v with
     | nil => rfl
     | cons w v ih =>
       rw [zay, ih, List.filter_cons, fl]
       cases w.c.testBit (6 * j) <;> simp; omega
   rw [e, ← List.length_map W.tt, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
   apply Finset.card_le_card
   intro x hx
   simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
   obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
   rw [Finset.mem_filter]
   exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
 obtain ⟨q, hq, hs⟩ := hm.const p2 p3
 have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
 omega
lemma guard_ok {mode : Bool} {dom mz tm fm g k k' z : ℕ} {P : List ℕ} {v : List W} {S : Finset ℕ}
   (X : Ctx mode dom mz tm fm g P) (hr : StOk mode dom mz P tm k z v S) (hm : Min R mz tm k' S) (hk : k' ≤ k) :
   Nat.beq (Nat.land z g) g = true := by
 obtain ⟨b, hb, hc, hz⟩ := hr.bud
 have hle := cnt_le X hr.rep hr.wok hc hm hk
 change (z &&& g == g) = true
 rw [beq_iff_eq, hz, X.hg, zca (fun j hj => by have := hb j hj; omega)]
 intro j hj; have := hle j hj; omega
lemma zfd {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} (X : Ctx mode dom mz tm fm g P)
   {f : ℕ → List W → Bool} {z k k' : ℕ} {r : List W} {S : Finset ℕ}
   {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
   (hr : StOk mode dom mz P tm k z r S) (hm : Min R mz tm k' S) (hk : k' ≤ k) (h : child f g mk z = false) :
   f z r = false := by
 simp only [child, zaf, guard_ok X hr hm hk, hmk] at h
 exact h
def opW (mode : Bool) (dom : ℕ) (d : Bool) (a c : W) : W :=
 let tt := op d a.tt c.tt
 let x := bif d then a.a &&& c.a else a.a ||| c.a
 let y := bif d then a.b ||| c.b else a.b &&& c.b
 ⟨tt, zai mode dom tt, x, y, x ||| y, 0⟩
lemma opW_ok {mode : Bool} {dom : ℕ} {P : List ℕ} (d : Bool) {a c : W} (ha : WOk P a) (hc : WOk P c) :
   WOk P (opW mode dom d a c) := by
 cases d with
 | false =>
   refine ⟨zf8 ha.pa hc.pa, zea ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
   · change op false a.tt c.tt &&& P.getD j 0 = 0
     rw [zbz]
     simp only [opW, Bool.cond_false, Nat.testBit_or, Bool.or_eq_true] at h
     rcases h with h | h
     · rw [ha.ca j hj h]; simp [op]
     · rw [hc.ca j hj h]; simp [op]
   · change op false a.tt c.tt &&& P.getD j 0 = P.getD j 0
     rw [zbz]
     simp only [opW, Bool.cond_false, Nat.testBit_and, Bool.and_eq_true] at h
     rw [ha.cb j hj h.1, hc.cb j hj h.2]; simp [op]
 | true =>
   refine ⟨zea ha.pa, zf8 ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
   · change op true a.tt c.tt &&& P.getD j 0 = 0
     rw [zbz]
     simp only [opW, Bool.cond_true, Nat.testBit_and, Bool.and_eq_true] at h
     rw [ha.ca j hj h.1, hc.ca j hj h.2]; simp [op]
   · change op true a.tt c.tt &&& P.getD j 0 = P.getD j 0
     rw [zbz]
     simp only [opW, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true] at h
     rcases h with h | h
     · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
     · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt y))) := by
 induction v with
 | nil => intro h; rfl
 | cons w v ih =>
   intro h
   change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
     (rm x y v h) (Nat.beq w.tt y)) (rm x y v h) (Nat.beq w.tt x) : Bool) = _
   rw [bR, bR, ih, ih, List.filter_cons]
   cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.tt ≠ o.tt) :
   ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
 induction v with
 | nil => exact ⟨[o], List.Perm.refl _, fun _ => rfl⟩
 | cons w v ih =>
   obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
   have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.tt o.tt then (bif Nat.beq o.tt w.tt then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
     intro h
     change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
       (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt) : Bool) = _
     rw [bR, bR]
   cases hb : Nat.ble w.tt o.tt with
   | true =>
     refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
     have : Nat.beq o.tt w.tt = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
     rw [e, hb, this]; rfl
   | false =>
     refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
     rw [e, hb, hr]; rfl
lemma zbf {v : List W} (hv : (v.map W.tt).Nodup) {a : W} (ha : a ∈ v) :
   (a :: v.filter (fun w => !Nat.beq w.tt a.tt)).Perm v := by
 induction v with
 | nil => simp at ha
 | cons w v ih =>
   simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
   have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
   simp only [List.mem_cons] at ha
   rcases ha with rfl | ha
   · have : v.filter (fun w => !Nat.beq w.tt a.tt) = v := by
       rw [List.filter_eq_self]
       intro w' hw'
       rw [hne _ _ (hv.1 w' hw')]; rfl
     rw [List.filter_cons, this]; simp
   · have httne : w.tt ≠ a.tt := fun e => hv.1 a ha e.symm
     rw [List.filter_cons, hne w.tt a.tt httne]
     simp only [Bool.not_false, ↓reduceIte]
     exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2_tt {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt y)) =
   (v.filter (fun w => !Nat.beq w.tt x)).filter (fun w => !Nat.beq w.tt y) := by
 rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> rfl
lemma zdz {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt x)) = v.filter (fun w => !Nat.beq w.tt x) := by
 congr 1; funext w; cases Nat.beq w.tt x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
 | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
 | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
 | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
 | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
   cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
 cases h with
 | ff h => have := zd8 h j; simp only [zay] at this; simp; omega
 | tf h => have := zd8 h j; simp only [zay] at this; simp; omega
 | ft h => have := zd8 h j; simp only [zay] at this; simp; omega
 | tt h => have := zd8 h j; simp only [zay] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
 have : w ∈ o :: v := by
   cases h with
   | ff h => exact h.subset (by simp [hw])
   | tf h => exact h.subset (by simp [hw])
   | ft h => exact h.subset (by simp [hw])
   | tt h => exact h.subset (by simp [hw])
 simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
   r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
 cases h with
 | ff h => have := h.length_eq; simp at this ⊢; omega
 | tf h => have := h.length_eq; simp at this ⊢; omega
 | ft h => have := h.length_eq; simp at this ⊢; omega
 | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
   (ha : a ∈ v) (hc : c ∈ v) (_hac : a.tt ≠ c.tt) (ho : o.tt ∉ S)
   (hS : ∀ x, x ∈ S' ↔ x = o.tt ∨ (x ∈ S ∧ (x = a.tt → ka = true) ∧ (x = c.tt → kc = true))) : Rep r S' := by
 have hov : ((o :: v).map W.tt).Nodup := by
   simp only [List.map_cons, List.nodup_cons]
   refine ⟨fun hm => ho ?_, hr.1⟩
   rw [← hr.2]; simpa using hm
 have hvS : ∀ x, x ∈ v.map W.tt ↔ x ∈ S := fun x => by rw [← hr.2]; simp
 have hm : ∀ x, x ∈ (o :: v).map W.tt ↔ x = o.tt ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
 have haS := (hvS a.tt).1 (List.mem_map_of_mem ha)
 have hcS := (hvS c.tt).1 (List.mem_map_of_mem hc)
 have hao : a.tt ≠ o.tt := fun e => ho (e ▸ haS)
 have hco : c.tt ≠ o.tt := fun e => ho (e ▸ hcS)
 cases h with
 | ff h =>
   have hn := (h.map W.tt).nodup_iff.2 hov
   simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
   refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
   have hx := (h.map W.tt).mem_iff (a := x)
   rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
   rw [List.mem_toFinset, hS]
   constructor
   · intro h1
     have n1 : x ≠ a.tt := fun e => hn.1.2 (e ▸ h1)
     have n2 : x ≠ c.tt := fun e => hn.2.1 (e ▸ h1)
     rcases hx.1 (Or.inr (Or.inr h1)) with e | e
     · exact Or.inl e
     · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
   · rintro (e | ⟨e, f1, f2⟩)
     · rcases hx.2 (Or.inl e) with e' | e' | e'
       · exact absurd (e'.symm.trans e) hao
       · exact absurd (e'.symm.trans e) hco
       · exact e'
     · rcases hx.2 (Or.inr e) with e' | e' | e'
       · exact absurd (f1 e') (by simp)
       · exact absurd (f2 e') (by simp)
       · exact e'
 | tf h =>
   have hn := (h.map W.tt).nodup_iff.2 hov
   simp only [List.map_cons, List.nodup_cons] at hn
   refine ⟨hn.2, Finset.ext fun x => ?_⟩
   have hx := (h.map W.tt).mem_iff (a := x)
   rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
   rw [List.mem_toFinset, hS]
   constructor
   · intro h1
     have n2 : x ≠ c.tt := fun e => hn.1 (e ▸ h1)
     rcases hx.1 (Or.inr h1) with e | e
     · exact Or.inl e
     · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
   · rintro (e | ⟨e, _, f2⟩)
     · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
     · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
 | ft h =>
   have hn := (h.map W.tt).nodup_iff.2 hov
   simp only [List.map_cons, List.nodup_cons] at hn
   refine ⟨hn.2, Finset.ext fun x => ?_⟩
   have hx := (h.map W.tt).mem_iff (a := x)
   rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
   rw [List.mem_toFinset, hS]
   constructor
   · intro h1
     have n2 : x ≠ a.tt := fun e => hn.1 (e ▸ h1)
     rcases hx.1 (Or.inr h1) with e | e
     · exact Or.inl e
     · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
   · rintro (e | ⟨e, f1, _⟩)
     · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
     · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
 | tt h =>
   have hn := (h.map W.tt).nodup_iff.2 hov
   refine ⟨hn, Finset.ext fun x => ?_⟩
   have hx := (h.map W.tt).mem_iff (a := x)
   rw [hm] at hx
   rw [List.mem_toFinset, hS, hx]; simp
lemma zej {o a c : W} {v r : List W}
   (ho : ∀ w ∈ v, w.tt ≠ o.tt) (hp : r.Perm (o :: v)) (hv : (v.map W.tt).Nodup)
   (ha : a ∈ v) (hc : c ∈ v) (hac : a.tt ≠ c.tt) :
   Shape o a c v false false (r.filter (fun w => !(Nat.beq w.tt a.tt || Nat.beq w.tt c.tt))) ∧
   Shape o a c v true false (r.filter (fun w => !(Nat.beq w.tt c.tt || Nat.beq w.tt c.tt))) ∧
   Shape o a c v false true (r.filter (fun w => !(Nat.beq w.tt a.tt || Nat.beq w.tt a.tt))) ∧ Shape o a c v true true r := by
 have hnd : (r.map W.tt).Nodup := by
   refine (hp.map W.tt).nodup_iff.2 ?_
   simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
   exact ⟨fun w hw => ho w hw, hv⟩
 have har : a ∈ r := hp.symm.subset (by simp [ha])
 have hcr : c ∈ r := hp.symm.subset (by simp [hc])
 have p1 := zbf hnd har
 have p2 := zbf hnd hcr
 have hcr' : c ∈ r.filter (fun w => !Nat.beq w.tt a.tt) := by
   rw [List.mem_filter]; refine ⟨hcr, ?_⟩
   have : Nat.beq c.tt a.tt = false := Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm
   rw [this]; rfl
 have hnd' : ((r.filter (fun w => !Nat.beq w.tt a.tt)).map W.tt).Nodup := hnd.sublist (List.filter_sublist.map _)
 have p12 := zbf hnd' hcr'
 refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
 · rw [filter2_tt]; exact ((p12.cons a).trans p1).trans hp
 · rw [zdz]; exact p2.trans hp
 · rw [zdz]; exact p1.trans hp
lemma fl_pk {P : List ℕ} {w : W} (h : WOk P w) : w.c = pk P.length (fl w) := pk_of h.pc
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
 rw [pk_of (zea ha.pc)]
 refine zbs fun j _ => ?_
 unfold fl; rw [Nat.testBit_and]
 cases a.c.testBit (6 * j) <;> cases c.c.testBit (6 * j) <;> rfl
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (j : ℕ) : fl a j ≤ cnt v j := by
 classical
 have e := ((List.perm_cons_erase ha).map (fun w => fl w j)).sum_eq
 change cnt v j = fl a j + _ at e; omega
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hne : a.tt ≠ c.tt) (j : ℕ) :
   fl a j + fl c j ≤ cnt v j := by
 classical
 have hne' : c ≠ a := fun e => hne (by rw [e])
 have hc' : c ∈ v.erase a := (List.mem_erase_of_ne hne').2 hc
 have e := ((List.perm_cons_erase ha).trans ((List.perm_cons_erase hc').cons a)).map (fun w => fl w j) |>.sum_eq
 change cnt v j = fl a j + (fl c j + _) at e; omega
lemma zdi {mz tm fm k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
   {S S' : Finset ℕ} {ax : X} {c : W}
   (hax : XOk tm fm S ax) (hb : Bi R false ax.w.tt c.tt S S') (hl : Live R mz tm k' S') (hk : ax.w.tt ∉ S') :
   Nat.beq (Nat.land ax.x c.tt) ax.x = true := by
 change (ax.x &&& c.tt == ax.x) = true
 rw [beq_iff_eq]
 apply Nat.eq_of_testBit_eq; intro t
 rw [Nat.testBit_and]
 cases hx : ax.x.testBit t
 · simp
 · simp only [Bool.true_and]
   obtain ⟨f, htf, huq⟩ := (hax.1 t).1 hx
   obtain ⟨w, hwS', hsep⟩ := hl.cov htf.1 (za5 htm (hfm ▸ htf.2))
   have hsub := hb.sub.2.2 hwS'
   rw [Finset.mem_insert] at hsub
   rcases hsub with rfl | hwS
   · have h1 := hsep.1
     change (ax.w.tt &&& c.tt).testBit t = true at h1
     rw [Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.2
   · exact absurd hsep (huq.2 w hwS (fun e => hk (e ▸ hwS')))
lemma ze0 {mz tm fm k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
   {S S' : Finset ℕ} {ax : X} {c : W}
   (hax : XOk tm fm S ax) (hb : Bi R true ax.w.tt c.tt S S') (hl : Live R mz tm k' S') (hk : ax.w.tt ∉ S') :
   Nat.beq (Nat.land ax.y c.tt) 0 = true := by
 change (ax.y &&& c.tt == 0) = true
 rw [beq_iff_eq]
 apply Nat.eq_of_testBit_eq; intro f
 rw [Nat.testBit_and, Nat.zero_testBit]
 cases hy : ax.y.testBit f
 · simp
 · simp only [Bool.true_and]
   obtain ⟨t, htf, huq⟩ := (hax.2 f).1 hy
   obtain ⟨w, hwS', hsep⟩ := hl.cov htf.1 (za5 htm (hfm ▸ htf.2))
   have hsub := hb.sub.2.2 hwS'
   rw [Finset.mem_insert] at hsub
   rcases hsub with rfl | hwS
   · have h2 := hsep.2
     change (ax.w.tt ||| c.tt).testBit f = false at h2
     rw [Nat.testBit_or, Bool.or_eq_false_iff] at h2; exact h2.2
   · exact absurd hsep (huq.2 w hwS (fun e => hk (e ▸ hwS')))
def zd3 (e n : ℕ) (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) :
   W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool :=
 bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 h else f1 h) else f0 h
lemma zbu {e n : ℕ} {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {a c : W} {oa oc : Bool} {tt x y : ℕ}
   (hp : zd3 e n h a c oa oc tt x y = false)
   (h0 : ¬ (n ≤ e) → oa = true ∧ oc = true) (h1 : ¬ (n + 1 ≤ e) → oa = true ∨ oc = true) :
   h a c oa oc tt x y = false := by
 unfold zd3 at hp
 cases b1 : Nat.ble n e with
 | false =>
   rw [b1, Bool.cond_false] at hp
   have hle : ¬ (n ≤ e) := fun h' => by rw [Nat.ble_eq_true_of_le h'] at b1; simp at b1
   obtain ⟨rfl, rfl⟩ := h0 hle
   unfold f0 at hp; exact hp
 | true =>
   rw [b1, Bool.cond_true] at hp
   cases b2 : Nat.ble (Nat.succ n) e with
   | true => rw [b2, Bool.cond_true] at hp; exact hp
   | false =>
     rw [b2, Bool.cond_false] at hp
     have hle : ¬ (n + 1 ≤ e) := fun h' => by rw [Nat.ble_eq_true_of_le h'] at b2; simp at b2
     unfold f1 at hp; simp only [bR] at hp
     rcases h1 hle with rfl | rfl
     · simpa using hp
     · cases oa <;> simpa using hp
lemma porOk_true {ls a b s : ℕ} (h : ls = 0 ∨ a = ls ∨ b = ls ∨ ls < s) : porOk ls a b s = true := by
 unfold porOk; simp only [bR]
 rcases h with rfl | rfl | rfl | hlt
 · simp
 · cases Nat.beq a 0 <;> simp
 · cases Nat.beq b 0 <;> cases Nat.beq a b <;> simp
 · have hble : Nat.ble s ls = false := by
     cases hb : Nat.ble s ls with
     | true => have := Nat.le_of_ble_eq_true hb; omega
     | false => rfl
   cases Nat.beq ls 0 <;> cases Nat.beq a ls <;> cases Nat.beq b ls <;> simp [hble]
lemma zbk {mode : Bool} {dom tm fm ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {g e n v1 v2 z : ℕ} {v : List W} {xs : List X}
   {a c : W} {oa oc : Bool} {tt x y : ℕ}
   (hp : midP mode dom tm fm ls0 f g e n v1 v2 z v xs a c oa oc tt x y = false)
   (hpor : ls0 = 0 ∨ a.tt = ls0 ∨ c.tt = ls0 ∨ ls0 < tt) :
   mid mode dom tm fm (f tt) g e n v1 v2 z v xs a c oa oc tt x y = false := by
 unfold midP at hp; unfold mid
 rw [zaf, bR, porOk_true hpor, Bool.cond_true] at hp
 rw [zaf]; exact hp
lemma zdw {mode : Bool} {dom tm fm ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {g e n v1 v2 z : ℕ} {v : List W} {xs : List X}
   {a c : W} {oa oc : Bool} {tt x y : ℕ}
   (hp : zd3 e n (midP mode dom tm fm ls0 f g e n v1 v2 z v xs) a c oa oc tt x y = false)
   (hpor : ls0 = 0 ∨ a.tt = ls0 ∨ c.tt = ls0 ∨ ls0 < tt) :
   zd3 e n (mid mode dom tm fm (f tt) g e n v1 v2 z v xs) a c oa oc tt x y = false := by
 unfold zd3 at hp ⊢
 revert hp
 cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
 · unfold f0 at hp ⊢; simp only [bR] at hp ⊢; revert hp
   cases oa <;> cases oc <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
   exact zbk hp hpor
 · unfold f0 at hp ⊢; simp only [bR] at hp ⊢; revert hp
   cases oa <;> cases oc <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
   exact zbk hp hpor
 · unfold f1 at hp ⊢; simp only [bR] at hp ⊢; revert hp
   cases oa with
   | true => simp only [Bool.cond_true]; intro hp; exact zbk hp hpor
   | false =>
     simp only [Bool.cond_false]
     cases oc with
     | false => simp only [Bool.cond_false]; intro hp; exact hp
     | true => simp only [Bool.cond_true]; intro hp; exact zbk hp hpor
 · exact zbk hp hpor
lemma zd5 {tm fm tt : ℕ} : ∀ {v : List W},
   (∀ w ∈ v, ¬ Dom tm fm w.tt tt) → zc6 (Nat.land tt tm) fm tt v = false := by
 intro v
 induction v with
 | nil => intro _; rfl
 | cons w rest ih =>
   intro hnd
   change Bool.rec (motive := fun _ => Bool) (zc6 (Nat.land tt tm) fm tt rest)
     (Bool.rec (motive := fun _ => Bool) (zc6 (Nat.land tt tm) fm tt rest) true
       (Nat.beq (Nat.land (Nat.land w.tt fm) tt) (Nat.land w.tt fm)))
     (Nat.beq (Nat.land (Nat.land tt tm) w.tt) (Nat.land tt tm)) = false
   cases h1 : Nat.beq (Nat.land (Nat.land tt tm) w.tt) (Nat.land tt tm) with
   | false => exact ih fun u hu => hnd u (by simp [hu])
   | true =>
     cases h2 : Nat.beq (Nat.land (Nat.land w.tt fm) tt) (Nat.land w.tt fm) with
     | false => exact ih fun u hu => hnd u (by simp [hu])
     | true =>
       exfalso
       have e1 : (tt &&& tm) &&& w.tt = tt &&& tm := Nat.eq_of_beq_eq_true h1
       have e2 : (w.tt &&& fm) &&& tt = w.tt &&& fm := Nat.eq_of_beq_eq_true h2
       refine hnd w (by simp) ⟨fun t ht htt => ?_, fun f hf htf => ?_⟩
       · have hb := congrArg (fun n => n.testBit t) e1
         simp only [Nat.testBit_and, ht, htt, Bool.and_true] at hb
         exact hb
       · have hb := congrArg (fun n => n.testBit f) e2
         simp only [Nat.testBit_and, hf, htf, Bool.and_false, Bool.and_true] at hb
         exact hb.symm
lemma put_eq {mode : Bool} {dom mz tm fm : ℕ} (htm : tm = T &&& mz)
   {d : Bool} {a c : W} {v : List W}
   (hd0 : ¬ Dom tm fm 0 (opW mode dom d a c).tt)
   (hdm : ¬ Dom tm fm mz (opW mode dom d a c).tt)
   (hdv : ∀ w ∈ v, ¬ Dom tm fm w.tt (opW mode dom d a c).tt) (h : List W → Bool) :
   put mode dom tm fm (opW mode dom d a c).tt (opW mode dom d a c).a (opW mode dom d a c).b v h = ins (opW mode dom d a c) v h := by
 have hb0 : Nat.beq (Nat.land (opW mode dom d a c).tt tm) 0 = false := by
   refine Bool.eq_false_iff.2 fun h' => hd0 ⟨fun t ht htt => ?_, fun _ _ _ => Nat.zero_testBit _⟩
   have e := congrArg (fun n => n.testBit t) (Nat.eq_of_beq_eq_true h')
   change ((opW mode dom d a c).tt &&& tm).testBit t = (0 : ℕ).testBit t at e
   rw [Nat.testBit_and, Nat.zero_testBit, ht, htt] at e; simp at e
 have hbm : Nat.beq (Nat.land (opW mode dom d a c).tt fm) fm = false := by
   refine Bool.eq_false_iff.2 fun h' => hdm ⟨fun t ht _ => ?_, fun f hf htf => ?_⟩
   · rw [htm, Nat.testBit_and, Bool.and_eq_true] at ht; exact ht.2
   · have e := congrArg (fun n => n.testBit f) (Nat.eq_of_beq_eq_true h')
     change ((opW mode dom d a c).tt &&& fm).testBit f = fm.testBit f at e
     rw [Nat.testBit_and, hf, htf] at e; simp at e
 have hdv' := zd5 hdv
 simp only [put, zaf, hb0, hbm, hdv']
 cases d <;> rfl
lemma zcn {mode : Bool} {dom tm fm : ℕ} {f : ℕ → List W → Bool} {g e n v1 v2 z : ℕ} {v : List W} {xs : List X}
   {a c : W} {oa oc : Bool} {d' : Bool}
   (h : mid mode dom tm fm f g e n v1 v2 z v xs a c oa oc (opW mode dom d' a c).tt (opW mode dom d' a c).a (opW mode dom d' a c).b = false)
   (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW mode dom d' a c).c) g) g = true) :
   kids (child f g) e n v1 v2 (z + (a.c &&& c.c) - (opW mode dom d' a c).c) a.c c.c a.tt c.tt oa oc xs
     (put mode dom tm fm (opW mode dom d' a c).tt (opW mode dom d' a c).a (opW mode dom d' a c).b v) = false := by
 have ec : Nat.lor (opW mode dom d' a c).a (opW mode dom d' a c).b = (opW mode dom d' a c).c := by cases d' <;> rfl
 simp only [mid, zaf, bR, ec] at h
 have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW mode dom d' a c).c) g) g = true := hg
 rw [hg', Bool.cond_true] at h; exact h
lemma zc3 {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n v1 v2 z x y a c : ℕ} {oa oc : Bool} {xs : List X} {mk : (List W → Bool) → Bool}
   (h : kids ch e n v1 v2 z x y a c oa oc xs mk = false) :
   (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
   (oc = true → n ≤ e → (n = e → za8 v1 v2 a = true) → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
   (oa = true → n ≤ e → (n = e → za8 v1 v2 c = true) → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
   (n + 1 ≤ e → (n + 1 = e → zab a c xs [] = true) → ch mk (z - x - y) = false) := by
 simp only [kids, bR] at h
 have b1 : n ≤ e → Nat.ble n e = true := fun h => Nat.ble_eq_true_of_le h
 have b2 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
 refine ⟨?_, ?_, ?_, ?_⟩
 · intro h1 h2; subst h1 h2
   revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
 · intro h1 h2 hvc; subst h1; rw [b1 h2] at h
   have hvc' : (bif Nat.beq n e then za8 v1 v2 a else true) = true := by
     cases heq : Nat.beq n e with
     | false => rfl
     | true => exact hvc (Nat.eq_of_beq_eq_true heq)
   rw [hvc'] at h
   revert h; simp only [Bool.cond_true]
   change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
   cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
 · intro h1 h2 hvc; subst h1; rw [b1 h2] at h
   have hvc' : (bif Nat.beq n e then za8 v1 v2 c else true) = true := by
     cases heq : Nat.beq n e with
     | false => rfl
     | true => exact hvc (Nat.eq_of_beq_eq_true heq)
   rw [hvc'] at h
   revert h; simp only [Bool.cond_true]
   change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
   cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
 · intro h2 hne2; rw [b2 h2] at h
   have hne2' : (bif Nat.beq (Nat.succ n) e then (bif zab a c xs [] then ch mk (Nat.sub (Nat.sub z x) y) else false)
       else ch mk (Nat.sub (Nat.sub z x) y)) = ch mk (Nat.sub (Nat.sub z x) y) := by
     cases heq : Nat.beq (Nat.succ n) e with
     | false => rfl
     | true => rw [hne2 (Nat.eq_of_beq_eq_true heq)]; rfl
   rw [hne2'] at h
   revert h; simp only [Bool.cond_true]
   change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
   cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma zdu {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {ax cx : X}
   (hp : pair h ax cx = false) (d' : Bool) (mode : Bool) (dom : ℕ) :
   h ax.w cx.w
     (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
     (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
     (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false := by
 rcases ax with ⟨a, xa, ya⟩; rcases cx with ⟨c, xc, yc⟩
 simp only [pair, bR] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 rw [Bool.not_eq_true] at h1
 cases d'
 · exact h1
 · exact hp
lemma zde {lb : ℕ} {h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {ax cx : X}
   (hp : pairO lb h ax cx = false) (d' : Bool) (mode : Bool) (dom : ℕ) (hlb : lb ≤ gkey ax.w.r cx.w.r d') :
   h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w
     (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
     (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
     (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false := by
 rcases ax with ⟨a, xa, ya⟩; rcases cx with ⟨c, xc, yc⟩
 simp only [pairO, bR, zaf, gkeyF_eq] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 rw [Bool.not_eq_true] at h1
 have hb := Nat.ble_eq_true_of_le hlb
 cases d'
 · rw [hb, Bool.cond_true] at h1; exact h1
 · rw [hb, Bool.cond_true] at hp; exact hp
lemma zcy {lb H : ℕ} {h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {ax cx : X}
   (hp : zdv lb H h ax cx = false) (d' : Bool) (mode : Bool) (dom : ℕ)
   (hlb : lb ≤ gkey ax.w.r cx.w.r d') (hhb : hb H (gkey ax.w.r cx.w.r d') = true) :
   h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w
     (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
     (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
     (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false := by
 rcases ax with ⟨a, xa, ya⟩; rcases cx with ⟨c, xc, yc⟩
 simp only [zdv, bR, zaf, gkeyF_eq] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 rw [Bool.not_eq_true] at h1
 have hble := Nat.ble_eq_true_of_le hlb
 cases d'
 · rw [hble, Bool.cond_true, hhb, Bool.cond_true] at h1; exact h1
 · rw [hble, Bool.cond_true, hhb, Bool.cond_true] at hp; exact hp
lemma zbj {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
 induction xs with
 | nil => simp
 | cons a r ih =>
   change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
   rw [bR] at h; intro c hc; simp only [List.mem_cons] at hc
   rcases hc with rfl | hc
   · revert h; cases p c <;> simp
   · refine ih ?_ c hc; revert h; cases scan p r <;> simp
lemma zf4 {h : X → X → Bool} {xs : List X} (hp : zf5 h xs = false) :
   xs.Pairwise (fun a c => h a c = false) := by
 induction xs with
 | nil => simp
 | cons a r ih =>
   change (Bool.rec (motive := fun _ => Bool) (zf5 h r) true (scan (h a) r) : Bool) = false at hp
   rw [bR] at hp; rw [List.pairwise_cons]
   constructor
   · apply zbj; revert hp; cases scan (h a) r <;> simp
   · apply ih; revert hp; cases zf5 h r <;> simp
lemma zdd {h : X → X → Bool} {xs : List X} (hp : zf5 h xs = false) {a c : X}
   (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) : h a c = false ∨ h c a = false := by
 have hpw := zf4 hp
 have : Std.Symm (fun a c : X => h a c = false ∨ h c a = false) := ⟨fun _ _ h => h.symm⟩
 exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false :=
 Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
 induction xs with
 | nil => simp at ha
 | cons x xs ih =>
   change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
   simp only [List.mem_cons] at ha
   rcases ha with rfl | ha
   · rw [h]; simp
   · cases Nat.beq x.w.r 0
     · exact ih ha
     · exact List.mem_cons_of_mem _ (ih ha)
lemma zdx {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
 induction xs with
 | nil => simp at ha
 | cons x xs ih =>
   change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
   simp only [List.mem_cons] at ha
   rcases ha with rfl | ha
   · rw [beq_f h]; simp
   · cases Nat.beq x.w.r 0
     · exact List.mem_cons_of_mem _ (ih ha)
     · exact ih ha
lemma zel {h : X → X → Bool} {xs : List X} (hp : zdt h xs = false) {a c : X}
   (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) (hr : a.w.r = 0 ∨ c.w.r = 0) :
   h a c = false ∨ h c a = false := by
 simp only [zdt, bR] at hp
 cases h1 : zf5 h (fr xs) with
 | true => rw [h1] at hp; simp at hp
 | false =>
   rw [h1, Bool.cond_false] at hp
   by_cases hra : a.w.r = 0
   · by_cases hrc : c.w.r = 0
     · exact zdd h1 (fr_mem ha hra) (fr_mem hc hrc) hne
     · exact Or.inl (zbj (zbj hp a (fr_mem ha hra)) c (zdx hc hrc))
   · have hrc := hr.resolve_left hra
     exact Or.inr (zbj (zbj hp c (fr_mem hc hrc)) a (zdx ha hra))
lemma nodeP_eq (mode : Bool) (dom tm fm ls0 : ℕ) (f : ℕ → ℕ → List W → Bool) (g e n v1 v2 z : ℕ) (v : List W) (xs : List X) :
   zcm mode dom tm fm ls0 f g e n v1 v2 z v xs = zdt (pair (zd3 e n (midP mode dom tm fm ls0 f g e n v1 v2 z v xs))) xs := by
 unfold zcm zd3; cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma nodeO_eq (mode : Bool) (dom tm fm lb : ℕ) (f : ℕ → ℕ → List W → Bool) (g e n v1 v2 z : ℕ) (v : List W) (xs : List X) :
   nodeO mode dom tm fm lb f g e n v1 v2 z v xs = zcx (pairO lb (fun nl => zd3 e n (mid mode dom tm fm (f nl) g e n v1 v2 z v xs))) xs := by
 unfold nodeO zd3; cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma nodeOC_eq (mode : Bool) (dom tm fm lb H : ℕ) (f : ℕ → ℕ → List W → Bool) (g e n v1 v2 z : ℕ) (v : List W) (xs : List X) :
   zbx mode dom tm fm lb H f g e n v1 v2 z v xs = zcx (zdv lb H (fun nl => zd3 e n (mid mode dom tm fm (f nl) g e n v1 v2 z v xs))) xs := by
 unfold zbx zd3; cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma NK.sizeB {m tg k k' : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m tg (k' + 1) S) (hk : k' + 1 ≤ k)
   (hb : Bi R d a b S S1) (hl : Live R m tg k' S1) (hy : y = 0 ∨ (y = 1 ∧ n = k ∧ NK R m tg (k' + 1) S)) :
   S1.card ≤ k - y := by
 have hs := (hb.min hl hm.2).size
 rcases hy with rfl | ⟨rfl, h1, h2⟩
 · omega
 · have := h2 d a b S1 k' rfl hb hl; omega
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.tt
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma Live.rel {R' : ℕ → ℕ} {m tg k : ℕ} {S : Finset ℕ} (h : Live R m tg k S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m tg k S := by
 induction h with
 | stop => exact .stop
 | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
 obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
lemma Min.Z {m tg k : ℕ} {S : Finset ℕ} (h : Min R m tg k S) : Min Z0 m tg k S := ⟨h.1.toZ0, h.2⟩
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
 cases a <;> simp_all
lemma zb5 {ra rb : ℕ} {d : Bool} (ha1 : 1 ≤ ra) (ham : ra ≤ MAXR)
   (hb1 : 1 ≤ rb) (hbm : rb ≤ MAXR) (hne : ra ≠ rb) :
   gkey ra rb d ∈ allKeys := by
 have aux : ∀ {a b : ℕ} {d' : Bool}, 1 ≤ a → a < b → b ≤ MAXR → gkey a b d' ∈ allKeys := by
   intro a b d' ha hab hb
   unfold allKeys
   rw [List.mem_flatMap]
   refine ⟨a - 1, List.mem_range.2 (by omega), ?_⟩
   rw [List.mem_flatMap]
   refine ⟨b - 1, List.mem_range.2 (by omega), ?_⟩
   have hlt : a - 1 < b - 1 := by omega
   rw [ite_eq_left hlt, show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
   cases d' <;> simp
 rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
 · exact aux ha1 hlt hbm
 · rw [zbb]; exact aux hb1 hgt ham
set_option maxRecDepth 32000 in
lemma hb_FF : ∀ k ∈ allKeys, hb FF k = true := by decide +kernel
lemma zd7 {R : ℕ → ℕ} {m tg k0 : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ}
   (hbi : Bi Z0 d a b S S1)
   (hmW : ∀ q < k0 + 1, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
   ∀ q < k0, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S1 : Set ℕ))) := by
 intro q hq hs'
 refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
 rintro x ((hx | hx) | hx)
 · exact Or.inr (Or.inl (Or.inl hx))
 · have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
   rcases hx' with rfl | hx'; exacts [Or.inl rfl, Or.inr (Or.inl (Or.inr hx'))]
 · exact Or.inr (Or.inr hx)
section SoundSearch
variable {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} (Xctx : Ctx mode dom mz tm fm g P)
include Xctx
lemma bi_st {k k' z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
   (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min R mz tm (k' + 1) S) (hk : k' ≤ k)
   (hb : Bi R d' a.tt c.tt S S') (hl : Live R mz tm k' S') (ha : a ∈ v) (hc : c ∈ v)
   (hka : ka = decide (a.tt ∈ S')) (hkc : kc = decide (c.tt ∈ S'))
   (hsh : Shape (opW mode dom d' a c) a c v ka kc r) :
   StOk mode dom mz P tm k (z + (a.c &&& c.c) - (opW mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW mode dom d' a c).c) g) g = true := by
 obtain ⟨b, hb31, hcl, hz⟩ := hs.bud
 have hle := cnt_le Xctx hs.rep hs.wok hcl hm (by omega)
 have hab : a.tt ≠ c.tt := hb.1
 have hfr := hb.fresh hl hm.2
 have hfS : (opW mode dom d' a c).tt ∉ S := fun h => hfr (zbp _ _ (by simpa [opW] using h))
 have wa := hs.wok a ha; have wc := hs.wok c hc
 have wo : WOk P (opW mode dom d' a c) := opW_ok d' wa wc
 have hrep : Rep r S' := by
   refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
   obtain ⟨_, U, e1, e2, _⟩ := hb
   rw [e2, Finset.mem_insert]
   constructor
   · rintro (h | h)
     · exact Or.inl h
     · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
       · rintro rfl; rw [hka, e2]; simp [h]
       · rintro rfl; rw [hkc, e2]; simp [h]
   · rintro (h | ⟨h, f1, f2⟩)
     · exact Or.inl h
     · rw [e1] at h; simp only [Finset.mem_insert] at h
       rcases h with h | h | h
       · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
       · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
       · exact Or.inr h
 have hsub : ∀ w ∈ r, w.tt &&& mz = w.tt := fun w hw => by
   rcases hsh.mem hw with rfl | h
   · change op d' a.tt c.tt &&& mz = op d' a.tt c.tt
     rw [zbz, hs.sub a ha, hs.sub c hc]
   · exact hs.sub w h
 have haux : ∀ w ∈ r, w.aux = zai mode dom w.tt := fun w hw => by
   rcases hsh.mem hw with rfl | h
   · rfl
   · exact hs.aux w h
 have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
 let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
 have hcl' : Cl P tm k b' S' := by
   intro j hj q hq hsol
   have hl1 := hle j hj; have h2 := cnt_two ha hc hab j
   simp only [b'] at hq
   by_cases hkill : a.c.testBit (6 * j) = true ∨ c.c.testBit (6 * j) = true
   · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
     have : 1 ≤ max (fl a j) (fl c j) := by rcases hkill with h | h <;> simp [fl, h]
     have := zfa a j; have := zfa c j; omega
   · push Not at hkill
     refine hcl j hj (q + 1) ?_ (hb.im hsol)
     have e1 : fl a j = 0 := by simp [fl, hkill.1]
     have e2 : fl c j = 0 := by simp [fl, hkill.2]
     rw [e1, e2] at hq; simp at hq; omega
 have hmin := hb.min hl hm.2
 have hle' := cnt_le Xctx hrep hwok hcl' hmin hk
 have num : ∀ j < P.length, 1 ≤ 32 + b j - cnt v j + fl a j * fl c j ∧ fl (opW mode dom d' a c) j ≤ 1 ∧
     32 ≤ 32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j ∧
     32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j < 64 ∧
     32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 32 + b' j - cnt r j := by
   intro j hj
   have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hab j; have q4 := hb31 j hj
   have q5 := hsh.cnt j; have q6 := zfa a j; have q7 := zfa c j; have q8 := zfa (opW mode dom d' a c) j
   simp only [b'] at q2 ⊢
   generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW mode dom d' a c) j = fo at *
   interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
 have e1 : z + (a.c &&& c.c) - (opW mode dom d' a c).c = pk P.length (fun j => 32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j) := by
   rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
   intro j hj; have := num j hj; omega
 refine ⟨⟨hrep, hsub, haux, hwok, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
 · have := hb31 j hj; simp only [b']; omega
 · rw [e1]
   have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
     cases ka
     · exact (pk_zero P.length).symm
     · exact fl_pk wa
   have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
     cases kc
     · exact (pk_zero P.length).symm
     · exact fl_pk wc
   have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [zfa]
   have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [zfa]
   rw [ea, ec, pk_sub, pk_sub]
   · exact zbs fun j hj => (num j hj).2.2.2.2
   · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
   · intro j hj; have := num j hj; have := le1 j; omega
 · change ((z + (a.c &&& c.c) - (opW mode dom d' a c).c) &&& g == g) = true
   rw [beq_iff_eq, e1, Xctx.hg, zca (fun j hj => (num j hj).2.2.2.1)]
   intro j hj; exact (num j hj).2.2.1
lemma zah {f : ℕ → List W → Bool} {e n v1 v2 z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ} {ax cx : X} {d' : Bool}
   (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min R mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
   (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (hSe : S'.card ≤ e)
   (hk1 : n = e → n = k + 1 ∧ ∀ x ∈ S, za8 v1 v2 x = false → za4 tm fm S x)
   (hk2 : n + 1 = e → n + 1 = k + 1)
   (hb : Bi R d' ax.w.tt cx.w.tt S S') (hl : Live R mz tm k' S')
   (ha : ax.w ∈ v) (hc : cx.w ∈ v) (hax : XOk tm fm S ax) (hcx : XOk tm fm S cx)
   (hp : zd3 e n (mid mode dom tm fm f g e n v1 v2 z v xs) ax.w cx.w
     (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
     (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
     (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false) :
   ∃ z' r, f z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧ ∀ w ∈ r, w = opW mode dom d' ax.w cx.w ∨ w ∈ v := by
 subst hn
 set a := ax.w; set c := cx.w
 have hmin := hb.min hl hm.2
 have hfr := hb.fresh hl hm.2
 have hop_tt : (opW mode dom d' a c).tt = op d' a.tt c.tt := rfl
 have hosS : ∀ w ∈ v, w.tt ≠ (opW mode dom d' a c).tt := fun w hw e' => hfr (by
   rw [← hop_tt, ← e']; exact zbp _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
 have hSsub : ∀ x ∈ S, x &&& mz = x := fun x hx => by
   obtain ⟨w, hwv, rfl⟩ := hs.rep.mem.1 hx; exact hs.sub w hwv
 have hd0 : ¬ Dom tm fm 0 (opW mode dom d' a c).tt := fun hd =>
   hb.no_dom Xctx.htm Xctx.hfm hSsub hl hm.2 (by simp [C]) hd
 have hdm : ¬ Dom tm fm mz (opW mode dom d' a c).tt := fun hd =>
   hb.no_dom Xctx.htm Xctx.hfm hSsub hl hm.2 (by simp [C]) hd
 have hdv : ∀ w ∈ v, ¬ Dom tm fm w.tt (opW mode dom d' a c).tt := fun w hw hd =>
   hb.no_dom Xctx.htm Xctx.hfm hSsub hl hm.2 (zbp _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩)) hd
 obtain ⟨r0, hr0, hins⟩ := ins_spec (opW mode dom d' a c) v hosS
 obtain ⟨s1, s2, s3, s4⟩ := zej hosS hr0 hs.rep.1 ha hc hb.1
 set oa := bif d' then Nat.beq (Nat.land ax.y c.tt) 0 else Nat.beq (Nat.land ax.x c.tt) ax.x
 set oc := bif d' then Nat.beq (Nat.land cx.y a.tt) 0 else Nat.beq (Nat.land cx.x a.tt) cx.x
 have fa : a.tt ∉ S' → oa = true := fun h => by
   cases d'
   · exact zdi Xctx.htm Xctx.hfm hax hb hl h
   · exact ze0 Xctx.htm Xctx.hfm hax hb hl h
 have fc : c.tt ∉ S' → oc = true := fun h => by
   cases d'
   · exact zdi Xctx.htm Xctx.hfm hcx hb.symm hl h
   · exact ze0 Xctx.htm Xctx.hfm hcx hb.symm hl h
 have hput : ∀ h, put mode dom tm fm (opW mode dom d' a c).tt (opW mode dom d' a c).a (opW mode dom d' a c).b v h = h r0 := fun h => by
   rw [put_eq Xctx.htm hd0 hdm hdv, hins]
 have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.tt ∈ S') → kc = decide (c.tt ∈ S') → Shape (opW mode dom d' a c) a c v ka kc r →
     r.length = S'.card ∧ StOk mode dom mz P tm k (z + (a.c &&& c.c) - (opW mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
     ∀ w ∈ r, w = opW mode dom d' a c ∨ w ∈ v := by
   intro ka kc r h1 h2 h3
   have := (bi_st Xctx hs hm hk hb hl ha hc h1 h2 h3).1
   exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
 have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW mode dom d' a c).c) g) g = true := by
   by_cases q1 : a.tt ∈ S' <;> by_cases q2 : c.tt ∈ S'
   · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
   · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
   · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
   · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
 have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) →
     StOk mode dom mz P tm k z' r S' → (∀ w ∈ r, w = opW mode dom d' a c ∨ w ∈ v) →
     child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧ ∀ w ∈ r, w = opW mode dom d' a c ∨ w ∈ v :=
   fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, zfd Xctx h1 h2 hmin hk h4, h2, h3⟩
 have hndX : (xs.map (fun u => u.w.tt)).Nodup := by
   have : xs.map (fun u => u.w.tt) = v.map W.tt := by rw [← hmap, List.map_map]; rfl
   rw [this]; exact hs.rep.1
 have hxsS : ∀ u ∈ xs, u.w.tt ∈ S ∧ XOk tm fm S u := fun u hu =>
   ⟨hs.rep.mem.2 ⟨u.w, hmap ▸ List.mem_map_of_mem hu, rfl⟩, hxok u hu⟩
 by_cases q1 : a.tt ∈ S' <;> by_cases q2 : c.tt ∈ S'
 · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
   have hlen := s4.len; simp at hlen
   have hmid := zcn (zbu hp (fun h => by omega) (fun h => by omega)) hguard
   have hne2 : v.length + 1 = e → zab a.tt c.tt xs [] = true := by
     intro heq
     cases hne : zab a.tt c.tt xs [] with
     | true => rfl
     | false =>
       exfalso
       have hav := zcq xs [] hndX (by simp) hxsS (by simp) hne
       have hlenk := hk2 heq
       have hcardS : S.card = k' := by have := hs.rep.card; have := hmin.size; omega
       exact kb_avoid2 Xctx.htm Xctx.hfm hm hb hl hcardS q1 q2 hav
   exact fin hput c3 c4 ((zc3 hmid).2.2.2 (by omega) hne2)
 · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
   have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
   have hmid := zcn (zbu hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
   have hvca : v.length = e → za8 v1 v2 a.tt = true := by
     intro heq
     cases hvc : za8 v1 v2 a.tt with
     | true => rfl
     | false =>
       exfalso
       obtain ⟨hlenk, havF⟩ := hk1 heq
       have hav := havF a.tt (hs.rep.mem.2 ⟨a, ha, rfl⟩) hvc
       have hcardS : S.card = k' + 1 := by have := hs.rep.card; have := hmin.size; omega
       exact kb_avoid Xctx.htm Xctx.hfm hm hb hl hcardS q1 q2 hav
   exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((zc3 hmid).2.1 (fc q2) (by omega) hvca)
 · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
   have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
   have hmid := zcn (zbu hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
   have hvcc : v.length = e → za8 v1 v2 c.tt = true := by
     intro heq
     cases hvc : za8 v1 v2 c.tt with
     | true => rfl
     | false =>
       exfalso
       obtain ⟨hlenk, havF⟩ := hk1 heq
       have hav := havF c.tt (hs.rep.mem.2 ⟨c, hc, rfl⟩) hvc
       have hcardS : S.card = k' + 1 := by have := hs.rep.card; have := hmin.size; omega
       exact kb_avoid Xctx.htm Xctx.hfm hm hb.symm hl hcardS q2 q1 hav
   exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((zc3 hmid).2.2.1 (fa q1) (by omega) hvcc)
 · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
   have hlen := s1.len; simp only [Bool.cond_false] at hlen
   have hmid := zcn (zbu hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
   exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((zc3 hmid).1 (fa q1) (fc q2))
lemma nodeP_bi {R : ℕ → ℕ} {ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {e n v1 v2 z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ}
   {x y : ℕ} {d' : Bool}
   (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
   (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (hSe : S'.card ≤ e)
   (hk1 : n = e → n = k + 1 ∧ ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u)
   (hk2 : n + 1 = e → n + 1 = k + 1)
   (hbi : Bi R d' x y S S') (hl : Live Z0 mz tm k' S')
   (hcod : Cod R v) (hpor : ls0 = 0 ∨ x = ls0 ∨ y = ls0 ∨ ls0 < op d' x y)
   (hp : zcm mode dom tm fm ls0 f g e n v1 v2 z v xs = false) :
   ∃ z' r, f (op d' x y) z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧ ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
 rw [nodeP_eq] at hp
 obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
 obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
 obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
 have hbi0 : Bi Z0 d' ax.w.tt cx.w.tt S S' := hbi.rel fun _ _ _ _ => al0 _ _ _
 have hr0 : ax.w.r = 0 ∨ cx.w.r = 0 := by
   obtain ⟨_, _, _, _, hal⟩ := hbi
   rcases hal with h1 | h1
   · rcases hcod ax.w ha with h2 | h2; exact Or.inl h2; exact Or.inl (h2.trans h1)
   · rcases hcod cx.w hc with h2 | h2; exact Or.inr h2; exact Or.inr (h2.trans h1)
 have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
 rcases zel hp haxm hcxm hne hr0 with h | h
 · have h1 := zdw (zdu h d' mode dom) hpor
   obtain ⟨z', r, hf, hst, hmem⟩ := zah Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi0 hl ha hc (hxok ax haxm) (hxok cx hcxm) h1
   exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; rfl, by rw [e']; rfl⟩) id⟩
 · have hpor' : ls0 = 0 ∨ cx.w.tt = ls0 ∨ ax.w.tt = ls0 ∨ ls0 < op d' cx.w.tt ax.w.tt := by
     rw [zb9]; rcases hpor with h1 | h1 | h1 | h1; exacts [Or.inl h1, Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inr h1))]
   have h1 := zdw (zdu h d' mode dom) hpor'
   obtain ⟨z', r, hf, hst, hmem⟩ := zah Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi0.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) h1
   change f (op d' cx.w.tt ax.w.tt) z' r = false at hf
   rw [zb9] at hf
   exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; exact zb9 d' cx.w.tt ax.w.tt, by rw [e']; rfl⟩) id⟩
lemma nodeO_bi {R : ℕ → ℕ} {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {e n v1 v2 z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ}
   {x y : ℕ} {d' : Bool}
   (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
   (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (hSe : S'.card ≤ e)
   (hk1 : n = e → n = k + 1 ∧ ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u)
   (hk2 : n + 1 = e → n + 1 = k + 1)
   (hbi : Bi Z0 d' x y S S') (hl : Live Z0 mz tm k' S')
   (hcod : ∀ w ∈ v, w.r = R w.tt) (hxR : R x ≠ 0) (hyR : R y ≠ 0) (hlb : lb ≤ gkey (R x) (R y) d')
   (hp : nodeO mode dom tm fm lb f g e n v1 v2 z v xs = false) :
   ∃ z' r, f (gkey (R x) (R y) d' + 1) z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧
     ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
 rw [nodeO_eq] at hp
 obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
 obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
 obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
 have har : ax.w.r ≠ 0 := by rw [hcod ax.w ha]; exact hxR
 have hcr : cx.w.r ≠ 0 := by rw [hcod cx.w hc]; exact hyR
 have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
 have hlb' : lb ≤ gkey ax.w.r cx.w.r d' := by rw [hcod ax.w ha, hcod cx.w hc]; exact hlb
 rcases zdd hp (zdx haxm har) (zdx hcxm hcr) hne with h | h
 · obtain ⟨z', r, hf, hst, hmem⟩ := zah Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (zde h d' mode dom hlb')
   rw [hcod ax.w ha, hcod cx.w hc] at hf
   exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; rfl, by rw [e']; rfl⟩) id⟩
 · have hlb2 : lb ≤ gkey cx.w.r ax.w.r d' := by rw [zbb]; exact hlb'
   obtain ⟨z', r, hf, hst, hmem⟩ := zah Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (zde h d' mode dom hlb2)
   rw [zbb, hcod ax.w ha, hcod cx.w hc] at hf
   exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; exact zb9 d' cx.w.tt ax.w.tt, by rw [e']; rfl⟩) id⟩
lemma zdg {R : ℕ → ℕ} {lb H : ℕ} {f : ℕ → ℕ → List W → Bool} {e n v1 v2 z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ}
   {x y : ℕ} {d' : Bool}
   (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
   (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
   (hSe : S'.card ≤ e)
   (hk1 : n = e → n = k + 1 ∧ ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u)
   (hk2 : n + 1 = e → n + 1 = k + 1)
   (hbi : Bi Z0 d' x y S S') (hl : Live Z0 mz tm k' S')
   (hcod : ∀ w ∈ v, w.r = R w.tt) (hxR : R x ≠ 0) (hyR : R y ≠ 0)
   (hlb : lb ≤ gkey (R x) (R y) d') (hhb : hb H (gkey (R x) (R y) d') = true)
   (hp : zbx mode dom tm fm lb H f g e n v1 v2 z v xs = false) :
   ∃ z' r, f (gkey (R x) (R y) d' + 1) z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧
     ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
 rw [nodeOC_eq] at hp
 obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
 obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
 obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
 have har : ax.w.r ≠ 0 := by rw [hcod ax.w ha]; exact hxR
 have hcr : cx.w.r ≠ 0 := by rw [hcod cx.w hc]; exact hyR
 have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
 have hlb' : lb ≤ gkey ax.w.r cx.w.r d' := by rw [hcod ax.w ha, hcod cx.w hc]; exact hlb
 have hhb' : hb H (gkey ax.w.r cx.w.r d') = true := by rw [hcod ax.w ha, hcod cx.w hc]; exact hhb
 rcases zdd hp (zdx haxm har) (zdx hcxm hcr) hne with h | h
 · obtain ⟨z', r, hf, hst, hmem⟩ := zah Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (zcy h d' mode dom hlb' hhb')
   rw [hcod ax.w ha, hcod cx.w hc] at hf
   exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; rfl, by rw [e']; rfl⟩) id⟩
 · have hlb2 : lb ≤ gkey cx.w.r ax.w.r d' := by rw [zbb]; exact hlb'
   have hhb2 : hb H (gkey cx.w.r ax.w.r d') = true := by rw [zbb]; exact hhb'
   obtain ⟨z', r, hf, hst, hmem⟩ := zah Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (zcy h d' mode dom hlb2 hhb2)
   rw [zbb, hcod ax.w ha, hcod cx.w hc] at hf
   exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; exact zb9 d' cx.w.tt ax.w.tt, by rw [e']; rfl⟩) id⟩
theorem look_sound : ∀ (fuel : ℕ) (R : ℕ → ℕ) (k ls0 z : ℕ) (v : List W) (S : Finset ℕ),
   look mode dom tm fm g (bif mode then za0 fm else za0 tm) fuel k ls0 z v = false →
   StOk mode dom mz P tm k z v S → Cod R v →
   ∀ k' ≤ k, Canon mz tm R ls0 k' S → (∀ q < k', ¬ Sol Z0 mz tm q (C mz S)) → False := by
 intro fuel
 induction fuel with
 | zero => intro R k ls0 z v S h; simp [look] at h
 | succ fuel ih =>
   intro R k ls0 z v S h hs hcod k' hk hc hmin
   change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
     (zan mode dom (bif mode then za0 fm else za0 tm) v fun xs =>
       zcp mode (bif mode then za0 fm else za0 tm) (Nat.succ k) n xs fun y v1 v2 =>
         st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
           zcm mode dom tm fm ls0 (look mode dom tm fm g (bif mode then za0 fm else za0 tm) fuel k1) g e n v1 v2 z v xs)
     true (Nat.ble n 1)) = false at h
   rw [zaf, zdh, bR] at h
   cases h0 : Nat.ble v.length 1 with
   | true => rw [h0] at h; simp at h
   | false =>
     rw [h0, Bool.cond_false] at h
     have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
     have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
       hc.live.cov htf.1 (za5 Xctx.htm (Xctx.hfm ▸ htf.2))
     have haux' : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt := fun w hw =>
       Xctx.hdom ▸ hs.aux w hw
     rw [Xctx.hdom] at h
     obtain ⟨xs, hxs, hmap, hxok⟩ := zas Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
     rw [hxs] at h
     obtain ⟨y, v1, v2, hFy, hyk, hvc⟩ := zb7 Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok ⟨hc.live, hmin⟩ hk
     have hy := (hFy _).symm.trans h
     simp only [zaf] at hy
     cases hc with
     | stop hcard1 _ =>
       have := hs.rep.card; omega
     | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
       obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
       have hbi0 : Bi Z0 d a b S S1 := hbi.rel fun _ _ _ _ => al0 _ _ _
       have hSe := NK.sizeB hs.rep.card ⟨hbi0.live hc1.live, hmin⟩ hk hbi0 hc1.live hyk
       have hk1 : v.length = k + 1 - y → v.length = k + 1 ∧ ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u := fun heq => by
         rcases hyk with rfl | ⟨rfl, hvk, _⟩
         · exact ⟨by omega, hvc (by omega) rfl⟩
         · omega
       have hk2 : v.length + 1 = k + 1 - y → v.length + 1 = k + 1 := fun heq => by
         rcases hyk with rfl | ⟨rfl, hvk, _⟩ <;> omega
       rw [← Xctx.hdom] at hy
       obtain ⟨z', r, hf, hst, hmem⟩ := nodeP_bi Xctx hs ⟨hbi0.live hc1.live, hmin⟩ (by omega) rfl hmap hxok hSe hk1 hk2 hbi hc1.live hcod hpor hy
       have hcod' : Cod R r := fun w hw => (hmem w hw).elim (fun e => Or.inl e.2) (hcod w)
       exact ih R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin).2
lemma zb4 {R : ℕ → ℕ} {K k z y v1 v2 : ℕ} {v : List W} {xs : List X} {S : Finset ℕ}
   (hs : StOk mode dom mz P tm k z v S) (hcod : ∀ w ∈ v, w.r = R w.tt) (hlen : 2 ≤ v.length)
   (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
   {k' : ℕ} (hk : k' ≤ k) (hkK : k' ≤ K) (hlR : Live R mz tm k' S)
   (hmW : ∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ))))
   (hy : y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK Z0 mz tm k' S))
   (hvc : v.length = k → y = 0 → ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u)
   (hnp : zcm mode dom tm fm 0 (look mode dom tm fm g (bif mode then za0 fm else za0 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs = false) : False := by
 have hmin2 : ∀ q < k', ¬ Sol Z0 mz tm q (C mz S) := fun q hq hs' => hmW q hq (hs'.mono le_rfl (zd2 Set.subset_union_right))
 have hcanon := zen k' R 0 S ⟨hlR, hmin2⟩ (ok_ls0 R mz tm k' S)
 cases hcanon with
 | stop hcard1 _ =>
   have := hs.rep.card; omega
 | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
   obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
   have hbi0 : Bi Z0 d a b S S1 := hbi.rel fun _ _ _ _ => al0 _ _ _
   have hSe := NK.sizeB hs.rep.card ⟨hbi0.live hc1.live, hmin2⟩ hk hbi0 hc1.live hy
   have hk1 : v.length = k + 1 - y → v.length = k + 1 ∧ ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u := fun heq => by
     rcases hy with rfl | ⟨rfl, hvk, _⟩
     · exact ⟨by omega, hvc (by omega) rfl⟩
     · omega
   have hk2 : v.length + 1 = k + 1 - y → v.length + 1 = k + 1 := fun heq => by
     rcases hy with rfl | ⟨rfl, hvk, _⟩ <;> omega
   obtain ⟨z', r, hf, hst, hmem⟩ := nodeP_bi Xctx hs ⟨hbi0.live hc1.live, hmin2⟩ (by omega) rfl hmap hxok hSe hk1 hk2 hbi hc1.live (fun w hw => Or.inr (hcod w hw)) hpor hnp
   have hcod' : Cod R r := fun w hw => (hmem w hw).elim (fun e => Or.inl e.2) (fun h => Or.inr (hcod w h))
   exact look_sound Xctx K R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin2).2
theorem zcc {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 15) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
   ∀ (fuel k lb z : ℕ) (v : List W) (S : Finset ℕ),
   zdn mode dom tm fm g K (bif mode then za0 fm else za0 tm) fuel k lb z v = false →
   StOk mode dom mz P tm k z v S → (∀ w ∈ v, w.r = R w.tt) →
   ∀ k' ≤ k, k' ≤ K → LiveL R lb mz tm k' S →
   (∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
 intro fuel
 induction fuel with
 | zero => intro k lb z v S h; simp [zdn] at h
 | succ fuel ih =>
   intro k lb z v S h hs hcod k' hk hkK hl hmW
   change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
     (zan mode dom (bif mode then za0 fm else za0 tm) v fun xs =>
       zcp mode (bif mode then za0 fm else za0 tm) (Nat.succ k) n xs fun y v1 v2 =>
         st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
           Bool.rec (motive := fun _ => Bool)
             (zcm mode dom tm fm 0 (look mode dom tm fm g (bif mode then za0 fm else za0 tm) K k1) g e n v1 v2 z v xs)
             true
             (nodeO mode dom tm fm lb (zdn mode dom tm fm g K (bif mode then za0 fm else za0 tm) fuel k1) g e n v1 v2 z v xs))
     true (Nat.ble n 1)) = false at h
   rw [zaf, zdh, bR] at h
   cases h0 : Nat.ble v.length 1 with
   | true => rw [h0] at h; simp at h
   | false =>
     rw [h0, Bool.cond_false] at h
     have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
     have hmin : Min Z0 mz tm k' S := ⟨hl.toZ0, fun q hq hs' => hmW q hq (hs'.mono le_rfl (zd2 Set.subset_union_right))⟩
     have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
       hl.toZ0.cov htf.1 (za5 Xctx.htm (Xctx.hfm ▸ htf.2))
     have haux' : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt := fun w hw =>
       Xctx.hdom ▸ hs.aux w hw
     rw [Xctx.hdom] at h
     obtain ⟨xs, hxs, hmap, hxok⟩ := zas Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
     rw [hxs] at h
     obtain ⟨y, v1, v2, hFy, hyk, hvc⟩ := zb7 Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
     have hy := (hFy _).symm.trans h
     simp only [zaf] at hy
     obtain ⟨hyO, hyP⟩ := or_false' hy
     rw [← Xctx.hdom] at hyO hyP
     rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hbi, hl1⟩
     · exact zb4 Xctx hs hcod hlen hmap hxok hk hkK hlR hmW hyk hvc hyP
     · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
       have hSe := NK.sizeB hs.rep.card hmin hk hbi hl1.toZ0 hyk
       have hk1 : v.length = k + 1 - y → v.length = k + 1 ∧ ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u := fun heq => by
         rcases hyk with rfl | ⟨rfl, hvk, _⟩
         · exact ⟨by omega, hvc (by omega) rfl⟩
         · omega
       have hk2 : v.length + 1 = k + 1 - y → v.length + 1 = k + 1 := fun heq => by
         rcases hyk with rfl | ⟨rfl, hvk, _⟩ <;> omega
       obtain ⟨z', r, hf, hst, hmem⟩ := nodeO_bi Xctx hs hmin (by omega) rfl hmap hxok hSe hk1 hk2 hbi hl1.toZ0 hcod ha hb' hlb hyO
       have hfr : R (op d a b) = 0 := by
         by_contra hne
         refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
         have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
         rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
       have hcod' : ∀ w ∈ r, w.r = R w.tt := fun w hw => by
         rcases hmem w hw with ⟨e1, e2⟩ | h'
         · rw [e1, e2, hfr]
         · exact hcod w h'
       exact ih k (gkey (R a) (R b) d + 1) z' r S1 hf hst hcod' k0 (by omega) (by omega) hl1 (zd7 hbi hmW)
lemma zcs {K H3 ph3 k lb z : ℕ} {v : List W} {S : Finset ℕ} {k' : ℕ}
   (htc : topC3 mode dom tm fm g K H3 ph3 (bif mode then za0 fm else za0 tm) k lb z v = false)
   (hs : StOk mode dom mz P tm k z v S) (hk : k' ≤ k) (hmin : Min Z0 mz tm k' S) :
   ∃ xs y v1 v2, 2 ≤ v.length ∧ xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧
     (y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK Z0 mz tm k' S)) ∧
     (v.length = k → y = 0 → ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u) ∧
     zbx mode dom tm fm lb H3 (zdn mode dom tm fm g K (bif mode then za0 fm else za0 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs = false ∧
     (Nat.beq ph3 1 = true → zcm mode dom tm fm 0 (look mode dom tm fm g (bif mode then za0 fm else za0 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs = false) := by
 change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
   (zan mode dom (bif mode then za0 fm else za0 tm) v fun xs =>
     zcp mode (bif mode then za0 fm else za0 tm) (Nat.succ k) n xs fun y v1 v2 =>
       st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
         Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false
             (zcm mode dom tm fm 0 (look mode dom tm fm g (bif mode then za0 fm else za0 tm) K k1) g e n v1 v2 z v xs)
             (Nat.beq ph3 1))
           true
           (zbx mode dom tm fm lb H3 (zdn mode dom tm fm g K (bif mode then za0 fm else za0 tm) K k1) g e n v1 v2 z v xs))
   true (Nat.ble n 1)) = false at htc
 rw [zaf, zdh, bR] at htc
 cases h0 : Nat.ble v.length 1 with
 | true => rw [h0] at htc; simp at htc
 | false =>
   rw [h0, Bool.cond_false] at htc
   have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
   have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
     hmin.1.cov htf.1 (za5 Xctx.htm (Xctx.hfm ▸ htf.2))
   have haux' : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt := fun w hw =>
     Xctx.hdom ▸ hs.aux w hw
   rw [Xctx.hdom] at htc
   obtain ⟨xs, hxs, hmap, hxok⟩ := zas Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
   rw [hxs] at htc
   obtain ⟨y, v1, v2, hFy, hyk, hvc⟩ := zb7 Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
   have hy := (hFy _).symm.trans htc
   simp only [zaf] at hy
   obtain ⟨h1, h2⟩ := or_false' hy
   rw [← Xctx.hdom] at h1 h2
   refine ⟨xs, y, v1, v2, hlen, hmap, hxok, hyk, hvc, h1, fun hph => ?_⟩
   rw [bR, hph, Bool.cond_true] at h2; exact h2
lemma zct {K H2 ph2 H3 ph3 k lb z : ℕ} {v : List W} {S : Finset ℕ} {k' : ℕ}
   (htc : topC2 mode dom tm fm g K H2 ph2 H3 ph3 (bif mode then za0 fm else za0 tm) k lb z v = false)
   (hs : StOk mode dom mz P tm k z v S) (hk : k' ≤ k) (hmin : Min Z0 mz tm k' S) :
   ∃ xs y v1 v2, 2 ≤ v.length ∧ xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧
     (y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK Z0 mz tm k' S)) ∧
     (v.length = k → y = 0 → ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u) ∧
     zbx mode dom tm fm lb H2
       (Bool.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
         (topC3 mode dom tm fm g K H3 ph3 (bif mode then za0 fm else za0 tm) (k - 1))
         (zdn mode dom tm fm g K (bif mode then za0 fm else za0 tm) K (k - 1))
         (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1)))
       g (k - y) v.length v1 v2 z v xs = false ∧
     (Nat.beq ph2 1 = true → zcm mode dom tm fm 0 (look mode dom tm fm g (bif mode then za0 fm else za0 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs = false) := by
 change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
   (zan mode dom (bif mode then za0 fm else za0 tm) v fun xs =>
     zcp mode (bif mode then za0 fm else za0 tm) (Nat.succ k) n xs fun y v1 v2 =>
       st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
         Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false
             (zcm mode dom tm fm 0 (look mode dom tm fm g (bif mode then za0 fm else za0 tm) K k1) g e n v1 v2 z v xs)
             (Nat.beq ph2 1))
           true
           (zbx mode dom tm fm lb H2
             (Bool.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
               (topC3 mode dom tm fm g K H3 ph3 (bif mode then za0 fm else za0 tm) k1)
               (zdn mode dom tm fm g K (bif mode then za0 fm else za0 tm) K k1)
               (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1)))
             g e n v1 v2 z v xs))
   true (Nat.ble n 1)) = false at htc
 rw [zaf, zdh, bR] at htc
 cases h0 : Nat.ble v.length 1 with
 | true => rw [h0] at htc; simp at htc
 | false =>
   rw [h0, Bool.cond_false] at htc
   have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
   have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
     hmin.1.cov htf.1 (za5 Xctx.htm (Xctx.hfm ▸ htf.2))
   have haux' : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt := fun w hw =>
     Xctx.hdom ▸ hs.aux w hw
   rw [Xctx.hdom] at htc
   obtain ⟨xs, hxs, hmap, hxok⟩ := zas Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
   rw [hxs] at htc
   obtain ⟨y, v1, v2, hFy, hyk, hvc⟩ := zb7 Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
   have hy := (hFy _).symm.trans htc
   simp only [zaf] at hy
   obtain ⟨h1, h2⟩ := or_false' hy
   rw [← Xctx.hdom] at h1 h2
   refine ⟨xs, y, v1, v2, hlen, hmap, hxok, hyk, hvc, h1, fun hph => ?_⟩
   rw [bR, hph, Bool.cond_true] at h2; exact h2
end SoundSearch
lemma zbr (L : List ℕ) (m s k : ℕ) : zak L m s k = 0 ∨ (k ≤ zak L m s k ∧ zak L m s k < k + L.length) := by
 induction L generalizing k with
 | nil => simp [zak]
 | cons w ws ih =>
   unfold zak
   cases Nat.beq (Nat.land w m) s
   · simp only [Bool.cond_false, List.length_cons]
     rcases ih (k + 1) with h | ⟨h1, h2⟩
     · exact Or.inl h
     · exact Or.inr ⟨by omega, by omega⟩
   · simp only [Bool.cond_true, List.length_cons]; exact Or.inr ⟨le_rfl, by omega⟩
lemma zf1 (L : List ℕ) (m : ℕ) : ∀ {s s' k : ℕ}, 1 ≤ k → zak L m s k ≠ 0 → zak L m s k = zak L m s' k → s = s' := by
 induction L with
 | nil => intro s s' k _ h1; simp [zak] at h1
 | cons w ws ih =>
   intro s s' k hk h1 he
   unfold zak at h1 he
   cases c1 : Nat.beq (Nat.land w m) s <;> cases c2 : Nat.beq (Nat.land w m) s' <;> simp only [c1, c2, Bool.cond_true, Bool.cond_false] at h1 he
   · exact ih (by omega) h1 he
   · rcases zbr ws m s (k + 1) with h0 | ⟨hb, _⟩
     · exact absurd h0 h1
     · omega
   · rcases zbr ws m s' (k + 1) with h0 | ⟨hb, _⟩
     · rw [he] at h1; exact absurd h0 h1
     · omega
   · exact (Nat.eq_of_beq_eq_true c1).symm.trans (Nat.eq_of_beq_eq_true c2)
lemma zez (L : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, 1 ≤ k → (∃ w ∈ L, w &&& m = s) → zak L m s k ≠ 0 := by
 induction L with
 | nil => rintro k _ ⟨w, hw, _⟩; simp at hw
 | cons w ws ih =>
   intro k hk ⟨w', hw', he⟩
   unfold zak
   cases c1 : Nat.beq (Nat.land w m) s
   · simp only [Bool.cond_false]
     refine ih (by omega) ⟨w', ?_, he⟩
     simp only [List.mem_cons] at hw'
     rcases hw' with rfl | hw'
     · rw [nl, he, Nat.beq_refl] at c1; simp at c1
     · exact hw'
   · simp only [Bool.cond_true]; omega
lemma zf0 (L : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, zak L m s k ≠ 0 → ∃ w ∈ L, w &&& m = s := by
 induction L with
 | nil => intro k h; simp [zak] at h
 | cons w ws ih =>
   intro k h
   unfold zak at h
   cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
   · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
   · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩
lemma rankP_len : rankP.length = MAXR := by decide
lemma zdc : ∀ x, x ∈ rankP ↔ x ∈ rawP := by
 have h1 : ∀ x ∈ rankP, x ∈ rawP := by decide
 have h2 : ∀ x ∈ rawP, x ∈ rankP := by decide
 exact fun x => ⟨h1 x, h2 x⟩
lemma ze6 (m s : ℕ) : rIdx m s ≤ MAXR := by
 rcases zbr rankP m s 1 with h | ⟨_, h⟩
 · change rIdx m s = 0 at h; omega
 · have hlen : rankP.length = MAXR := rankP_len
   change rIdx m s < 1 + rankP.length at h; omega
lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
 zf1 rankP m (by omega) hx he
lemma zck (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s := by
 constructor
 · intro h; obtain ⟨w, hw, e⟩ := zf0 rankP m s h; exact ⟨w, (zdc w).1 hw, e⟩
 · rintro ⟨w, hw, e⟩; exact zez rankP m s (by omega) ⟨w, (zdc w).2 hw, e⟩
lemma mkW_ok (mode : Bool) (dom : ℕ) (P : List ℕ) (mz s : ℕ) : WOk P (mkW mode dom P mz s) := by
 have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
   intro f d hd; simp only [List.mem_map] at hd; obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
 have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (6 * j) = true → f (P.getD j 0) = true := by
   intro f j hj h
   have h := ((pL_bit (h01 f) _).1 h).2.2
   rw [show 6 * j / 6 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
   simp at h ⊢; cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
 refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
 · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
 · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
 · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
 · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
lemma addS_cons (o w : W) (t : List W) :
   addS o (w :: t) = bif Nat.ble w.tt o.tt then (bif Nat.beq o.tt w.tt then w :: t else o :: w :: t) else w :: addS o t := by
 change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt) = _
 cases Nat.ble w.tt o.tt <;> cases Nat.beq o.tt w.tt <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.tt < a.tt)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
   (∃ w ∈ addS o v, w.tt = o.tt) ∧ ∀ w ∈ v, w ∈ addS o v := by
 induction v with
 | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
 | cons x t ih =>
   have hp := List.pairwise_cons.1 hv
   obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
   rw [addS_cons]
   cases h1 : Nat.ble x.tt o.tt with
   | true =>
     have hle := Nat.le_of_ble_eq_true h1
     cases h2 : Nat.beq o.tt x.tt with
     | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
     | false =>
       have hne : o.tt ≠ x.tt := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
       refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
       simp only [List.mem_cons] at hw; rcases hw with rfl | hw
       · omega
       · have := hp.1 w hw; omega
   | false =>
     have hlt : o.tt < x.tt := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
     refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
     · rcases i2 w hw with rfl | h
       · exact hlt
       · exact hp.1 w h
     · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
       rcases hw with rfl | hw
       · simp
       · rcases i2 w hw with h | h <;> simp [h]
     · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
     · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
       rcases hw with rfl | hw
       · simp
       · exact Or.inr (i4 w hw)
lemma avl_spec (mode : Bool) (dom : ℕ) (P : List ℕ) (m : ℕ) (L : List ℕ) :
   Srt (avl mode dom P m L) ∧ (∀ w ∈ avl mode dom P m L, ∃ x ∈ L, w = mkW mode dom P m (x &&& m)) ∧
   ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl mode dom P m L, w.tt = x &&& m := by
 induction L with
 | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
 | cons y L ih =>
   obtain ⟨i1, i2, i3⟩ := ih
   have e : avl mode dom P m (y :: L) =
       bif Nat.beq (Nat.land y m) 0 then avl mode dom P m L
       else bif Nat.beq (Nat.land y m) m then avl mode dom P m L
       else addS (mkW mode dom P m (Nat.land y m)) (avl mode dom P m L) := by
     change Bool.rec (motive := fun _ => List W)
       (Bool.rec (motive := fun _ => List W) (addS (mkW mode dom P m (Nat.land y m)) (avl mode dom P m L)) (avl mode dom P m L) (Nat.beq (Nat.land y m) m))
       (avl mode dom P m L) (Nat.beq (Nat.land y m) 0) = _
     cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
   have old : ∀ w ∈ avl mode dom P m L, ∃ x ∈ y :: L, w = mkW mode dom P m (x &&& m) := fun w hw => by
     obtain ⟨x, hx, e'⟩ := i2 w hw; exact ⟨x, by simp [hx], e'⟩
   rw [e]
   cases h1 : Nat.beq (Nat.land y m) 0 with
   | true =>
     refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
     simp only [List.mem_cons] at hx; rcases hx with rfl | hx
     · exact absurd (Nat.eq_of_beq_eq_true h1) h2
     · exact i3 x hx h2 h3
   | false =>
     cases h1' : Nat.beq (Nat.land y m) m with
     | true =>
       refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
       simp only [List.mem_cons] at hx; rcases hx with rfl | hx
       · exact absurd (Nat.eq_of_beq_eq_true h1') h3
       · exact i3 x hx h2 h3
     | false =>
       obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW mode dom P m (Nat.land y m)) i1
       refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
       · rcases j2 w hw with rfl | h
         · exact ⟨y, by simp, rfl⟩
         · exact old w h
       · simp only [List.mem_cons] at hx; rcases hx with rfl | hx
         · exact j3
         · obtain ⟨w, hw, e'⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e'⟩
lemma zes {L : List ℕ} {mz tm : ℕ} (h : zc8 L mz tm = false) : ∀ w ∈ L, w &&& mz ≠ tm := by
 induction L with
 | nil => simp
 | cons a t ih =>
   change (Bool.rec (motive := fun _ => Bool) (zc8 t mz tm) true (Nat.beq (Nat.land a mz) tm)) = false at h
   rw [bR] at h
   intro w hw
   rcases List.mem_cons.1 hw with rfl | hw
   · intro he; rw [nl, he, Nat.beq_refl] at h; simp at h
   · refine ih ?_ w hw
     revert h; cases Nat.beq (Nat.land a mz) tm <;> simp
lemma zff {L : List ℕ} {mz tm : ℕ} (h : zc8 L mz tm = true) : ∃ w ∈ L, w &&& mz = tm := by
 induction L with
 | nil => simp [zc8] at h
 | cons a t ih =>
   change (Bool.rec (motive := fun _ => Bool) (zc8 t mz tm) true (Nat.beq (Nat.land a mz) tm)) = true at h
   rw [bR] at h
   cases ha : Nat.beq (Nat.land a mz) tm
   · rw [ha, Bool.cond_false] at h; obtain ⟨w, hw, he⟩ := ih h; exact ⟨w, by simp [hw], he⟩
   · exact ⟨a, by simp, Nat.eq_of_beq_eq_true ha⟩
def WZ (m : ℕ) : Set ℕ := (fun w => w &&& m) '' {w | w ∈ rawP}
def Imp (m L : ℕ) : Prop :=
 T &&& m ≠ 0 ∧ T &&& m ≠ m ∧ ∀ q < L, ¬ Sol Z0 m (T &&& m) q (C m (WZ m))
lemma Sol.project {m n tg q : ℕ} {S : Set ℕ} (hnm : n &&& m = n) (h : Sol Z0 m tg q (C m S)) :
   Sol Z0 n (tg &&& n) q (C n ((fun x => x &&& n) '' S)) := by
 have sub_C_img : ∀ {A : Set ℕ} {x : ℕ}, x ∈ C m A → x &&& n ∈ C n ((fun y => y &&& n) '' A) := by
   intro A x hx
   rcases hx with hx | (rfl | rfl)
   · exact Or.inl ⟨x, hx, rfl⟩
   · simp [C]
   · rw [Nat.and_comm, hnm]; simp [C]
 have aux : ∀ {q : ℕ} {U : Set ℕ}, Sol Z0 m tg q U → Sol Z0 n (tg &&& n) q ((fun x => x &&& n) '' U) := by
   intro q U hs
   induction hs with
   | done h => exact .done ⟨tg, h, rfl⟩
   | @bi q U d a b ha hb _ _ ih =>
     refine .bi (d := d) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (al0 _ _ _) (ih.mono le_rfl ?_)
     rintro y ⟨x, hx, rfl⟩
     rcases Set.mem_insert_iff.1 hx with rfl | hx
     · dsimp only; rw [zbz]; exact Or.inl rfl
     · exact Or.inr ⟨x, hx, rfl⟩
 exact (aux h).mono le_rfl (by rintro y ⟨x, hx, rfl⟩; exact sub_C_img hx)
lemma imp_inherit {m m' L : ℕ} (hm' : m' &&& m = m') (h0 : T &&& m ≠ 0) (h1 : T &&& m ≠ m) (hi : Imp m' L) : Imp m L := by
 refine ⟨h0, h1, fun q hq hs => ?_⟩
 have hp := hs.project hm'
 have hT : (T &&& m) &&& m' = T &&& m' := by rw [Nat.and_assoc, Nat.and_comm m m', hm']
 have hW : (fun x => x &&& m') '' WZ m = WZ m' := by
   ext y; simp only [Set.mem_image, WZ, Set.mem_ofPred_eq]
   constructor
   · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by rw [Nat.and_assoc, Nat.and_comm m m', hm']⟩
   · rintro ⟨w, hw, rfl⟩; exact ⟨w &&& m, ⟨w, hw, rfl⟩, by rw [Nat.and_assoc, Nat.and_comm m m', hm']⟩
 rw [hT, hW] at hp
 exact hi.2.2 q hq hp
def za3 (σ : ℕ → ℕ) (x : ℕ) : ℕ :=
 (List.range za1).foldl (fun acc i => if x.testBit i then acc ||| (1 <<< σ i) else acc) 0
lemma zb3 (σ : ℕ → ℕ) (x : ℕ) :
   ∀ (L : List ℕ) (acc k : ℕ),
     (L.foldl (fun acc i => if x.testBit i then acc ||| (1 <<< σ i) else acc) acc).testBit k = true ↔
     acc.testBit k = true ∨ ∃ i ∈ L, x.testBit i = true ∧ σ i = k := by
 intro L
 induction L with
 | nil => intro acc k; simp
 | cons a rest ih =>
   intro acc k
   simp only [List.foldl_cons, ih]
   by_cases ha : x.testBit a = true
   · rw [ite_eq_left ha, Nat.testBit_or, Bool.or_eq_true, za2]
     constructor
     · rintro ((h | h) | ⟨i, hi, hxi, hsi⟩)
       · exact Or.inl h
       · exact Or.inr ⟨a, by simp, ha, (of_decide_eq_true h).symm⟩
       · exact Or.inr ⟨i, by simp [hi], hxi, hsi⟩
     · rintro (h | ⟨i, hi, hxi, hsi⟩)
       · exact Or.inl (Or.inl h)
       · rcases List.mem_cons.1 hi with rfl | hi
         · exact Or.inl (Or.inr (by simp [hsi]))
         · exact Or.inr ⟨i, hi, hxi, hsi⟩
   · rw [ite_eq_right ha]
     constructor
     · rintro (h | ⟨i, hi, hxi, hsi⟩)
       · exact Or.inl h
       · exact Or.inr ⟨i, by simp [hi], hxi, hsi⟩
     · rintro (h | ⟨i, hi, hxi, hsi⟩)
       · exact Or.inl h
       · rcases List.mem_cons.1 hi with rfl | hi
         · exact absurd hxi ha
         · exact Or.inr ⟨i, hi, hxi, hsi⟩
lemma zaa {σ : ℕ → ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i) (x k : ℕ) :
   (za3 σ x).testBit k = if k < za1 then x.testBit (σ k) else false := by
 by_cases hk : k < za1
 · rw [ite_eq_left hk]
   cases hx : x.testBit (σ k) with
   | true =>
     exact (zb3 σ x (List.range za1) 0 k).2
       (Or.inr ⟨σ k, List.mem_range.2 (hσ_lt k hk), hx, hσ_inv k hk⟩)
   | false =>
     cases hp : (za3 σ x).testBit k with
     | false => rfl
     | true =>
       rcases (zb3 σ x (List.range za1) 0 k).1 hp with h0 | ⟨i, hi, hxi, hsi⟩
       · simp at h0
       · have hi' : i < za1 := List.mem_range.1 hi
         have heq : i = σ k := by rw [← hsi, hσ_inv i hi']
         rw [heq] at hxi; rw [hx] at hxi; simp at hxi
 · rw [ite_eq_right hk]
   cases hp : (za3 σ x).testBit k with
   | false => rfl
   | true =>
     rcases (zb3 σ x (List.range za1) 0 k).1 hp with h0 | ⟨i, hi, _, hsi⟩
     · simp at h0
     · have := hσ_lt i (List.mem_range.1 hi); omega
lemma zb8 {σ : ℕ → ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i)
   {x : ℕ} (hx : x < 2 ^ za1) : za3 σ (za3 σ x) = x := by
 apply Nat.eq_of_testBit_eq; intro k
 rw [zaa hσ_lt hσ_inv]
 by_cases hk : k < za1
 · rw [ite_eq_left hk, zaa hσ_lt hσ_inv, ite_eq_left (hσ_lt k hk), hσ_inv k hk]
 · rw [ite_eq_right hk]
   exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm
lemma permNat_lt {σ : ℕ → ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i) (x : ℕ) :
   za3 σ x < 2 ^ za1 := by
 have heq : za3 σ x = za3 σ x &&& FULL := by
   apply Nat.eq_of_testBit_eq; intro k
   rw [Nat.testBit_and, zaa hσ_lt hσ_inv]
   by_cases hk : k < za1
   · have hf : FULL.testBit k = true := by
       have h : ∀ j : Fin za1, FULL.testBit j.val = true := by decide
       exact h ⟨k, hk⟩
     rw [ite_eq_left hk, hf, Bool.and_true]
   · rw [ite_eq_right hk, Bool.false_and]
 rw [heq]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
lemma zf2 {σ : ℕ → ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i)
   {x y : ℕ} (hx : x < 2 ^ za1) (hy : y < 2 ^ za1)
   (heq : za3 σ x = za3 σ y) : x = y := by
 have := congrArg (za3 σ) heq
 rwa [zb8 hσ_lt hσ_inv hx, zb8 hσ_lt hσ_inv hy] at this
lemma zcw {σ : ℕ → ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i) :
   za3 σ 0 = 0 := by
 apply Nat.eq_of_testBit_eq; intro k
 rw [zaa hσ_lt hσ_inv]; split_ifs <;> simp
lemma zbt {σ : ℕ → ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i) (x y : ℕ) :
   za3 σ (x &&& y) = za3 σ x &&& za3 σ y := by
 apply Nat.eq_of_testBit_eq; intro k
 rw [Nat.testBit_and, zaa hσ_lt hσ_inv, zaa hσ_lt hσ_inv, zaa hσ_lt hσ_inv]
 by_cases hk : k < za1
 · simp [hk, Nat.testBit_and]
 · simp [hk]
lemma permNat_or {σ : ℕ → ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i) (x y : ℕ) :
   za3 σ (x ||| y) = za3 σ x ||| za3 σ y := by
 apply Nat.eq_of_testBit_eq; intro k
 rw [Nat.testBit_or, zaa hσ_lt hσ_inv, zaa hσ_lt hσ_inv, zaa hσ_lt hσ_inv]
 by_cases hk : k < za1
 · simp [hk, Nat.testBit_or]
 · simp [hk]
lemma zds {σ : ℕ → ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i) (d : Bool) (x y : ℕ) :
   za3 σ (op d x y) = op d (za3 σ x) (za3 σ y) := by
 cases d
 · exact zbt hσ_lt hσ_inv x y
 · exact permNat_or hσ_lt hσ_inv x y
lemma Sol.perm {σ : ℕ → ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i)
   {m m' tg q : ℕ} {U : Set ℕ} (h : Sol Z0 m tg q U) :
   Sol Z0 m' (za3 σ tg) q ((za3 σ) '' U) := by
 induction h with
 | done ht => exact .done ⟨tg, ht, rfl⟩
 | @bi q U d a b ha hb _ _ ih =>
   refine .bi (d := d) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (al0 _ _ _) (ih.mono le_rfl ?_)
   rintro y ⟨x, hx, rfl⟩
   rcases Set.mem_insert_iff.1 hx with rfl | hx
   · rw [zds hσ_lt hσ_inv]; exact Or.inl rfl
   · exact Or.inr ⟨x, hx, rfl⟩
theorem imp_sym {σ : ℕ → ℕ} {mz mz' L : ℕ}
   (hσ_lt : ∀ i : Fin za1, σ i.val < za1)
   (hσ_inv : ∀ i : Fin za1, σ (σ i.val) = i.val)
   (hmz : mz < 2 ^ za1) (hmz' : mz' < 2 ^ za1)
   (heqm : za3 σ mz = mz') (heqT : za3 σ (T &&& mz) = T &&& mz')
   (hraw : ∀ w ∈ rawP, za3 σ w ∈ rawP)
   (hi : Imp mz L) : Imp mz' L := by
 have hlt : ∀ i < za1, σ i < za1 := fun i h => hσ_lt ⟨i, h⟩
 have hinv : ∀ i < za1, σ (σ i) = i := fun i h => hσ_inv ⟨i, h⟩
 have heqm' : za3 σ mz' = mz := by rw [← heqm, zb8 hlt hinv hmz]
 have hTmz_lt : T &&& mz < 2 ^ za1 := lt_of_le_of_lt Nat.and_le_right hmz
 have heqT' : za3 σ (T &&& mz') = T &&& mz := by rw [← heqT, zb8 hlt hinv hTmz_lt]
 refine ⟨?_, ?_, fun q hq hsol => ?_⟩
 · intro h0; apply hi.1
   rw [← heqT', h0, zcw hlt hinv]
 · intro h1; apply hi.2.1
   rw [← heqT', h1, heqm']
 · have hsp := hsol.perm (m' := mz) hlt hinv
   rw [heqT'] at hsp
   refine hi.2.2 q hq (hsp.mono le_rfl ?_)
   rintro y ⟨x, hx, rfl⟩
   rcases hx with ⟨w, hw, rfl⟩ | (rfl | rfl)
   · rw [zbt hlt hinv, heqm']
     exact Or.inl ⟨za3 σ w, hraw w hw, rfl⟩
   · rw [zcw hlt hinv]; exact Or.inr (Or.inl rfl)
   · rw [heqm']; exact Or.inr (Or.inr rfl)
lemma zc9 {π : ℕ → ℕ} {ra rb : ℕ} {d : Bool}
   (ha : ra ≤ 12) (hb : rb ≤ 12) :
   symKey π (gkey ra rb d) = gkey (π ra) (π rb) d := by
 have aux : ∀ {x y : ℕ}, x ≤ y → y ≤ 12 → symKey π (x * 32 + y * 2 + (bif d then 1 else 0)) = gkey (π x) (π y) d := by
   intro x y _ hy
   unfold symKey
   cases d <;> simp only [Bool.cond_false, Bool.cond_true]
   · have h1 : (x * 32 + y * 2 + 0) / 32 = x := by omega
     have h2 : ((x * 32 + y * 2 + 0) % 32) / 2 = y := by omega
     have h3 : (x * 32 + y * 2 + 0) % 2 = 0 := by omega
     rw [h1, h2, h3]; rfl
   · have h1 : (x * 32 + y * 2 + 1) / 32 = x := by omega
     have h2 : ((x * 32 + y * 2 + 1) % 32) / 2 = y := by omega
     have h3 : (x * 32 + y * 2 + 1) % 2 = 1 := by omega
     rw [h1, h2, h3]; rfl
 unfold gkey
 cases hle : Nat.ble ra rb with
 | true => simp only [Bool.cond_true]; exact aux (Nat.le_of_ble_eq_true hle) hb
 | false =>
   have hgt : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at hle; simp at hle
   simp only [Bool.cond_false]
   exact (aux (by omega) ha).trans (zbb (π rb) (π ra) d)
lemma LiveG.perm {σ π : ℕ → ℕ} {mz tm : ℕ}
   (hσ_lt : ∀ i < za1, σ i < za1) (hσ_inv : ∀ i < za1, σ (σ i) = i)
   (hmz : mz < 2 ^ za1) (heqT : za3 σ tm = tm)
   (hRle : ∀ x, rIdx mz x ≤ 12)
   (hπ0 : π 0 = 0) (hπ_inv : ∀ i ≤ 12, π (π i) = i)
   (hσR : ∀ x, x &&& mz = x → rIdx mz (za3 σ x) = π (rIdx mz x)) :
   ∀ {k : ℕ} {S G : Finset ℕ}, (∀ x ∈ S, x &&& mz = x) →
     LiveG (rIdx mz) mz tm k S G →
     LiveG (rIdx mz) mz tm k (S.image (za3 σ)) (G.image (symKey π)) := by
 classical
 have hsub_lt : ∀ {x : ℕ}, x &&& mz = x → x < 2 ^ za1 := fun {x} hx =>
   lt_of_le_of_lt (by rw [← hx]; exact Nat.and_le_right) hmz
 have hπ_ne0 : ∀ {i : ℕ}, i ≤ 12 → (π i ≠ 0 ↔ i ≠ 0) := fun {i} hi =>
   ⟨fun h e => h (e ▸ hπ0), fun h e => h (by rw [← hπ_inv i hi, e, hπ0])⟩
 intro k S G hS hl
 induction hl with
 | stop =>
   simp only [Finset.image_singleton, Finset.image_empty, heqT]
   exact .stop
 | @bi k d a b U G' hab hl ih =>
   have haS : a &&& mz = a := hS a (by simp)
   have hbS : b &&& mz = b := hS b (by simp)
   have hUS : ∀ x ∈ insert (op d a b) U, x &&& mz = x := fun x hx => by
     rcases Finset.mem_insert.1 hx with rfl | hx
     · rw [zbz, haS, hbS]
     · exact hS x (by simp [hx])
   have ih' := ih hUS
   have hab' : za3 σ a ≠ za3 σ b := fun e => hab (zf2 hσ_lt hσ_inv (hsub_lt haS) (hsub_lt hbS) e)
   have hstep := LiveG.bi (d := d) (a := za3 σ a) (b := za3 σ b) (U := U.image (za3 σ)) hab'
     (by rwa [← zds hσ_lt hσ_inv, ← Finset.image_insert])
   rw [Finset.image_insert, Finset.image_insert]
   have hRa : rIdx mz (za3 σ a) = π (rIdx mz a) := hσR a haS
   have hRb : rIdx mz (za3 σ b) = π (rIdx mz b) := hσR b hbS
   have hiff : (rIdx mz (za3 σ a) ≠ 0 ∧ rIdx mz (za3 σ b) ≠ 0) ↔ (rIdx mz a ≠ 0 ∧ rIdx mz b ≠ 0) := by
     rw [hRa, hRb, hπ_ne0 (hRle a), hπ_ne0 (hRle b)]
   by_cases hW : rIdx mz a ≠ 0 ∧ rIdx mz b ≠ 0
   · have hW' : rIdx mz (za3 σ a) ≠ 0 ∧ rIdx mz (za3 σ b) ≠ 0 := hiff.2 hW
     rw [ite_eq_left hW'] at hstep
     rw [ite_eq_left hW, Finset.image_insert, zc9 (hRle a) (hRle b), ← hRa, ← hRb]
     exact hstep
   · have hW' : ¬ (rIdx mz (za3 σ a) ≠ 0 ∧ rIdx mz (za3 σ b) ≠ 0) := fun h => hW (hiff.1 h)
     rw [ite_eq_right hW'] at hstep
     rw [ite_eq_right hW]
     exact hstep
lemma zdj {g K : ℕ} {P : List ℕ} (hg : g = pk P.length (fun _ => 32)) :
   ∀ (xs : List X) (n : ℕ) (b : ℕ → ℕ) (acc : List W) (h : ℕ → List W → Bool),
   (∀ e ∈ xs, WOk P e.w) → (∀ j < P.length, b j ≤ 31) →
   zam g K xs n (pk P.length (fun j => 32 + b j - cnt acc j)) h = false →
   ∀ r : List W, r.Sublist (xs.map X.w) →
   (∀ e ∈ xs, e.x ≠ 0 → e.w ∈ r) →
   (xs.map (fun e => e.w.tt)).Nodup →
   2 ≤ n + r.length → n + r.length ≤ K + 1 →
   (∀ j < P.length, cnt acc j + cnt r j ≤ b j) →
   h (pk P.length (fun j => 32 + b j - (cnt acc j + cnt r j))) r = false := by
 intro xs
 induction xs with
 | nil =>
   intro n b acc h _ _ hh r hr _ _ h2 _ _
   rcases List.sublist_nil.1 hr with rfl
   change (Bool.rec (motive := fun _ => Bool) false (h (pk P.length (fun j => 32 + b j - cnt acc j)) []) (Nat.ble 2 n)) = false at hh
   rw [bR, Nat.ble_eq_true_of_le (by simpa using h2), Bool.cond_true] at hh
   simpa [cnt] using hh
 | cons e xs ih =>
   intro n b acc h hwok hb hh r hr hess hnd h2 hK hcnt
   rw [List.map_cons, List.nodup_cons] at hnd
   have hww := hwok e (by simp)
   have hvw : ∀ u ∈ xs, WOk P u.w := fun u hu => hwok u (by simp [hu])
   change (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false (zam g K xs n (pk P.length (fun j => 32 + b j - cnt acc j)) h) (Nat.beq e.x 0))
     (st (Nat.sub (pk P.length (fun j => 32 + b j - cnt acc j)) e.w.c) fun z' =>
       Bool.rec (motive := fun _ => Bool)
         (Bool.rec (motive := fun _ => Bool) false (zam g K xs n (pk P.length (fun j => 32 + b j - cnt acc j)) h) (Nat.beq e.x 0))
         (Bool.rec (motive := fun _ => Bool)
           (Bool.rec (motive := fun _ => Bool) false (zam g K xs n (pk P.length (fun j => 32 + b j - cnt acc j)) h) (Nat.beq e.x 0))
           true
           (zam g K xs (Nat.succ n) z' (fun z0 r => h z0 (e.w :: r))))
         (Nat.beq (Nat.land z' g) g))
     (Nat.ble (Nat.succ n) (Nat.succ K))) = false at hh
   rw [bR] at hh
   cases hr with
   | cons _ hr' =>
     have hnotmem : e.w ∉ r := fun hm => by
       have h1 : e.w ∈ xs.map X.w := hr'.subset hm
       obtain ⟨u, hu, heu⟩ := List.mem_map.1 h1
       exact hnd.1 (List.mem_map.2 ⟨u, hu, congrArg W.tt heu⟩)
     have hex0 : e.x = 0 := by by_contra hne; exact hnotmem (hess e (by simp) hne)
     have hbeq0 : Nat.beq e.x 0 = true := by rw [hex0]; rfl
     have hskip : zam g K xs n (pk P.length (fun j => 32 + b j - cnt acc j)) h = false := by
       cases hble : Nat.ble (Nat.succ n) (Nat.succ K)
       · rw [hble, Bool.cond_false, bR, hbeq0, Bool.cond_true] at hh; exact hh
       · rw [hble, Bool.cond_true, zaf, bR] at hh
         cases hgd : Nat.beq (Nat.land _ g) g
         · rw [hgd, Bool.cond_false, bR, hbeq0, Bool.cond_true] at hh; exact hh
         · rw [hgd, Bool.cond_true, bR] at hh
           revert hh; cases zam g K xs (Nat.succ n) _ _ <;> simp [hbeq0]
     exact ih n b acc h hvw hb hskip r hr' (fun u hu hux => hess u (by simp [hu]) hux) hnd.2 h2 hK hcnt
   | cons_cons _ hr' =>
     rename_i r'
     have hn1 : Nat.ble (Nat.succ n) (Nat.succ K) = true := Nat.ble_eq_true_of_le (by simp at hK; omega)
     rw [hn1, Bool.cond_true, zaf, bR] at hh
     have hsub_z : Nat.sub (pk P.length (fun j => 32 + b j - cnt acc j)) e.w.c =
         pk P.length (fun j => 32 + b j - cnt (e.w :: acc) j) := by
       change pk P.length (fun j => 32 + b j - cnt acc j) - e.w.c = _
       rw [fl_pk hww, pk_sub]
       · refine zbs fun j hj => ?_
         have hc := hcnt j hj; simp only [zay] at hc ⊢; omega
       · intro j hj; have hc := hcnt j hj; simp only [zay] at hc; omega
     have hgd : Nat.beq (Nat.land (pk P.length (fun j => 32 + b j - cnt (e.w :: acc) j)) g) g = true := by
       change (pk P.length (fun j => 32 + b j - cnt (e.w :: acc) j) &&& g == g) = true
       rw [beq_iff_eq, hg, zca (fun j hj => by have := hb j hj; omega)]
       intro j hj; have hc := hcnt j hj; simp only [zay] at hc ⊢; omega
     rw [hsub_z, hgd, Bool.cond_true, bR] at hh
     have hrec : zam g K xs (Nat.succ n) (pk P.length (fun j => 32 + b j - cnt (e.w :: acc) j)) (fun z0 r => h z0 (e.w :: r)) = false := by
       revert hh; cases zam g K xs (Nat.succ n) _ _ <;> simp
     have hess' : ∀ u ∈ xs, u.x ≠ 0 → u.w ∈ r' := fun u hu hux => by
       rcases List.mem_cons.1 (hess u (by simp [hu]) hux) with heq | hm
       · exfalso; exact hnd.1 (List.mem_map.2 ⟨u, hu, congrArg W.tt heq⟩)
       · exact hm
     have hres := ih (Nat.succ n) b (e.w :: acc) (fun z0 r => h z0 (e.w :: r)) hvw hb hrec r' hr' hess' hnd.2
       (by simp at h2; omega) (by simp at hK; omega)
       (fun j hj => by have hc := hcnt j hj; simp only [zay] at hc ⊢; omega)
     have heqz : pk P.length (fun j => 32 + b j - (cnt (e.w :: acc) j + cnt r' j)) =
         pk P.length (fun j => 32 + b j - (cnt acc j + cnt (e.w :: r') j)) :=
       zbs fun j _ => by simp only [zay]; omega
     rw [heqz] at hres; exact hres
lemma zeh {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} (Xctx : Ctx mode dom mz tm fm g P)
   {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ MAXR) (hR15 : MAXR ≤ 15)
   (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
   {K z : ℕ} {v : List W} {S G : Finset ℕ} {M : List Shard}
   (hM_ne : M ≠ [])
   (hM_ph2 : ∀ k1 ∈ allKeys, (∃ hG : G.Nonempty, k1 = G.min' hG) → ∃ p ∈ M, hb p.h1 k1 = true ∧ Nat.beq p.ph2 1 = true)
   (hM_k2_ph3 : ∀ k1 ∈ allKeys, ∀ k2 ∈ allKeys, k1 < k2 →
     (∃ hG : G.Nonempty, k1 = G.min' hG ∧ ∃ hG2 : (G.erase k1).Nonempty, k2 = (G.erase k1).min' hG2) →
     ∃ p ∈ M, hb p.h1 k1 = true ∧ hb p.h2 k2 = true ∧ Nat.beq p.ph3 1 = true)
   (hM_k3 : ∀ k1 ∈ allKeys, ∀ k2 ∈ allKeys, ∀ k3 ∈ allKeys, k1 < k2 → k2 < k3 →
     (∃ hG : G.Nonempty, k1 = G.min' hG ∧ ∃ hG2 : (G.erase k1).Nonempty, k2 = (G.erase k1).min' hG2) →
     ∃ p ∈ M, hb p.h1 k1 = true ∧ hb p.h2 k2 = true ∧ ((Nat.beq p.h3 FF = true ∧ Nat.beq p.ph3 1 = true) ∨ hb p.h3 k3 = true))
   (h : ∀ p ∈ M, topC mode dom tm fm g K p.h1 p.h2 p.ph2 p.h3 p.ph3 (bif mode then za0 fm else za0 tm) z v = false)
   (hs : StOk mode dom mz P tm K z v S) (hcod : ∀ w ∈ v, w.r = R w.tt) (hallR : ∀ x ∈ S, R x ≠ 0)
   {k' : ℕ} (hk : k' ≤ K) (hlG : LiveG R mz tm k' S G)
   (hmW : ∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
 have hRle15 : ∀ x, R x ≤ 15 := fun x => le_trans (hRle x) hR15
 have hl : Live Z0 mz tm k' S := hlG.toZ0
 have hmin : Min Z0 mz tm k' S := ⟨hl, fun q hq hs' => hmW q hq (hs'.mono le_rfl (zd2 Set.subset_union_right))⟩
 have un : ∀ p ∈ M, ∃ xs y v1 v2, 2 ≤ v.length ∧ xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧
     (y = 0 ∨ (y = 1 ∧ v.length = K ∧ NK Z0 mz tm k' S)) ∧
     (v.length = K → y = 0 → ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u) ∧
     zbx mode dom tm fm 0 p.h1 (topC2 mode dom tm fm g K p.h2 p.ph2 p.h3 p.ph3 (bif mode then za0 fm else za0 tm) (K - 1)) g (K - y) v.length v1 v2 z v xs = false := by
   intro p hp
   have hp' := h p hp
   change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
     (zan mode dom (bif mode then za0 fm else za0 tm) v fun xs =>
       zcp mode (bif mode then za0 fm else za0 tm) (Nat.succ K) n xs fun y v1 v2 =>
         st (Nat.sub K 1) fun k1 => st (Nat.sub K y) fun e =>
           zbx mode dom tm fm 0 p.h1 (topC2 mode dom tm fm g K p.h2 p.ph2 p.h3 p.ph3 (bif mode then za0 fm else za0 tm) k1) g e n v1 v2 z v xs)
     true (Nat.ble n 1)) = false at hp'
   rw [zaf, zdh, bR] at hp'
   cases h0 : Nat.ble v.length 1 with
   | true => rw [h0] at hp'; simp at hp'
   | false =>
     rw [h0, Bool.cond_false] at hp'
     have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
     have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
       hl.cov htf.1 (za5 Xctx.htm (Xctx.hfm ▸ htf.2))
     have haux' : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt := fun w hw =>
       Xctx.hdom ▸ hs.aux w hw
     rw [Xctx.hdom] at hp'
     obtain ⟨xs, hxs, hmap, hxok⟩ := zas Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
     rw [hxs] at hp'
     obtain ⟨y, v1, v2, hFy, hyk, hvc⟩ := zb7 Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
     have hy := (hFy _).symm.trans hp'
     simp only [zaf] at hy
     rw [← Xctx.hdom] at hy
     exact ⟨xs, y, v1, v2, hlen, hmap, hxok, hyk, hvc, hy⟩
 by_cases hGe : G = ∅
 · cases hlG.toR hGe with
   | stop =>
     have ⟨p0, hp0⟩ : ∃ p, p ∈ M := by cases M with | nil => exact absurd rfl hM_ne | cons p _ => exact ⟨p, by simp⟩
     obtain ⟨_, _, _, _, hlen, _, _, _, _, _⟩ := un p0 hp0
     have h1 : ({tm} : Finset ℕ).card = 1 := by simp
     have := hs.rep.card; omega
   | @bi k0 d a b U _ hal _ =>
     rcases hal with ha0 | hb0
     · exact hallR a (by simp) ha0
     · exact hallR b (by simp) hb0
 · have hG : G.Nonempty := Finset.nonempty_iff_ne_empty.2 hGe
   obtain ⟨k0, d1, a1, b1, S1, rfl, ha1, hb1, hg1, hbi1, hlG1⟩ := zcd hRle15 hRinj hlG hmW hG
   obtain ⟨K, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
   have hne1 : R a1 ≠ R b1 := fun e => hbi1.1 (hRinj a1 b1 ha1 e)
   have hk1_mem : gkey (R a1) (R b1) d1 ∈ allKeys :=
     zb5 (by omega) (hRle a1) (by omega) (hRle b1) hne1
   have hfr1 : R (op d1 a1 b1) = 0 := by
     by_contra hne
     refine hmW k0 (by omega) (hlG1.toZ0.sol.mono le_rfl fun x hx => ?_)
     have hx' := hbi1.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
     rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
   have hmW1 := zd7 hbi1 hmW
   have hmin1 : Min Z0 mz tm k0 S1 := ⟨hlG1.toZ0, fun q hq hs' => hmW1 q hq (hs'.mono le_rfl (zd2 Set.subset_union_right))⟩
   have step1 : ∀ p ∈ M, hb p.h1 (gkey (R a1) (R b1) d1) = true →
       ∃ z1 r1, topC2 mode dom tm fm g (K + 1) p.h2 p.ph2 p.h3 p.ph3 (bif mode then za0 fm else za0 tm) K (gkey (R a1) (R b1) d1 + 1) z1 r1 = false ∧
         StOk mode dom mz P tm K z1 r1 S1 ∧ ∀ w ∈ r1, w.r = R w.tt := by
     intro p hp hhb1
     obtain ⟨xs, y, v1, v2, _, hmap, hxok, hyk, hvc, hnode⟩ := un p hp
     have hSe := NK.sizeB hs.rep.card hmin hk hbi1 hlG1.toZ0 hyk
     have hk1 : v.length = K + 1 - y → v.length = K + 1 ∧ ∀ u ∈ S, za8 v1 v2 u = false → za4 tm fm S u := fun heq => by
       rcases hyk with rfl | ⟨rfl, hvk, _⟩
       · exact ⟨by omega, hvc (by omega) rfl⟩
       · omega
     have hk2 : v.length + 1 = K + 1 - y → v.length + 1 = K + 1 := fun heq => by
       rcases hyk with rfl | ⟨rfl, hvk, _⟩ <;> omega
     obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := zdg Xctx hs hmin (by omega) rfl hmap hxok hSe hk1 hk2 hbi1 hlG1.toZ0 hcod ha1 hb1 (Nat.zero_le _) hhb1 hnode
     refine ⟨z1, r1, hf1, hst1, fun w hw => ?_⟩
     rcases hmem1 w hw with ⟨e1, e2⟩ | h'
     · rw [e1, e2, hfr1]
     · exact hcod w h'
   by_cases hG1e : G.erase (G.min' hG) = ∅
   · obtain ⟨p, hpM, hhb1, hph2⟩ := hM_ph2 _ hk1_mem ⟨hG, hg1⟩
     obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := step1 p hpM hhb1
     obtain ⟨xs1, y1, v1', v2', hlen1, hmap1, hxok1, hyk1, hvc1, _, hnp1⟩ := zct Xctx htc2 hst1 (by omega) hmin1
     exact zb4 Xctx hst1 hcod1 hlen1 hmap1 hxok1 (by omega) (by omega) (hlG1.toR hG1e) hmW1 hyk1 hvc1 (hnp1 hph2)
   · have hG1 : (G.erase (G.min' hG)).Nonempty := Finset.nonempty_iff_ne_empty.2 hG1e
     obtain ⟨k1, d2, a2, b2, S2, rfl, ha2, hb2, hg2, hbi2, hlG2⟩ := zcd hRle15 hRinj hlG1 hmW1 hG1
     have hg1_lt_g2 : gkey (R a1) (R b1) d1 < gkey (R a2) (R b2) d2 := by
       have hmem := Finset.min'_mem _ hG1
       rw [Finset.mem_erase] at hmem
       have hle := Finset.min'_le G _ hmem.2
       omega
     have hne2 : R a2 ≠ R b2 := fun e => hbi2.1 (hRinj a2 b2 ha2 e)
     have hk2_mem : gkey (R a2) (R b2) d2 ∈ allKeys :=
       zb5 (by omega) (hRle a2) (by omega) (hRle b2) hne2
     obtain ⟨K', rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
     have hfr2 : R (op d2 a2 b2) = 0 := by
       by_contra hne
       refine hmW1 k1 (by omega) (hlG2.toZ0.sol.mono le_rfl fun x hx => ?_)
       have hx' := hbi2.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
     have hmW2 := zd7 hbi2 hmW1
     have hmin2 : Min Z0 mz tm k1 S2 := ⟨hlG2.toZ0, fun q hq hs' => hmW2 q hq (hs'.mono le_rfl (zd2 Set.subset_union_right))⟩
     have hlb2 : ∀ g ∈ (G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' hG1), gkey (R a2) (R b2) d2 + 1 ≤ g := by
       intro g hg; rw [Finset.mem_erase] at hg; have hle := Finset.min'_le _ g hg.2; omega
     have hstep2_wit : ∃ hG : G.Nonempty, gkey (R a1) (R b1) d1 = G.min' hG ∧
         ∃ hG2 : (G.erase (gkey (R a1) (R b1) d1)).Nonempty, gkey (R a2) (R b2) d2 = (G.erase (gkey (R a1) (R b1) d1)).min' hG2 :=
       ⟨hG, hg1, hg1 ▸ hG1, by rw [hg2]; congr 1; exact congrArg G.erase hg1.symm⟩
     have step2 : ∀ p ∈ M, hb p.h1 (gkey (R a1) (R b1) d1) = true → hb p.h2 (gkey (R a2) (R b2) d2) = true →
         ∃ z2 r2,
           (Bool.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
             (topC3 mode dom tm fm g (K' + 2) p.h3 p.ph3 (bif mode then za0 fm else za0 tm) K')
             (zdn mode dom tm fm g (K' + 2) (bif mode then za0 fm else za0 tm) (K' + 2) K')
             (Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1)))
             (gkey (R a2) (R b2) d2 + 1) z2 r2 = false ∧
           StOk mode dom mz P tm K' z2 r2 S2 ∧ ∀ w ∈ r2, w.r = R w.tt := by
       intro p hpM hhb1 hhb2
       obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := step1 p hpM hhb1
       obtain ⟨xs1, y1, v1', v2', _, hmap1, hxok1, hyk1, hvc1, hnode2, _⟩ := zct Xctx htc2 hst1 (by omega) hmin1
       have hSe2 := NK.sizeB hst1.rep.card hmin1 (by omega) hbi2 hlG2.toZ0 hyk1
       have hk1' : r1.length = K' + 1 - y1 → r1.length = K' + 1 ∧ ∀ u ∈ S1, za8 v1' v2' u = false → za4 tm fm S1 u := fun heq => by
         rcases hyk1 with rfl | ⟨rfl, hvk, _⟩
         · exact ⟨by omega, hvc1 (by omega) rfl⟩
         · omega
       have hk2' : r1.length + 1 = K' + 1 - y1 → r1.length + 1 = K' + 1 := fun heq => by
         rcases hyk1 with rfl | ⟨rfl, hvk, _⟩ <;> omega
       obtain ⟨z2, r2, hf2, hst2, hmem2⟩ := zdg Xctx hst1 hmin1 (by omega) rfl hmap1 hxok1 hSe2 hk1' hk2' hbi2 hlG2.toZ0 hcod1 ha2 hb2 (by omega) hhb2 hnode2
       refine ⟨z2, r2, hf2, hst2, fun w hw => ?_⟩
       rcases hmem2 w hw with ⟨e1, e2⟩ | h'
       · rw [e1, e2, hfr2]
       · exact hcod1 w h'
     set G2 := (G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' hG1)
     by_cases hG2e : G2 = ∅
     · obtain ⟨p, hpM, hhb1, hhb2, hph3⟩ := hM_k2_ph3 _ hk1_mem _ hk2_mem hg1_lt_g2 hstep2_wit
       obtain ⟨z2, r2, hf2, hst2, hcod2⟩ := step2 p hpM hhb1 hhb2
       cases hfast : Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1) with
       | true =>
         rw [hfast] at hf2
         exact zcc Xctx hRle15 hRinj (K' + 2) K' (gkey (R a2) (R b2) d2 + 1) z2 r2 S2 hf2 hst2 hcod2 k1 (by omega) (by omega) (hlG2.toLiveL hlb2) hmW2
       | false =>
         rw [hfast] at hf2
         obtain ⟨xs2, y2, v1'', v2'', hlen2, hmap2, hxok2, hyk2, hvc2, _, hnp2⟩ := zcs Xctx hf2 hst2 (by omega) hmin2
         exact zb4 Xctx hst2 hcod2 hlen2 hmap2 hxok2 (by omega) (by omega) (hlG2.toR hG2e) hmW2 hyk2 hvc2 (hnp2 hph3)
     · have hG2 : G2.Nonempty := Finset.nonempty_iff_ne_empty.2 hG2e
       obtain ⟨k2, d3, a3, b3, S3, rfl, ha3, hb3, hg3, hbi3, hlG3⟩ := zcd hRle15 hRinj hlG2 hmW2 hG2
       have hg2_lt_g3 : gkey (R a2) (R b2) d2 < gkey (R a3) (R b3) d3 := by
         have hmem := Finset.min'_mem _ hG2
         rw [Finset.mem_erase] at hmem
         have hle := Finset.min'_le _ _ hmem.2
         omega
       have hne3 : R a3 ≠ R b3 := fun e => hbi3.1 (hRinj a3 b3 ha3 e)
       have hk3_mem : gkey (R a3) (R b3) d3 ∈ allKeys :=
         zb5 (by omega) (hRle a3) (by omega) (hRle b3) hne3
       obtain ⟨p, hpM, hhb1, hhb2, hp3⟩ := hM_k3 _ hk1_mem _ hk2_mem _ hk3_mem hg1_lt_g2 hg2_lt_g3 hstep2_wit
       obtain ⟨z2, r2, hf2, hst2, hcod2⟩ := step2 p hpM hhb1 hhb2
       cases hfast : Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1) with
       | true =>
         rw [hfast] at hf2
         exact zcc Xctx hRle15 hRinj (K' + 2) K' (gkey (R a2) (R b2) d2 + 1) z2 r2 S2 hf2 hst2 hcod2 (k2 + 1) (by omega) (by omega) (hlG2.toLiveL hlb2) hmW2
       | false =>
         rw [hfast] at hf2
         have hhb3 : hb p.h3 (gkey (R a3) (R b3) d3) = true := by
           rcases hp3 with ⟨e1, e2⟩ | h3
           · rw [e1, e2] at hfast; simp at hfast
           · exact h3
         obtain ⟨xs2, y2, v1'', v2'', _, hmap2, hxok2, hyk2, hvc2, hnode3, _⟩ := zcs Xctx hf2 hst2 (by omega) hmin2
         obtain ⟨K'', rfl⟩ : ∃ j, K' = j + 1 := ⟨K' - 1, by omega⟩
         have hSe3 := NK.sizeB hst2.rep.card hmin2 (by omega) hbi3 hlG3.toZ0 hyk2
         have hk1'' : r2.length = K'' + 1 - y2 → r2.length = K'' + 1 ∧ ∀ u ∈ S2, za8 v1'' v2'' u = false → za4 tm fm S2 u := fun heq => by
           rcases hyk2 with rfl | ⟨rfl, hvk, _⟩
           · exact ⟨by omega, hvc2 (by omega) rfl⟩
           · omega
         have hk2'' : r2.length + 1 = K'' + 1 - y2 → r2.length + 1 = K'' + 1 := fun heq => by
           rcases hyk2 with rfl | ⟨rfl, hvk, _⟩ <;> omega
         obtain ⟨z3, r3, hf3, hst3, hmem3⟩ := zdg Xctx hst2 hmin2 (by omega) rfl hmap2 hxok2 hSe3 hk1'' hk2'' hbi3 hlG3.toZ0 hcod2 ha3 hb3 (by omega) hhb3 hnode3
         have hfr3 : R (op d3 a3 b3) = 0 := by
           by_contra hne
           refine hmW2 k2 (by omega) (hlG3.toZ0.sol.mono le_rfl fun x hx => ?_)
           have hx' := hbi3.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
           rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
         have hcod3 : ∀ w ∈ r3, w.r = R w.tt := fun w hw => by
           rcases hmem3 w hw with ⟨e1, e2⟩ | h'
           · rw [e1, e2, hfr3]
           · exact hcod2 w h'
         have hlb3 : ∀ g ∈ G2.erase (G2.min' hG2), gkey (R a3) (R b3) d3 + 1 ≤ g := by
           intro g hg; rw [Finset.mem_erase] at hg; have hle := Finset.min'_le _ g hg.2; omega
         exact zcc Xctx hRle15 hRinj (K'' + 3) K'' (gkey (R a3) (R b3) d3 + 1) z3 r3 S3 hf3 hst3 hcod3 k2 (by omega) (by omega) (hlG3.toLiveL hlb3) (zd7 hbi3 hmW2)
lemma zau (x k : ℕ) : hb x k = x.testBit k := by
 unfold hb
 change ((x >>> k) &&& 1 == 1) = x.testBit k
 rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
 cases h : (x / 2 ^ k) % 2 with
 | zero => rfl
 | succ m =>
   have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
   have hm : m = 0 := by omega
   subst hm; rfl
lemma zcz {k1 k2 : ℕ} : ∀ {M : List Shard}, hb (zba k1 M) k2 = true →
   ∃ p ∈ M, hb p.h1 k1 = true ∧ hb p.h2 k2 = true ∧ Nat.beq p.h3 FF = true ∧ Nat.beq p.ph3 1 = true := by
 intro M
 induction M with
 | nil => intro h; rw [zba, zau, Nat.zero_testBit] at h; simp at h
 | cons p ps ih =>
   intro h
   change hb (Bool.rec (motive := fun _ => ℕ) (zba k1 ps)
     (Bool.rec (motive := fun _ => ℕ) (zba k1 ps) (Nat.lor p.h2 (zba k1 ps)) (Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1)))
     (hb p.h1 k1)) k2 = true at h
   cases h1 : hb p.h1 k1 with
   | false => rw [h1] at h; obtain ⟨q, hq, hr⟩ := ih h; exact ⟨q, by simp [hq], hr⟩
   | true =>
     rw [h1] at h
     cases h3 : Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1) with
     | false => rw [h3] at h; obtain ⟨q, hq, hr⟩ := ih h; exact ⟨q, by simp [hq], hr⟩
     | true =>
       rw [h3] at h; simp only [Bool.and_eq_true] at h3
       rw [zau] at h; change (p.h2 ||| zba k1 ps).testBit k2 = true at h
       rw [Nat.testBit_or, Bool.or_eq_true, ← zau, ← zau] at h
       rcases h with hp2 | hps
       · exact ⟨p, by simp, h1, hp2, h3.1, h3.2⟩
       · obtain ⟨q, hq, hr⟩ := ih hps; exact ⟨q, by simp [hq], hr⟩
lemma hb_lorH3 {k1 k2 k3 : ℕ} : ∀ {M : List Shard}, hb (zf6 k1 k2 M) k3 = true →
   ∃ p ∈ M, hb p.h1 k1 = true ∧ hb p.h2 k2 = true ∧ hb p.h3 k3 = true := by
 intro M
 induction M with
 | nil => intro h; rw [zf6, zau, Nat.zero_testBit] at h; simp at h
 | cons p ps ih =>
   intro h
   change hb (Bool.rec (motive := fun _ => ℕ) (zf6 k1 k2 ps)
     (Bool.rec (motive := fun _ => ℕ) (zf6 k1 k2 ps) (Nat.lor p.h3 (zf6 k1 k2 ps)) (hb p.h2 k2))
     (hb p.h1 k1)) k3 = true at h
   cases h1 : hb p.h1 k1 with
   | false => rw [h1] at h; obtain ⟨q, hq, hr⟩ := ih h; exact ⟨q, by simp [hq], hr⟩
   | true =>
     rw [h1] at h
     cases h2 : hb p.h2 k2 with
     | false => rw [h2] at h; obtain ⟨q, hq, hr⟩ := ih h; exact ⟨q, by simp [hq], hr⟩
     | true =>
       rw [h2] at h
       rw [zau] at h; change (p.h3 ||| zf6 k1 k2 ps).testBit k3 = true at h
       rw [Nat.testBit_or, Bool.or_eq_true, ← zau, ← zau] at h
       rcases h with hp3 | hps
       · exact ⟨p, by simp, h1, h2, hp3⟩
       · obtain ⟨q, hq, hr⟩ := ih hps; exact ⟨q, by simp [hq], hr⟩
noncomputable def zd0 (G : Finset ℕ) : ℕ :=
 if h1 : G.Nonempty then
   let g1 := G.min' h1
   let g2 := if h2 : (G.erase g1).Nonempty then (G.erase g1).min' h2 else 1023
   g1 * 1024 + g2
 else 1023 * 1024 + 1023
theorem imp_of_chk_sym {σ π : ℕ → ℕ} {Q : List (ℕ × ℕ)} {mz K : ℕ} {M : List Shard}
   (hσ_lt : ∀ i : Fin za1, σ i.val < za1)
   (hσ_inv : ∀ i : Fin za1, σ (σ i.val) = i.val)
   (hmz : mz < 2 ^ za1) (hK31 : K ≤ 31)
   (heqm : za3 σ mz = mz) (heqT : za3 σ (T &&& mz) = T &&& mz)
   (hrawP_sym : ∀ w ∈ rawP, za3 σ w ∈ rawP)
   (hπ0 : π 0 = 0) (hπ_inv : ∀ i : Fin (MAXR + 1), π (π i.val) = i.val)
   (hπ_le : ∀ i : Fin (MAXR + 1), π i.val ≤ MAXR)
   (hσR_raw : ∀ w ∈ rankP, rIdx mz (za3 σ (w &&& mz)) = π (rIdx mz (w &&& mz)))
   (hQsub : ∀ e ∈ Q, e.1 &&& mz = e.1)
   (hQimp : ∀ e ∈ Q, Imp e.1 e.2)
   (hM_ne : M ≠ [])
   (hM : mFullSym π M = true)
   (hchk : ∀ p ∈ M, chk Q mz K p.h1 p.h2 p.ph2 p.h3 p.ph3 = false) :
   Imp mz (K + 1) := by
 classical
 have hlt : ∀ i < za1, σ i < za1 := fun i h => hσ_lt ⟨i, h⟩
 have hinv : ∀ i < za1, σ (σ i) = i := fun i h => hσ_inv ⟨i, h⟩
 have hπ_inv' : ∀ i ≤ 12, π (π i) = i := fun i hi => hπ_inv ⟨i, by unfold MAXR; omega⟩
 have hπ_le' : ∀ i ≤ 12, π i ≤ 12 := fun i hi => hπ_le ⟨i, by unfold MAXR; omega⟩
 have ⟨p0, hp0⟩ : ∃ p, p ∈ M := by cases M with | nil => exact absurd rfl hM_ne | cons p _ => exact ⟨p, by simp⟩
 set tm := T &&& mz
 set fm := mz ^^^ tm
 have hchk0 := hchk p0 hp0
 unfold chk at hchk0; simp only [bR] at hchk0
 have hT0 : tm ≠ 0 := by intro e; change T &&& mz = 0 at e; rw [nl, e, Nat.beq_refl] at hchk0; simp at hchk0
 have hT1 : tm ≠ mz := by
   intro e; change T &&& mz = mz at e
   have hb0 : Nat.beq (T &&& mz) 0 = false := beq_f hT0
   rw [nl, hb0, Bool.cond_false, e, Nat.beq_refl] at hchk0; simp at hchk0
 have hraw : ∀ w ∈ rawP, w &&& mz ≠ tm := by
   have hb0 : Nat.beq (T &&& mz) 0 = false := beq_f hT0
   have hb1 : Nat.beq (T &&& mz) mz = false := beq_f hT1
   rw [nl, hb0, hb1, Bool.cond_false, Bool.cond_false] at hchk0
   refine zes ?_; revert hchk0; cases zc8 rawP mz (T &&& mz) <;> simp
 have hσR : ∀ x, x &&& mz = x → rIdx mz (za3 σ x) = π (rIdx mz x) := by
   intro x hx
   by_cases h0 : rIdx mz x = 0
   · rw [h0, hπ0]
     by_contra hne
     obtain ⟨w, hw, he⟩ := (zck mz (za3 σ x)).1 hne
     have hxlt : x < 2 ^ za1 := lt_of_le_of_lt (by rw [← hx]; exact Nat.and_le_right) hmz
     have hx' : za3 σ w &&& mz = x := by
       rw [← heqm, ← zbt hlt hinv, he, zb8 hlt hinv hxlt]
     exact ((zck mz x).2 ⟨za3 σ w, hrawP_sym w hw, hx'⟩) h0
   · obtain ⟨w, hw, rfl⟩ := (zck mz x).1 h0
     exact hσR_raw w ((zdc w).2 hw)
 have hsymKey_inv : ∀ k ∈ allKeys, symKey π (symKey π k) = k := by
   intro k hk
   unfold allKeys at hk
   rw [List.mem_flatMap] at hk; obtain ⟨i, hi, hk⟩ := hk
   rw [List.mem_flatMap] at hk; obtain ⟨j, hj, hk⟩ := hk
   rw [List.mem_range] at hi hj
   by_cases hij : i < j
   · rw [ite_eq_left hij] at hk
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
     rcases hk with rfl | rfl <;>
       rw [zc9 (by unfold MAXR at hi; omega) (by unfold MAXR at hj; omega),
           zc9 (hπ_le' (i + 1) (by unfold MAXR at hi; omega)) (hπ_le' (j + 1) (by unfold MAXR at hj; omega)),
           hπ_inv' (i + 1) (by unfold MAXR at hi; omega), hπ_inv' (j + 1) (by unfold MAXR at hj; omega)]
   · rw [ite_eq_right hij] at hk; simp at hk
 refine ⟨hT0, hT1, fun q hq hsol => ?_⟩
 obtain ⟨k', hk', S_init, hSsub_init, hl_init⟩ := hsol.live
 have hk'K : k' ≤ K := by omega
 have hex0 : ∃ r, Sol Z0 mz tm r (C mz (WZ mz)) := ⟨k', hl_init.sol.mono le_rfl hSsub_init⟩
 obtain ⟨k0, hk0_le, hk0_sol, hk0_min⟩ : ∃ k0 ≤ K, Sol Z0 mz tm k0 (C mz (WZ mz)) ∧ ∀ r < k0, ¬ Sol Z0 mz tm r (C mz (WZ mz)) :=
   ⟨Nat.find hex0, le_trans (Nat.find_min' hex0 (hl_init.sol.mono le_rfl hSsub_init)) hk'K, Nat.find_spec hex0, fun r hr => Nat.find_min hex0 hr⟩
 have hExSG : ∃ sc, ∃ (S0 G0 : Finset ℕ), (S0 : Set ℕ) ⊆ WZ mz ∧ LiveG (rIdx mz) mz tm k0 S0 G0 ∧ zd0 G0 = sc := by
   obtain ⟨k1, hk1, S1, hS1sub, hl1⟩ := hk0_sol.live
   have hk1_eq : k0 = k1 := by by_contra hne; exact hk0_min k1 (by omega) (hl1.sol.mono le_rfl hS1sub)
   subst hk1_eq
   have hS1_min : ∀ r < k0, ¬ Sol Z0 mz tm r (C mz S1) := fun r hr hs' =>
     hk0_min r hr (hs'.mono le_rfl (by rintro x (hx | hx); exact hS1sub hx; exact Or.inr hx))
   have hS1_sub_mz : ∀ x ∈ S1, x &&& mz = x := fun x hx => by
     rcases hS1sub hx with ⟨w, _, rfl⟩ | (rfl | rfl)
     · rw [Nat.and_assoc, Nat.and_self]
     · simp
     · rw [Nat.and_self]
   have hT_mz : tm &&& mz = tm := by change (T &&& mz) &&& mz = T &&& mz; rw [Nat.and_assoc, Nat.and_self]
   have hprop := Min.proper hT_mz hT0 hT1 hS1_sub_mz ⟨hl1, hS1_min⟩
   have hS1_WZ : (S1 : Set ℕ) ⊆ WZ mz := fun x hx => by
     rcases hS1sub hx with hw | (rfl | rfl)
     · exact hw
     · exact absurd hx hprop.1
     · exact absurd hx hprop.2
   obtain ⟨G1, hG1⟩ := hl1.toG (R := rIdx mz)
   exact ⟨zd0 G1, S1, G1, hS1_WZ, hG1, rfl⟩
 obtain ⟨S0, G0, hS0_WZ, hlG0, hsc_eq⟩ := Nat.find_spec hExSG
 have hsc_min : ∀ (S1 G1 : Finset ℕ), (S1 : Set ℕ) ⊆ WZ mz → LiveG (rIdx mz) mz tm k0 S1 G1 → zd0 G0 ≤ zd0 G1 := fun S1 G1 h1 h2 => by
   rw [hsc_eq]; exact Nat.find_min' hExSG ⟨S1, G1, h1, h2, rfl⟩
 have hS0_sub_mz : ∀ x ∈ S0, x &&& mz = x := fun x hx => by
   obtain ⟨w, _, rfl⟩ := hS0_WZ hx; rw [Nat.and_assoc, Nat.and_self]
 have hS0_img_WZ : ((S0.image (za3 σ) : Finset ℕ) : Set ℕ) ⊆ WZ mz := by
   intro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy
   obtain ⟨x, hxS, rfl⟩ := hy
   obtain ⟨w, hw, rfl⟩ := hS0_WZ hxS
   rw [zbt hlt hinv, heqm]; exact ⟨za3 σ w, hrawP_sym w hw, rfl⟩
 have hlG0_sym : LiveG (rIdx mz) mz tm k0 (S0.image (za3 σ)) (G0.image (symKey π)) :=
   hlG0.perm hlt hinv hmz heqT (ze6 mz) hπ0 hπ_inv' hσR hS0_sub_mz
 have hsc_sym : zd0 G0 ≤ zd0 (G0.image (symKey π)) := hsc_min _ _ hS0_img_WZ hlG0_sym
 have hG0_lt : ∀ g ∈ G0, g < 512 := hlG0.mem_lt (fun x => le_trans (ze6 mz x) (by decide))
 have hG0s_lt : ∀ g ∈ G0.image (symKey π), g < 512 := hlG0_sym.mem_lt (fun x => le_trans (ze6 mz x) (by decide))
 have hmin1_sym : ∀ (hG : G0.Nonempty), G0.min' hG ≤ symKey π (G0.min' hG) := by
   intro hG
   set g1 := G0.min' hG
   have hGs : (G0.image (symKey π)).Nonempty := hG.image _
   set gs1 := (G0.image (symKey π)).min' hGs
   have hle_gs1 : gs1 ≤ symKey π g1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hG))
   have hg1_lt : g1 < 512 := hG0_lt g1 (Finset.min'_mem _ hG)
   have hgs1_lt : gs1 < 512 := hG0s_lt gs1 (Finset.min'_mem _ hGs)
   unfold zd0 at hsc_sym
   rw [dite_eq_left hG, dite_eq_left hGs] at hsc_sym
   dsimp only at hsc_sym
   change g1 * 1024 + (if h2 : (G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) ≤
     gs1 * 1024 + (if h2 : ((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
   have h2_le : (if h2 : (G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) < 1024 := by
     split_ifs with h2
     · have := hG0_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2)); omega
     · omega
   have h2s_le : (if h2 : ((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) < 1024 := by
     split_ifs with h2
     · have := hG0s_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2)); omega
     · omega
   have : g1 ≤ gs1 := by omega
   omega
 have hmin2_sym : ∀ (hG : G0.Nonempty) (hG2 : (G0.erase (G0.min' hG)).Nonempty),
     symKey π (G0.min' hG) = G0.min' hG → (G0.erase (G0.min' hG)).min' hG2 ∈ allKeys →
     (G0.erase (G0.min' hG)).min' hG2 ≤ symKey π ((G0.erase (G0.min' hG)).min' hG2) := by
   intro hG hG2 hfp hg2_all
   set g1 := G0.min' hG
   set g2 := (G0.erase g1).min' hG2
   have hGs : (G0.image (symKey π)).Nonempty := hG.image _
   set gs1 := (G0.image (symKey π)).min' hGs
   have hgs1_le : gs1 ≤ g1 := by rw [← hfp]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hG))
   have h2_lt : g2 < 512 := hG0_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ hG2))
   have h2s_le : (if h2 : ((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) < 1024 := by
     split_ifs with h2
     · have := hG0s_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2)); omega
     · omega
   unfold zd0 at hsc_sym
   rw [dite_eq_left hG, dite_eq_left hGs] at hsc_sym
   dsimp only at hsc_sym
   change g1 * 1024 + (if h2 : (G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) ≤
     gs1 * 1024 + (if h2 : ((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
   rw [dite_eq_left hG2] at hsc_sym
   change g1 * 1024 + g2 ≤ gs1 * 1024 + (if h2 : ((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
   have hgs1_eq : gs1 = g1 := by omega
   have hg2_mem : g2 ∈ G0 ∧ g2 ≠ g1 := by
     have hm := Finset.min'_mem _ hG2; rw [Finset.mem_erase] at hm; exact ⟨hm.2, hm.1⟩
   have hsg2_ne : symKey π g2 ≠ gs1 := by
     rw [hgs1_eq]; intro eq
     have := congrArg (symKey π) eq
     rw [hsymKey_inv g2 hg2_all, hfp] at this
     exact hg2_mem.2 this
   have hsg2_mem : symKey π g2 ∈ (G0.image (symKey π)).erase gs1 :=
     Finset.mem_erase.2 ⟨hsg2_ne, Finset.mem_image_of_mem _ hg2_mem.1⟩
   have hGs2 : ((G0.image (symKey π)).erase gs1).Nonempty := ⟨symKey π g2, hsg2_mem⟩
   rw [dite_eq_left hGs2] at hsc_sym
   have hle_gs2 := Finset.min'_le _ _ hsg2_mem
   omega
 simp only [mFullSym, zaf, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hM
 have hM_ph2 : ∀ k1 ∈ allKeys, (∃ hG : G0.Nonempty, k1 = G0.min' hG) → ∃ p ∈ M, hb p.h1 k1 = true ∧ Nat.beq p.ph2 1 = true := by
   rintro k1 hk1 ⟨hG, rfl⟩
   have hle := hmin1_sym hG
   rcases hM _ hk1 with (hblt | ⟨p, hpM, ⟨⟨⟨h1, _⟩, h2⟩, _⟩, _⟩) | ⟨⟨p, hpM, h1, h2⟩, _⟩
   · have := Nat.le_of_ble_eq_true hblt; omega
   · exact ⟨p, hpM, h1, h2⟩
   · exact ⟨p, hpM, h1, h2⟩
 have hM_k2_ph3 : ∀ k1 ∈ allKeys, ∀ k2 ∈ allKeys, k1 < k2 →
     (∃ hG : G0.Nonempty, k1 = G0.min' hG ∧ ∃ hG2 : (G0.erase k1).Nonempty, k2 = (G0.erase k1).min' hG2) →
     ∃ p ∈ M, hb p.h1 k1 = true ∧ hb p.h2 k2 = true ∧ Nat.beq p.ph3 1 = true := by
   rintro k1 hk1 k2 hk2 hlt12 ⟨hG, rfl, hG2, rfl⟩
   have hle1 := hmin1_sym hG
   rcases hM _ hk1 with (hblt | ⟨p, hpM, ⟨⟨⟨h1, h2⟩, _⟩, _⟩, h4⟩) | ⟨_, h2⟩
   · have := Nat.le_of_ble_eq_true hblt; omega
   · exact ⟨p, hpM, h1, by rw [Nat.eq_of_beq_eq_true h2]; exact hb_FF _ hk2, h4⟩
   · rcases h2 _ hk2 with ((hble | ⟨hfpb, hblt2⟩) | hu2) | ⟨⟨p, hpM, ⟨h1, h2'⟩, h4⟩, _⟩
     · have := Nat.le_of_ble_eq_true hble; omega
     · have hfp := Nat.eq_of_beq_eq_true hfpb
       have hlt2 := Nat.le_of_ble_eq_true hblt2
       have hle2 := hmin2_sym hG hG2 hfp hk2
       omega
     · obtain ⟨p, hpM, h1, h2', _, h4⟩ := zcz hu2
       exact ⟨p, hpM, h1, h2', h4⟩
     · exact ⟨p, hpM, h1, h2', h4⟩
 have hM_k3 : ∀ k1 ∈ allKeys, ∀ k2 ∈ allKeys, ∀ k3 ∈ allKeys, k1 < k2 → k2 < k3 →
     (∃ hG : G0.Nonempty, k1 = G0.min' hG ∧ ∃ hG2 : (G0.erase k1).Nonempty, k2 = (G0.erase k1).min' hG2) →
     ∃ p ∈ M, hb p.h1 k1 = true ∧ hb p.h2 k2 = true ∧ ((Nat.beq p.h3 FF = true ∧ Nat.beq p.ph3 1 = true) ∨ hb p.h3 k3 = true) := by
   rintro k1 hk1 k2 hk2 k3 hk3 hlt12 hlt23 ⟨hG, rfl, hG2, rfl⟩
   have hle1 := hmin1_sym hG
   rcases hM _ hk1 with (hblt | ⟨p, hpM, ⟨⟨⟨h1, h2⟩, _⟩, h3⟩, h4⟩) | ⟨_, h2⟩
   · have := Nat.le_of_ble_eq_true hblt; omega
   · exact ⟨p, hpM, h1, by rw [Nat.eq_of_beq_eq_true h2]; exact hb_FF _ hk2, Or.inl ⟨h3, h4⟩⟩
   · rcases h2 _ hk2 with ((hble | ⟨hfpb, hblt2⟩) | hu2) | ⟨_, h3⟩
     · have := Nat.le_of_ble_eq_true hble; omega
     · have hfp := Nat.eq_of_beq_eq_true hfpb
       have hlt2 := Nat.le_of_ble_eq_true hblt2
       have hle2 := hmin2_sym hG hG2 hfp hk2
       omega
     · obtain ⟨p, hpM, h1, h2', h3, h4⟩ := zcz hu2
       exact ⟨p, hpM, h1, h2', Or.inl ⟨h3, h4⟩⟩
     · rcases h3 _ hk3 with hble3 | hu3
       · have := Nat.le_of_ble_eq_true hble3; omega
       · obtain ⟨p, hpM, h1, h2', h3'⟩ := hb_lorH3 hu3
         exact ⟨p, hpM, h1, h2', Or.inr h3'⟩
 have hl0 : Live Z0 mz tm k0 S0 := hlG0.toZ0
 have hS0_min : ∀ r < k0, ¬ Sol Z0 mz tm r (C mz S0) := fun r hr hs' =>
   hk0_min r hr (hs'.mono le_rfl (zd2 hS0_WZ))
 have hT_mz : tm &&& mz = tm := by change (T &&& mz) &&& mz = T &&& mz; rw [Nat.and_assoc, Nat.and_self]
 have hprop := Min.proper hT_mz hT0 hT1 hS0_sub_mz ⟨hl0, hS0_min⟩
 have hS0_card2 : 2 ≤ S0.card := by
   by_contra hc
   have hpos : 0 < S0.card := by cases hl0 <;> simp
   have hcard1 : S0.card = 1 := by omega
   obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.1 hcard1
   have hsol0 : Sol Z0 mz tm 0 (C mz (WZ mz)) := by
     cases hl0 with
     | stop => exact .done (zbp _ _ (hS0_WZ (by simp)))
     | @bi k2 d a b U hab _ _ =>
       have ha : a ∈ ({x} : Finset ℕ) := by rw [← hx_eq]; simp
       have hb : b ∈ ({x} : Finset ℕ) := by rw [← hx_eq]; simp
       simp at ha hb; exact absurd (ha.trans hb.symm) hab
   have hk0_zero : k0 = 0 := by by_contra hne; exact hk0_min 0 (by omega) hsol0
   subst hk0_zero
   cases hl0 with
   | stop => obtain ⟨w, hw, he⟩ := hS0_WZ (by simp : tm ∈ ({tm} : Finset ℕ)); exact hraw w hw he
 set mode := Nat.blt (za0 fm).length (za0 tm).length
 set dom := bif mode then tm else fm
 set P := Q.map Prod.fst
 set g := pL (Q.map fun _ => 32)
 set v := avl mode dom P mz rawP
 have hXctx : Ctx mode dom mz tm fm g P := by
   refine ⟨hmz, rfl, rfl, rfl, hT0, hT1, ?_, ?_⟩
   · intro j hj; rw [List.length_map] at hj
     have hget : P.getD j 0 = (Q[j]).1 := by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
     rw [hget]; have hmem : Q[j] ∈ Q := List.getElem_mem hj
     have hsub := hQsub _ hmem; have himp := hQimp _ hmem
     have hTeq : tm &&& (Q[j]).1 = T &&& (Q[j]).1 := by change (T &&& mz) &&& (Q[j]).1 = _; rw [Nat.and_assoc, Nat.and_comm mz, hsub]
     rw [hTeq]; exact ⟨hsub, himp.1, himp.2.1⟩
   · change pL (Q.map fun _ => 32) = _
     rw [pL_pk, List.length_map, List.length_map]
     refine zbs fun j hj => ?_
     rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
 obtain ⟨hv_srt, hv_mem, hv_cov⟩ := avl_spec mode dom P mz rawP
 have hv_nd : (v.map W.tt).Nodup := by
   change (v.map W.tt).Pairwise (· ≠ ·); rw [List.pairwise_map]; exact hv_srt.imp fun h => ne_of_gt h
 let r := v.filter (fun w => decide (w.tt ∈ S0))
 have hr_sub : r.Sublist v := List.filter_sublist
 have hr_rep : Rep r S0 := by
   refine ⟨hv_nd.sublist (hr_sub.map _), Finset.ext fun x => ?_⟩
   simp only [r, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
   constructor
   · rintro ⟨w, ⟨_, hS⟩, rfl⟩; exact hS
   · intro hx; obtain ⟨w0, hw0, rfl⟩ := hS0_WZ hx
     have h0 : w0 &&& mz ≠ 0 := fun e => hprop.1 (e ▸ hx)
     have h1 : w0 &&& mz ≠ mz := fun e => hprop.2 (e ▸ hx)
     obtain ⟨w, hwv, htt⟩ := hv_cov w0 hw0 h0 h1
     exact ⟨w, ⟨hwv, htt.symm ▸ hx⟩, htt⟩
 let b : ℕ → ℕ := fun j => K - (Q.getD j (0, 0)).2
 have hb31 : ∀ j < P.length, b j ≤ 31 := fun j _ => by simp only [b]; omega
 have hcl : Cl P tm K b S0 := by
   intro j hj q hq hsol'
   rw [List.length_map] at hj
   have hgetP : P.getD j 0 = (Q[j]).1 := by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
   have hgetQ : (Q.getD j (0, 0)).2 = (Q[j]).2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
   rw [hgetP] at hsol'; simp only [b, hgetQ] at hq
   have hmem : Q[j] ∈ Q := List.getElem_mem hj
   have hsub := hQsub _ hmem; have himp := hQimp _ hmem
   have hTeq : tm &&& (Q[j]).1 = T &&& (Q[j]).1 := by change (T &&& mz) &&& (Q[j]).1 = _; rw [Nat.and_assoc, Nat.and_comm mz, hsub]
   have hIm_sub : Im (Q[j]).1 S0 ⊆ WZ (Q[j]).1 := by
     rintro y ⟨x, hx, rfl⟩; obtain ⟨w, hw, rfl⟩ := hS0_WZ hx
     exact ⟨w, hw, by dsimp only; rw [Nat.and_assoc, Nat.and_comm mz, hsub]⟩
   rw [hTeq] at hsol'; exact himp.2.2 q (by omega) (hsol'.mono le_rfl (zd2 hIm_sub))
 have hv_wok : ∀ w ∈ v, WOk P w := fun w hw => by obtain ⟨x, _, rfl⟩ := hv_mem w hw; exact mkW_ok mode dom P mz (x &&& mz)
 have hr_cnt : ∀ j < P.length, cnt r j ≤ b j :=
   cnt_le hXctx hr_rep (fun w hw => hv_wok w (hr_sub.subset hw)) hcl ⟨hl0, hS0_min⟩ hk0_le
 have hr_len : r.length = S0.card := hr_rep.card.symm
 have hr_st : StOk mode dom mz P tm K (pk P.length (fun j => 32 + b j - cnt r j)) r S0 := by
   refine ⟨hr_rep, fun w hw => ?_, fun w hw => ?_, fun w hw => hv_wok w (hr_sub.subset hw), b, hb31, hcl, rfl⟩
   · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); change (x &&& mz) &&& mz = x &&& mz; rw [Nat.and_assoc, Nat.and_self]
   · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
 have hr_cod : ∀ w ∈ r, w.r = rIdx mz w.tt := fun w hw => by obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
 have hallR : ∀ x ∈ S0, rIdx mz x ≠ 0 := fun x hx => (zck mz x).2 (hS0_WZ hx)
 have hmW : ∀ r' < k0, ¬ Sol Z0 mz tm r' (C mz ({x | rIdx mz x ≠ 0} ∪ (S0 : Set ℕ))) := by
   intro r' hr' hs'; refine hk0_min r' hr' (hs'.mono le_rfl (zd2 ?_))
   rintro x (hx | hx); exact (zck mz x).1 hx; exact hS0_WZ hx
 have hB_eq : pL (Q.map fun e => 32 + (K - e.2)) = pk P.length (fun j => 32 + b j - cnt [] j) := by
   rw [pL_pk, List.length_map, List.length_map]; refine zbs fun j hj => ?_
   rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
   simp only [b, cnt, List.map_nil, List.sum_nil, Nat.sub_zero]
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
 have hS0_sub_V : S0 ⊆ (v.map W.tt).toFinset := fun x hx => by
   obtain ⟨w, hwr, rfl⟩ := hr_rep.mem.1 hx
   exact List.mem_toFinset.2 (List.mem_map_of_mem (hr_sub.subset hwr))
 have hv_covTF : ∀ t f, TF tm fm t f → ∃ w ∈ (v.map W.tt).toFinset, Sep w t f := fun t f htf => by
   obtain ⟨u, huS, hsep⟩ := hl0.cov htf.1 (za5 hXctx.htm (hXctx.hfm ▸ htf.2))
   exact ⟨u, hS0_sub_V huS, hsep⟩
 have hv_aux : ∀ w ∈ v, w.aux = zai mode (bif mode then tm else fm) w.tt := fun w hw => by
   obtain ⟨x, _, rfl⟩ := hv_mem w hw; rfl
 have hv_repV : Rep v (v.map W.tt).toFinset := ⟨hv_nd, rfl⟩
 have htop : ∀ p ∈ M, topC mode dom tm fm g K p.h1 p.h2 p.ph2 p.h3 p.ph3 (bif mode then za0 fm else za0 tm) (pk P.length (fun j => 32 + b j - cnt r j)) r = false := by
   intro p hp; have hc := hchk p hp; unfold chk at hc
   have hb0 : Nat.beq tm 0 = false := beq_f hT0
   have hb1 : Nat.beq tm mz = false := beq_f hT1
   have hhit : zc8 rawP mz tm = false := by
     cases h' : zc8 rawP mz tm
     · rfl
     · exfalso; obtain ⟨w, hw, he⟩ := zff h'; exact hraw w hw he
   change Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool)
         (frcW v fun v => frcL (bif mode then za0 fm else za0 tm) fun bits =>
           st dom fun dom => st tm fun tm => st fm fun fm => st g fun g => st (pL (Q.map fun e => 32 + (K - e.2))) fun B =>
             zan mode dom bits v fun xs =>
               zam g K xs 0 B (fun z acc => topC mode dom tm fm g K p.h1 p.h2 p.ph2 p.h3 p.ph3 bits z acc))
         true (zc8 rawP mz tm))
       true (Nat.beq tm mz))
     true (Nat.beq tm 0) = false at hc
   rw [bR, bR, bR, hb0, hb1, hhit, Bool.cond_false, Bool.cond_false, Bool.cond_false,
       frcW_eq, frcL_eq, zaf, zaf, zaf, zaf, zaf, hB_eq] at hc
   obtain ⟨xsV, hxsV, hmapV, hxokV⟩ := zas hXctx.hmz hXctx.htm hXctx.hfm mode hv_repV hv_aux hv_covTF _
   rw [hxsV] at hc
   have hxsV_nd : (xsV.map (fun e => e.w.tt)).Nodup := by
     have : xsV.map (fun e => e.w.tt) = v.map W.tt := by rw [← hmapV, List.map_map]; rfl
     rw [this]; exact hv_nd
   have hessV : ∀ e ∈ xsV, e.x ≠ 0 → e.w ∈ r := fun e he hex => by
     have hex_bit : ∃ t, e.x.testBit t = true := by
       by_contra hall; push Not at hall
       exact hex (Nat.eq_of_testBit_eq fun t => by rw [Nat.zero_testBit]; cases h : e.x.testBit t; rfl; exact absurd h (hall t))
     obtain ⟨t, ht⟩ := hex_bit
     obtain ⟨i, htf, huq⟩ := ((hxokV e he).1 t).1 ht
     obtain ⟨u, huS, hsep⟩ := hl0.cov htf.1 (za5 hXctx.htm (hXctx.hfm ▸ htf.2))
     have hue : u = e.w.tt := by by_contra hne; exact huq.2 u (hS0_sub_V huS) hne hsep
     obtain ⟨w, hwr, hwt⟩ := hr_rep.mem.1 (hue ▸ huS)
     have hev : e.w ∈ v := hmapV ▸ List.mem_map_of_mem he
     have hwv : w ∈ v := hr_sub.subset hwr
     have hwe : w = e.w := zb6 hv_nd w hwv e.w hev hwt
     exact hwe ▸ hwr
   have hsz := Min.size ⟨hl0, hS0_min⟩
   have hres := zdj hXctx.hg xsV 0 b [] _ (fun e he => hv_wok e.w (hmapV ▸ List.mem_map_of_mem he)) hb31 hc r
     (hmapV.symm ▸ hr_sub) hessV hxsV_nd (by omega) (by omega) (fun j hj => by simpa [cnt] using hr_cnt j hj)
   simpa [cnt] using hres
 exact zeh hXctx (ze6 mz) (by decide) (rIdx_inj mz) hM_ne hM_ph2 hM_k2_ph3 hM_k3 htop hr_st hr_cod hallR hk0_le hlG0 hmW
lemma rawP_lt : ∀ w ∈ rawP, w < 2 ^ za1 := by decide
lemma zc2 {x : ℕ} (hx : x < 2 ^ za1) : za3 id x = x := by
 apply Nat.eq_of_testBit_eq; intro k
 rw [zaa (σ := id) (fun _ h => h) (fun _ _ => rfl)]
 by_cases hk : k < za1
 · rw [ite_eq_left hk]; rfl
 · rw [ite_eq_right hk]
   exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm
theorem imp_of_chk {Q : List (ℕ × ℕ)} {mz K : ℕ} {M : List Shard}
   (hmz : mz < 2 ^ za1) (hK31 : K ≤ 31)
   (hQsub : ∀ e ∈ Q, e.1 &&& mz = e.1)
   (hQimp : ∀ e ∈ Q, Imp e.1 e.2)
   (hM : mFull M = true)
   (hchk : ∀ p ∈ M, chk Q mz K p.h1 p.h2 p.ph2 p.h3 p.ph3 = false) :
   Imp mz (K + 1) := by
 have hMne : M ≠ [] := by rintro rfl; exact absurd hM (by decide)
 exact imp_of_chk_sym (σ := id) (π := id) (fun i => i.isLt) (fun _ => rfl) hmz hK31
   (zc2 hmz) (zc2 (lt_of_le_of_lt Nat.and_le_right hmz))
   (fun w hw => by rw [zc2 (rawP_lt w hw)]; exact hw)
   rfl (fun _ => rfl) (fun i => Nat.le_of_lt_succ i.isLt)
   (fun w _ => by rw [zc2 (lt_of_le_of_lt Nat.and_le_right hmz)]; rfl)
   hQsub hQimp hMne hM hchk
end Soundness
section Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def bit (k : ℕ) (z : ℕ) : Bool := z.testBit k
def step (w : List Bool) (g : Gate) : List Bool :=
 w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
lemma read_bit (w : List ℕ) (i k : ℕ) :
   (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
 by_cases h : i < w.length
 · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
 · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h), bit]
def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2
def zdk (w : List ℕ) (g : Gate) : ℕ := match g.op with
 | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) FULL
 | .or  => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
 | _    => 0
lemma zep (k : ℕ) (hk : k < za1) : FULL.testBit k = true := by
 have h : ∀ j : Fin za1, FULL.testBit j.val = true := by decide
 exact h ⟨k, hk⟩
lemma zd1 (k : ℕ) (hk : za1 ≤ k) : FULL.testBit k = false := by
 have hlt : FULL < 2 ^ za1 := by decide
 exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk))
lemma action_sub (w : List ℕ) (g : Gate) (hg : legal g) (hw : ∀ u ∈ w, u &&& FULL = u) :
   zdk w g &&& FULL = zdk w g := by
 have hget : ∀ i, w.getD i 0 &&& FULL = w.getD i 0 := fun i => by
   by_cases h : i < w.length
   · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
   · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; simp
 obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
 change op = .and ∨ op = .or at hop; change args.length ≤ 2 at cap
 rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
 all_goals rcases hop with rfl | rfl <;> simp only [zdk, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons, Nat.or_zero, Nat.zero_and, Nat.and_self]
 · rw [hget i, hget i]
 · exact hget i
 · apply Nat.eq_of_testBit_eq; intro k
   have hi := congrArg (fun n => n.testBit k) (hget i)
   have hj := congrArg (fun n => n.testBit k) (hget j)
   simp only [Nat.testBit_and] at hi hj ⊢; cases FULL.testBit k <;> simp_all
 · exact (zbz true (w.getD i 0) (w.getD j 0) FULL).trans (by rw [hget i, hget j]; rfl)
lemma zfg (w : List ℕ) (g : Gate) (hg : legal g) (k : ℕ) (hk : k < za1) :
   step (w.map (bit k)) g = (w ++ [zdk w g]).map (bit k) := by
 obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
 change op = .and ∨ op = .or at hop; change args.length ≤ 2 at cap
 rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
 all_goals rcases hop with rfl | rfl <;>
   simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
   simp only [zdk, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
     List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
     Bool.or_false, bit, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, zep k hk]
lemma compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g) (hTsub : T &&& FULL = T)
   (w : List ℕ) (S : Set ℕ) (h0 : 0 ∈ S) (hF : FULL ∈ S)
   (hw : ∀ u ∈ w, u ∈ S ∧ u &&& FULL = u)
   (he : ∀ k < za1, (gs.foldl step (w.map (bit k))).getD out false = T.testBit k) :
   Sol Z0 FULL T gs.length S := by
 induction gs generalizing w S with
 | nil =>
   have hv : w.getD out 0 = T := by
     have hout_sub : w.getD out 0 &&& FULL = w.getD out 0 := by
       by_cases h : out < w.length
       · exact (hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])).2
       · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; simp
     apply Nat.eq_of_testBit_eq; intro k
     by_cases hk : k < za1
     · simpa only [List.foldl_nil, read_bit, bit] using he k hk
     · have h1 : (w.getD out 0).testBit k = false := by
         rw [← hout_sub, Nat.testBit_and, zd1 k (by omega), Bool.and_false]
       have h2 : T.testBit k = false := by
         rw [← hTsub, Nat.testBit_and, zd1 k (by omega), Bool.and_false]
       rw [h1, h2]
   refine .done ?_
   rw [← hv]
   by_cases h : out < w.length
   · exact (hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])).1
   · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; exact h0
 | cons g gs ih =>
   let z := zdk w g
   have hgl := hg g (by simp)
   have hget : ∀ i, w.getD i 0 ∈ S ∧ w.getD i 0 &&& FULL = w.getD i 0 := fun i => by
     by_cases h : i < w.length
     · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
     · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; exact ⟨h0, by simp⟩
   have hz_sub : z &&& FULL = z := action_sub w g hgl (fun u hu => (hw u hu).2)
   have hnext : ∀ k < za1, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = T.testBit k := fun k hk => by
     simpa only [List.foldl_cons, zfg w g hgl k hk] using he k hk
   have cont : ∀ {S' : Set ℕ}, S ⊆ S' → z ∈ S' → Sol Z0 FULL T gs.length S' := fun {S'} hsub hz' =>
     ih (fun t ht => hg t (by simp [ht])) (w ++ [z]) S' (hsub h0) (hsub hF) (fun u hu => by
       rcases List.mem_append.1 hu with hu | hu
       · exact ⟨hsub (hw u hu).1, (hw u hu).2⟩
       · rw [List.mem_singleton.1 hu]; exact ⟨hz', hz_sub⟩) hnext
   obtain ⟨opg, args⟩ := g; obtain ⟨hop, cap⟩ := hgl
   change opg = .and ∨ opg = .or at hop; change args.length ≤ 2 at cap
   rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
   · rcases hop with rfl | rfl
     · exact (cont subset_rfl hF).mono (Nat.le_succ _) subset_rfl
     · exact (cont subset_rfl h0).mono (Nat.le_succ _) subset_rfl
   · rcases hop with rfl | rfl
     · have hz_eq : z = w.getD i 0 := by
         change w.getD i 0 &&& FULL = w.getD i 0; exact (hget i).2
       exact (cont subset_rfl (hz_eq ▸ (hget i).1)).mono (Nat.le_succ _) subset_rfl
     · have hz_eq : z = w.getD i 0 := by
         change w.getD i 0 ||| 0 = w.getD i 0; simp
       exact (cont subset_rfl (hz_eq ▸ (hget i).1)).mono (Nat.le_succ _) subset_rfl
   · rcases hop with rfl | rfl
     · have hz_eq : z = op false (w.getD i 0) (w.getD j 0) := by
         change w.getD i 0 &&& (w.getD j 0 &&& FULL) = w.getD i 0 &&& w.getD j 0; rw [(hget j).2]
       exact .bi (d := false) (hget i).1 (hget j).1 (al0 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq]; simp))
     · have hz_eq : z = op true (w.getD i 0) (w.getD j 0) := by
         simp [z, zdk, op]
       exact .bi (d := true) (hget i).1 (hget j).1 (al0 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq]; simp))
lemma ze5 : ∀ (u : Fin NR) (v : Fin NC),
   rawP.map (bit (NC * u.val + v.val)) = PEqualNP.Represents.oneEach u v := by decide
lemma rawP_sub : ∀ w ∈ rawP, w &&& FULL = w := by decide
lemma T_sub : T &&& FULL = T := by decide
theorem no_rep (s : ℕ) (hi : Imp FULL (s + 1)) :
   ¬ (∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
     PEqualNP.Represents.Represents (fun (u : Fin NR) (v : Fin NC) => T.testBit (NC * u.val + v.val)) C) := by
 rintro ⟨Cir, hmono, hsize, hrep⟩
 have hg : ∀ g ∈ Cir.gates, legal g := fun g hgm => by
   obtain ⟨hop, hlen⟩ := hmono g hgm; exact ⟨by simpa using hop, hlen⟩
 have he : ∀ k < za1, (Cir.gates.foldl step (rawP.map (bit k))).getD Cir.output false = T.testBit k := by
   intro k hk
   have hu : k / NC < NR := by unfold NR NC za1 at *; omega
   have hv : k % NC < NC := Nat.mod_lt k (by decide)
   have hidx : NC * (k / NC) + k % NC = k := by unfold NC at *; omega
   have h := hrep ⟨k / NC, hu⟩ ⟨k % NC, hv⟩
   rw [← ze5 ⟨k / NC, hu⟩ ⟨k % NC, hv⟩] at h
   dsimp only at h
   rw [hidx] at h
   exact h
 have hw : ∀ u ∈ rawP, u ∈ C FULL (WZ FULL) ∧ u &&& FULL = u := fun u hu =>
   ⟨Or.inl ⟨u, hu, rawP_sub u hu⟩, rawP_sub u hu⟩
 have hsol := compile Cir.gates Cir.output hg T_sub rawP (C FULL (WZ FULL)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hw he
 have himp := hi.2.2 Cir.gates.length (by change Cir.gates.length ≤ s at hsize; omega)
 rw [T_sub] at himp
 exact himp hsol
end Bridge
def zdf : List Shard := [⟨FF, FF, 1, FF, 1⟩]
theorem zcb : mFull zdf = true := by decide +kernel
def zbw (i : ℕ) : ℕ := ([4, 1, 2, 3, 0, 5, 28, 25, 26, 27, 24, 29, 16, 13, 14, 15, 12, 17, 22, 19, 20, 21, 18, 23, 10, 7, 8, 9, 6, 11, 34, 31, 32, 33, 30, 35] : List ℕ).getD i i
def symPi (i : ℕ) : ℕ := ([0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12] : List ℕ).getD i i
theorem zaz : ∀ i : Fin za1, zbw i.val < za1 := by decide
theorem zat : ∀ i : Fin za1, zbw (zbw i.val) = i.val := by decide
theorem zaj : ∀ w ∈ rawP, za3 zbw w ∈ rawP := by decide
theorem zd9 : symPi 0 = 0 := by decide
theorem zby : ∀ i : Fin (MAXR + 1), symPi (symPi i.val) = i.val := by decide
theorem zci : ∀ i : Fin (MAXR + 1), symPi i.val ≤ MAXR := by decide
def q0 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s0part0 : chk q0 0x7df7c001f 10 FF FF 1 FF 1 = false := by decide +kernel
theorem s0 : Imp 0x7df7c001f 11 :=
 imp_of_chk (Q := q0) (M := zdf) (by decide) (by decide) (by decide)
   (by intro e he; cases he) zcb
   (by intro e he; simp only [zdf, List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact s0part0)
theorem s1 : Imp 0x7c07c07df 11 :=
 imp_sym (σ := zbw) zaz zat (by decide) (by decide) (by decide) (by decide) zaj s0
def q2 : List (Nat × Nat) := []
def h2_0 : Shard := ⟨0x3fc00000000000003ffc0000000cc000000cc000000cc000000cc0000000000, FF, 1, FF, 1⟩
def h2_1 : Shard := ⟨0x300000003c0000003f000000000000000030000000000000000300003fc000003fc030003fc03c003fc03f000000000, 0x300000003c0000003f000000000000003ff00000000000003fff00003fccc0003fccf0003fccfc003fccff000000000, 1, FF, 1⟩
def parts2 : List Shard := [h2_0, h2_1]
set_option maxRecDepth 32000 in
theorem complete2 : mFullSym symPi parts2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s2part0 : chk q2 0x1f7c07df 10 h2_0.h1 h2_0.h2 h2_0.ph2 h2_0.h3 h2_0.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s2part1 : chk q2 0x1f7c07df 10 h2_1.h1 h2_1.h2 h2_1.ph2 h2_1.h3 h2_1.ph3 = false := by decide +kernel
theorem s2 : Imp 0x1f7c07df 11 :=
 imp_of_chk_sym (σ := zbw) (π := symPi) (Q := q2) (M := parts2)
   zaz zat (by decide) (by decide) (by decide) (by decide) zaj
   zd9 zby zci (by decide) (by decide)
   (by intro e he; cases he) (by decide) complete2
   (by intro e he; simp only [parts2, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl; exact s2part0; exact s2part1)
def q3 : List (Nat × Nat) := []
def h3_0 : Shard := ⟨0x3fc00000000000003ffc0000000cc000000cc000000cc000000cc0000000000, FF, 1, FF, 1⟩
def h3_1 : Shard := ⟨0x300000003c0000003f000000000000000030000000000000000300003fc000003fc030003fc03c003fc03f000000000, 0x300000003c0000003f000000000000003ff00000000000003fff00003fccc0003fccf0003fccfc003fccff000000000, 1, FF, 1⟩
def parts3 : List Shard := [h3_0, h3_1]
set_option maxRecDepth 32000 in
theorem complete3 : mFullSym symPi parts3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s3part0 : chk q3 0x6db6c06db 10 h3_0.h1 h3_0.h2 h3_0.ph2 h3_0.h3 h3_0.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s3part1 : chk q3 0x6db6c06db 10 h3_1.h1 h3_1.h2 h3_1.ph2 h3_1.h3 h3_1.ph3 = false := by decide +kernel
theorem s3 : Imp 0x6db6c06db 11 :=
 imp_of_chk_sym (σ := zbw) (π := symPi) (Q := q3) (M := parts3)
   zaz zat (by decide) (by decide) (by decide) (by decide) zaj
   zd9 zby zci (by decide) (by decide)
   (by intro e he; cases he) (by decide) complete3
   (by intro e he; simp only [parts3, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl; exact s3part0; exact s3part1)
def q4 : List (Nat × Nat) := []
def h4_0 : Shard := ⟨0x3fc00000000000003ffc0000000cc000000cc000000cc000000cc0000000000, FF, 1, FF, 1⟩
def h4_1 : Shard := ⟨0x300000003c0000003f000000000000000030000000000000000300003fc000003fc030003fc03c003fc03f000000000, 0x300000003c0000003f000000000000003ff00000000000003fff00003fccc0003fccf0003fccfc003fccff000000000, 1, FF, 1⟩
def parts4 : List Shard := [h4_0, h4_1]
set_option maxRecDepth 32000 in
theorem complete4 : mFullSym symPi parts4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s4part0 : chk q4 0x5d75c05d7 10 h4_0.h1 h4_0.h2 h4_0.ph2 h4_0.h3 h4_0.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s4part1 : chk q4 0x5d75c05d7 10 h4_1.h1 h4_1.h2 h4_1.ph2 h4_1.h3 h4_1.ph3 = false := by decide +kernel
theorem s4 : Imp 0x5d75c05d7 11 :=
 imp_of_chk_sym (σ := zbw) (π := symPi) (Q := q4) (M := parts4)
   zaz zat (by decide) (by decide) (by decide) (by decide) zaj
   zd9 zby zci (by decide) (by decide)
   (by intro e he; cases he) (by decide) complete4
   (by intro e he; simp only [parts4, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl; exact s4part0; exact s4part1)
def q5 : List (Nat × Nat) := []
def h5_0 : Shard := ⟨0x3fc00000000000003ffc0000000cc000000cc000000cc000000cc0000000000, FF, 1, FF, 1⟩
def h5_1 : Shard := ⟨0x300000003c0000003f000000000000000030000000000000000300003fc000003fc030003fc03c003fc03f000000000, 0x300000003c0000003f000000000000003ff00000000000003fff00003fccc0003fccf0003fccfc003fccff000000000, 1, FF, 1⟩
def parts5 : List Shard := [h5_0, h5_1]
set_option maxRecDepth 32000 in
theorem complete5 : mFullSym symPi parts5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s5part0 : chk q5 0x75d740740 10 h5_0.h1 h5_0.h2 h5_0.ph2 h5_0.h3 h5_0.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s5part1 : chk q5 0x75d740740 10 h5_1.h1 h5_1.h2 h5_1.ph2 h5_1.h3 h5_1.ph3 = false := by decide +kernel
theorem s5 : Imp 0x75d740740 11 :=
 imp_of_chk_sym (σ := zbw) (π := symPi) (Q := q5) (M := parts5)
   zaz zat (by decide) (by decide) (by decide) (by decide) zaj
   zd9 zby zci (by decide) (by decide)
   (by intro e he; cases he) (by decide) complete5
   (by intro e he; simp only [parts5, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl; exact s5part0; exact s5part1)
def q6 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s6part0 : chk q6 0x3cf3c000f 9 FF FF 1 FF 1 = false := by decide +kernel
theorem s6 : Imp 0x3cf3c000f 10 :=
 imp_of_chk (Q := q6) (M := zdf) (by decide) (by decide) (by decide)
   (by intro e he; cases he) zcb
   (by intro e he; simp only [zdf, List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact s6part0)
theorem s7 : Imp 0x78078079e 10 :=
 imp_sym (σ := zbw) zaz zat (by decide) (by decide) (by decide) (by decide) zaj s6
def q8 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s8part0 : chk q8 0x79e78001e 9 FF FF 1 FF 1 = false := by decide +kernel
theorem s8 : Imp 0x79e78001e 10 :=
 imp_of_chk (Q := q8) (M := zdf) (by decide) (by decide) (by decide)
   (by intro e he; cases he) zcb
   (by intro e he; simp only [zdf, List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact s8part0)
theorem s9 : Imp 0x3c03c03cf 10 :=
 imp_sym (σ := zbw) zaz zat (by decide) (by decide) (by decide) (by decide) zaj s8
def q10 : List (Nat × Nat) := [(0x7df7c001f, 11), (0x7c07c07df, 11), (0x1f7c07df, 11), (0x6db6c06db, 11), (0x5d75c05d7, 11), (0x75d740740, 11), (0x3cf3c000f, 10), (0x78078079e, 10), (0x79e78001e, 10), (0x3c03c03cf, 10)]
def h10_0 : Shard := ⟨0x3f400000000000003dfc0000000c4000000cc00000044000000440000000000, FF, 1, FF, 1⟩
def h10_1 : Shard := ⟨0x8000000000000002000000000000000000000000080000000000000000000, FF, 1, FF, 1⟩
def h10_2 : Shard := ⟨0x80000000000000000000000080000000000, FF, 1, FF, 1⟩
def h10_3 : Shard := ⟨0x30000000340000003d000000000000000030000000000000000300003f4000003fc030003d403c003f401d000000000, 0x300000003c0000003f000000000000003ff00000000000003fff00003fccc0003fccf0003fccfc003fccff000000000, 1, FF, 1⟩
def h10_4 : Shard := ⟨0x8000000000000002000000000020000000000, 0x300000003c0000003f000000000000003ff00000000000003fff00003fccc0003fccf0003fccfc003fccff000000000, 1, FF, 1⟩
def h10_5 : Shard := ⟨0x80000000200000000000000000000000000000000000000000000000000000000800000008002000000000, 0x300000003c0000003f000000000000003ff00000000000003fff00003fccc0003fccf0003fccfc003fccff000000000, 1, FF, 1⟩
def h10_6 : Shard := ⟨0x800000000000, 0x800000000200000000000002020000028000000000000, 0, FF, 1⟩
def h10_7 : Shard := ⟨0x800000000000, 0x200000000000000000000000000000000000000000000000000000000a82000002000000000000, 1, FF, 1⟩
def h10_8 : Shard := ⟨0x800000000000, 0x300000003c0000003d0000003fc000003ff000003ffc00003f7f00003ffdc0003ffff0003d555c003d5000000000000, 0, FF, 1⟩
def h10_9 : Shard := ⟨0x800000000000, 0x8000000000000000000, 0, 0x200000000000000000000000000000000000000000200000000000000000000000000000000000, 1⟩
def h10_10 : Shard := ⟨0x800000000000, 0x8000000000000000000, 0, 0x300000003c0000003d0000003fc000003ff000003ffc00003fff00003ffdc0003ffff0003fff0000000000000000000, 0⟩
def h10_11 : Shard := ⟨0x8000000000000000000, 0x200000000000000220000000000000000000, 0, FF, 1⟩
def h10_12 : Shard := ⟨0x8000000000000000000, 0x80000000200000000000000088000000008000002800000000000000000000002800000000000000000000, 0, FF, 1⟩
def h10_13 : Shard := ⟨0x8000000000000000000, 0x30000000340000003d0000003fc00000377000003ff400003d7f00003ffdc0003ffff0003d5d0000000000000000000, 1, FF, 1⟩
def zf3 : List Shard := [h10_0, h10_1, h10_2, h10_3, h10_4, h10_5, h10_6, h10_7, h10_8, h10_9, h10_10, h10_11, h10_12, h10_13]
set_option maxRecDepth 32000 in
theorem complete10 : mFullSym symPi zf3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part0 : chk q10 0x7df7c07df 13 h10_0.h1 h10_0.h2 h10_0.ph2 h10_0.h3 h10_0.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part1 : chk q10 0x7df7c07df 13 h10_1.h1 h10_1.h2 h10_1.ph2 h10_1.h3 h10_1.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part2 : chk q10 0x7df7c07df 13 h10_2.h1 h10_2.h2 h10_2.ph2 h10_2.h3 h10_2.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part3 : chk q10 0x7df7c07df 13 h10_3.h1 h10_3.h2 h10_3.ph2 h10_3.h3 h10_3.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part4 : chk q10 0x7df7c07df 13 h10_4.h1 h10_4.h2 h10_4.ph2 h10_4.h3 h10_4.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part5 : chk q10 0x7df7c07df 13 h10_5.h1 h10_5.h2 h10_5.ph2 h10_5.h3 h10_5.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part6 : chk q10 0x7df7c07df 13 h10_6.h1 h10_6.h2 h10_6.ph2 h10_6.h3 h10_6.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part7 : chk q10 0x7df7c07df 13 h10_7.h1 h10_7.h2 h10_7.ph2 h10_7.h3 h10_7.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part8 : chk q10 0x7df7c07df 13 h10_8.h1 h10_8.h2 h10_8.ph2 h10_8.h3 h10_8.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part9 : chk q10 0x7df7c07df 13 h10_9.h1 h10_9.h2 h10_9.ph2 h10_9.h3 h10_9.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part10 : chk q10 0x7df7c07df 13 h10_10.h1 h10_10.h2 h10_10.ph2 h10_10.h3 h10_10.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part11 : chk q10 0x7df7c07df 13 h10_11.h1 h10_11.h2 h10_11.ph2 h10_11.h3 h10_11.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part12 : chk q10 0x7df7c07df 13 h10_12.h1 h10_12.h2 h10_12.ph2 h10_12.h3 h10_12.ph3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem s10part13 : chk q10 0x7df7c07df 13 h10_13.h1 h10_13.h2 h10_13.ph2 h10_13.h3 h10_13.ph3 = false := by decide +kernel
theorem s10 : Imp 0x7df7c07df 14 :=
 imp_of_chk_sym (σ := zbw) (π := symPi) (Q := q10) (M := zf3)
   zaz zat (by decide) (by decide) (by decide) (by decide) zaj
   zd9 zby zci (by decide) (by decide)
   (by intro e he; simp only [q10, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact s0; exact s1; exact s2; exact s3; exact s4; exact s5; exact s6; exact s7; exact s8; exact s9) (by decide) complete10
   (by intro e he; simp only [zf3, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact s10part0; exact s10part1; exact s10part2; exact s10part3; exact s10part4; exact s10part5; exact s10part6; exact s10part7; exact s10part8; exact s10part9; exact s10part10; exact s10part11; exact s10part12; exact s10part13)
theorem leaf : ¬ PEqualNP.Represents.RepSizeAtMost
   (fun (i j : Fin 6) => Nat.testBit 22954902082 (6 * i.val + j.val)) 13 := by
 have h : Imp FULL 14 := imp_inherit (by decide) (by decide) (by decide) s10
 exact no_rep 13 h
end L_meta_80317.Leaf
namespace L_meta_80317
def graph : Fin 6 → Fin 6 → Bool := (fun (u : Fin 6) (v : Fin 6) => (22954967618 : ℕ).testBit (6 * u.val + v.val) && decide (u ∈ ({0, 1, 3, 4, 5} : Finset (Fin 6))) && decide (v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6))))
theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 13 := by
 intro claim
 have eq : graph = (fun (i j : Fin 6) => Nat.testBit 22954902082 (6 * i.val + j.val)) := by
   funext i j
   exact (by decide : ∀ i j : Fin 6, graph i j = Nat.testBit 22954902082 (6 * i.val + j.val)) i j
 rw [eq] at claim
 exact Leaf.leaf claim
end L_meta_80317
open PEqualNP.CircuitLowerBounds in
theorem L_meta_80317 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22954967618 (6 * i.val + j.val)) C) := by
  rintro ⟨C, hm, -, hs, hr⟩
  obtain ⟨s', h1, h2⟩ := L_meta_80317.RI.induced 6 6 14
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22954967618 (6 * i.val + j.val))
    ({0, 1, 3, 4, 5} : Finset (Fin 6)) ({0, 1, 2, 3, 4} : Finset (Fin 6))
    (by decide) (by decide) (by decide) ⟨C, hm, hs, hr⟩
  have c1 : (Finset.univ.filter (fun a : Fin 6 => ∃ b : Fin 6,
      Nat.testBit 22954967618 (6 * a.val + b.val) = true ∧
      ∃ a' : Fin 6, Nat.testBit 22954967618 (6 * a'.val + b.val) = false)).card = 6 := by decide
  have c2 : (Finset.univ.filter (fun b : Fin 6 => ∃ a : Fin 6,
      Nat.testBit 22954967618 (6 * a.val + b.val) = true ∧
      ∃ b' : Fin 6, Nat.testBit 22954967618 (6 * a.val + b'.val) = false)).card = 5 := by decide
  have c3 : (({0, 1, 3, 4, 5} : Finset (Fin 6)).filter (fun a => ∃ b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
      Nat.testBit 22954967618 (6 * a.val + b.val) = true)).card = 5 := by decide
  have c4 : (({0, 1, 2, 3, 4} : Finset (Fin 6)).filter (fun b => ∃ a ∈ ({0, 1, 3, 4, 5} : Finset (Fin 6)),
      Nat.testBit 22954967618 (6 * a.val + b.val) = true)).card = 5 := by decide
  rw [c1, c2, c3, c4] at h2
  obtain ⟨D, hD1, hD2, hD3⟩ := h1
  exact L_meta_80317.main ⟨D, hD1, by omega, hD3⟩

namespace PNP124162Witness

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.or, [11, 10]⟩,
      ⟨GateOp.or, [13, 4]⟩,
      ⟨GateOp.or, [5, 14]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.or, [16, 2]⟩,
      ⟨GateOp.or, [15, 17]⟩,
      ⟨GateOp.and, [12, 18]⟩,
      ⟨GateOp.or, [16, 8]⟩,
      ⟨GateOp.and, [14, 20]⟩,
      ⟨GateOp.or, [19, 21]⟩,
      ⟨GateOp.and, [6, 5]⟩,
      ⟨GateOp.or, [22, 23]⟩,
      ⟨GateOp.or, [8, 10]⟩,
      ⟨GateOp.and, [1, 25]⟩,
      ⟨GateOp.or, [24, 26]⟩], 27⟩

theorem upper :
    ∃ C : Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) =>
        Nat.testBit 3469223224 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

end PNP124162Witness

namespace PNP124162

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private theorem readRow {n m} (u : Fin n) (v : Fin m) (i : Nat) (h : i<n) :
    (oneEach u v).getD i false = decide (i=u.val) := by
  simp only [oneEach]
  rw [List.getD_append _ _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem?_getD,h,Fin.ext_iff]

private theorem readCol {n m} (u : Fin n) (v : Fin m) (i : Nat) (h : n ≤ i) (h' : i < n + m) :
    (oneEach u v).getD i false = decide (i - n = v.val) := by
  simp only [oneEach]
  rw [List.getD_append_right _ _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem?_getD,show i-n<m by omega,Fin.ext_iff]

theorem transpose {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    RepSizeAtMost (fun v u => A u v) s := by
  obtain ⟨C,hm,hs,hr⟩ := h
  let φ (k : ℕ) := if k < n then m+k else if k < n+m then k-n else k
  let gs := C.gates.map fun g => ({op := g.op, inputs := g.inputs.map φ} : Gate)
  refine ⟨⟨gs,φ C.output⟩,?_,?_,?_⟩
  · intro g hg
    obtain ⟨old,mem,rfl⟩ := List.mem_map.mp hg
    simpa using hm old mem
  · simpa [Circuit.size,gs] using hs
  intro v u
  let W := oneEach u v
  let V := oneEach v u
  have hw : W.length = n+m := by simp [W,oneEach]
  have hv : V.length = m+n := by simp [V,oneEach]
  have shift (k i : ℕ) : φ i = V.length+k ↔ i=W.length+k := by
    rw [hv,hw]
    simp only [φ]
    split_ifs <;> omega
  have eq (i : ℕ) : W.getD i false = V.getD (φ i) false := by
    by_cases a : i<n
    · rw [show φ i = m+i by simp [φ,a],
        show W.getD i false = _ from readRow u v i a,
        show V.getD (m+i) false = _ from readCol v u (m+i) (by omega) (by omega)]
      simp
    · by_cases b : i<n+m
      · rw [show φ i = i-n by simp [φ,a,b],
          show W.getD i false = _ from readCol u v i (by omega) b,
          show V.getD (i-n) false = _ from readRow v u (i-n) (by omega)]
      · have ew : W.length ≤ i := by omega
        have ev : V.length ≤ i := by omega
        rw [show φ i = i by simp [φ,a,b],List.getD_eq_default _ _ ew,List.getD_eq_default _ _ ev]
  have same := L_lib_370_aux.run φ C.gates W V (fun k _ i => shift k i) eq C.output
  exact same.symm.trans (hr u v)

private def big (i j : Fin 6) : Bool := (3469223224 : Nat).testBit (6*i.val+j.val)
private def archived (i j : Fin 6) : Bool := (22954902082 : Nat).testBit (6*i.val+j.val)
private def R : Finset (Fin 6) := {0,1,3,4,5}
private def K : Finset (Fin 6) := {0,1,2,3,4}
private def pad (i j : Fin 6) : Bool := big i j && decide (i ∈ R) && decide (j ∈ K)
private def er : Fin 6 → Fin 6 := ![0,2,5,1,3,4]
private def ec : Fin 6 → Fin 6 := ![1,5,3,4,0,2]

theorem totalLower (C : Circuit) (hm : Monotone2 C)
    (hr : Represents (fun (i j : Fin 6) => Nat.testBit 3469223224 (6*i.val+j.val)) C) :
    16 ≤ C.size := by
  by_contra! tooSmall
  obtain ⟨s,rep,count⟩ := L_meta_80317.RI.induced 6 6 C.size big R K
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨C,hm,le_rfl,hr⟩
  have r1 : (Finset.univ.filter (fun a : Fin 6 => ∃ b : Fin 6, big a b = true ∧
      ∃ a' : Fin 6, big a' b = false)).card = 6 := by decide +kernel
  have c1 : (Finset.univ.filter (fun b : Fin 6 => ∃ a : Fin 6, big a b = true ∧
      ∃ b' : Fin 6, big a b' = false)).card = 6 := by decide +kernel
  have r2 : (R.filter (fun a => ∃ b ∈ K, big a b = true)).card = 5 := by decide +kernel
  have c2 : (K.filter (fun b => ∃ a ∈ R, big a b = true)).card = 5 := by decide +kernel
  rw [r1,c1,r2,c2] at count
  obtain ⟨G,hG,hsize,hrep⟩ := rep
  have base : RepSizeAtMost pad 13 := ⟨G,hG,by omega,hrep⟩
  let swapped : Fin 6 → Fin 6 → Bool := fun i j => pad j i
  have trans : RepSizeAtMost swapped 13 := transpose pad base
  have mapped := L_lib_370 6 6 6 6 13 swapped er ec
    (by decide +kernel) (by decide +kernel) trans
  have eq : (fun u v => swapped (er u) (ec v)) = archived := by
    funext i j
    exact (by decide +kernel : ∀ (i j : Fin 6), swapped (er i) (ec j) = archived i j) i j
  rw [eq] at mapped
  exact L_meta_80317.Leaf.leaf mapped

end PNP124162
end PEqualNP.Outside.V_meta_124162__k16

theorem PEqualNP.Outside.V_meta_124162__k16 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3469223224 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3469223224 (6 * i.val + j.val)) C →
  16 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124162__k16.PNP124162Witness.upper, fun C hm _ hr => PEqualNP.Outside.V_meta_124162__k16.PNP124162.totalLower C hm hr⟩
