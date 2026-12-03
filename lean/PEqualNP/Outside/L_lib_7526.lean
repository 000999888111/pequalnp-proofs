import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7526_aux

lemma add_one_cast (n : ℕ) (j : Fin (n+2)) :
    (j.castSucc : Fin (n+3)) + 1 = j.succ := by
  apply Fin.ext
  exact Fin.val_add_one_of_lt' (by change j.val + 1 < n+3; have := j.isLt; omega)

lemma add_one_last (n : ℕ) : Fin.last (n+2) + 1 = 0 := by
  apply Fin.ext
  change (n+2+1) % (n+3) = 0
  exact Nat.mod_self _

def foldPrefix {A B : Type} (f : A → B → A) (s : A) :
    (k : ℕ) → (Fin k → B) → A
  | 0, _ => s
  | k+1, v => f (foldPrefix f s k (v ∘ Fin.castSucc)) (v (Fin.last k))

lemma prefix_fold {A B : Type} (f : A → B → A) (s : A) (k : ℕ) (v : Fin k → B) :
    foldPrefix f s k v = (List.ofFn v).foldl f s := by
  induction k with
  | zero => simp [foldPrefix]
  | succ k ih =>
    rw [foldPrefix, List.ofFn_succ', List.concat_eq_append, List.foldl_concat, ih]
    rfl

def sheets {A B : Type} (n : ℕ) (v : Fin (n+3) → B) (f : A → B → A)
    (s : A) (j : Fin (n+3)) : A :=
  foldPrefix f s j.val (fun i => v ⟨i.val, i.isLt.trans j.isLt⟩)

lemma sheets_zero {A B : Type} (n : ℕ) (v : Fin (n+3) → B) (f : A → B → A) (s : A) :
    sheets n v f s 0 = s := rfl

lemma sheets_succ {A B : Type} (n : ℕ) (v : Fin (n+3) → B) (f : A → B → A) (s : A)
    (j : Fin (n+2)) :
    sheets n v f s j.succ = f (sheets n v f s j.castSucc) (v j.castSucc) := rfl

lemma sheets_last {A B : Type} (n : ℕ) (v : Fin (n+3) → B) (f : A → B → A) (s : A) :
    f (sheets n v f s (Fin.last (n+2))) (v (Fin.last (n+2))) =
      (List.ofFn v).foldl f s := by
  rw [← prefix_fold]
  rfl

lemma fin_walk_ind (n : ℕ) (P : Fin (n+3) → Prop) (h0 : P 0)
    (hs : ∀ j : Fin (n+2), P j.castSucc → P j.succ) (j : Fin (n+3)) : P j :=
  Fin.induction h0 hs j

lemma count_walks (n : ℕ) {V : Type} [Fintype V] (step : V → V → Prop)
    (arc : (Bool × Fin (n+3)) ↪ V) (f : V → ZMod 3 → ZMod 3)
    (ho : ∀ (d : Bool) (j : Fin (n+2)) (v : V),
      step (arc (d, j.castSucc)) v ↔ v = arc (d, j.succ))
    (hi : ∀ (d : Bool) (j : Fin (n+2)) (v : V),
      step v (arc (d, j.succ)) ↔ v = arc (d, j.castSucc))
    (hl : ∀ d : Bool, step (arc (d, Fin.last (n+2))) (arc (d, 0))) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ((Finset.univ : Finset (Fin (n+3) → V × ZMod 3)).filter (fun w =>
      (∃ (i : Fin (n+3)) (d : Bool) (j : Fin (n+3)), (w i).1 = arc (d, j)) ∧
      ∀ i : Fin (n+3), step (w i).1 (w (i+1)).1 ∧
        (w (i+1)).2 = f (w i).1 (w i).2)).card =
    (n+3) * ∑ d : Bool, ((Finset.univ : Finset (ZMod 3)).filter (fun s =>
      (List.ofFn (fun j : Fin (n+3) => arc (d,j))).foldl (fun x v => f v x) s = s)).card := by
  let : ∀ p : Prop, Decidable p := Classical.propDecidable
  let v (d : Bool) (j : Fin (n+3)) := arc (d,j)
  let F (d : Bool) (s : ZMod 3) : Prop :=
    (List.ofFn (v d)).foldl (fun x a => f a x) s = s
  let W (w : Fin (n+3) → V × ZMod 3) : Prop :=
    (∃ (i : Fin (n+3)) (d : Bool) (j : Fin (n+3)), (w i).1 = v d j) ∧
    ∀ i, step (w i).1 (w (i+1)).1 ∧ (w (i+1)).2 = f (w i).1 (w i).2
  let sh (d : Bool) := sheets n (v d) (fun x a => f a x)
  have next_pos (r : Fin (n+3)) (j : Fin (n+2)) :
      r + j.castSucc + 1 = r + j.succ := by rw [add_assoc, add_one_cast]
  have next_end (r : Fin (n+3)) : r + Fin.last (n+2) + 1 = r := by
    rw [add_assoc, add_one_last, add_zero]
  let build (r : Fin (n+3)) (d : Bool) (s : ZMod 3) (i : Fin (n+3)) :=
    (v d (i-r), sh d s (i-r))
  have build_at (r : Fin (n+3)) (d : Bool) (s : ZMod 3) (j : Fin (n+3)) :
      build r d s (r+j) = (v d j, sh d s j) := by
    simp [build, add_comm r]
  have build_root (r : Fin (n+3)) (d : Bool) (s : ZMod 3) :
      build r d s r = (v d 0, s) := by simp [build, sh, sheets_zero]
  have build_ok (r : Fin (n+3)) (d : Bool) (s : ZMod 3) (hs : F d s) :
      W (build r d s) := by
    refine ⟨⟨r,d,0,congrArg Prod.fst (build_root r d s)⟩, ?_⟩
    intro i
    have e : r + (i-r) = i := by rw [add_comm r, sub_add_cancel]
    rw [← e]
    generalize i-r = j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [next_end, build_at, build_root]
      exact ⟨hl d, (sheets_last n (v d) (fun x a => f a x) s).trans hs |>.symm⟩
    · rw [next_pos, build_at, build_at]
      exact ⟨(ho d _ _).2 rfl, sheets_succ n (v d) (fun x a => f a x) s j⟩
  let emb : (Fin (n+3) × (Σ d : Bool, {s : ZMod 3 // F d s})) → {w // W w} :=
    fun p => ⟨build p.1 p.2.1 p.2.2.val, build_ok p.1 p.2.1 _ p.2.2.property⟩
  have inj : Function.Injective emb := by
    rintro ⟨r, d, s⟩ ⟨r', d', s'⟩ e
    have h := congrFun (congrArg Subtype.val e) r
    change build r d s.val r = build r' d' s'.val r at h
    rw [build_root] at h
    have hp : (d, (0 : Fin (n+3))) = (d', r-r') :=
      arc.injective (congrArg Prod.fst h)
    have hd : d = d' := congrArg Prod.fst hp
    have hr : r = r' := sub_eq_zero.mp (congrArg Prod.snd hp).symm
    subst r'
    subst d'
    rw [build_root] at h
    have hss : s = s' := Subtype.ext (congrArg Prod.snd h)
    subst s'
    rfl
  have surj : Function.Surjective emb := by
    rintro ⟨w, hw⟩
    obtain ⟨i,d,j,hj⟩ := hw.1
    let r := i-j
    have back : ∀ k : Fin (n+3), (w (r+k)).1 = v d k → (w r).1 = v d 0 := by
      apply fin_walk_ind n
      · simp only [add_zero]; exact id
      · intro k ih hk
        apply ih
        have h := (hw.2 (r+k.castSucc)).1
        rw [next_pos, hk] at h
        exact (hi d k _).1 h
    have hroot := back j (by
      rwa [show r+j=i from sub_add_cancel i j])
    let s := (w r).2
    have all : ∀ k : Fin (n+3), w (r+k) = (v d k, sh d s k) := by
      apply fin_walk_ind n
      · rw [add_zero, show sh d s 0 = s from sheets_zero n _ _ _]
        exact Prod.ext hroot rfl
      · intro k ih
        have h := hw.2 (r+k.castSucc)
        rw [next_pos, ih] at h
        exact Prod.ext ((ho d k _).1 h.1)
          (h.2.trans (sheets_succ n (v d) (fun x a => f a x) s k).symm)
    have hs : F d s := by
      have h := (hw.2 (r+Fin.last (n+2))).2
      rw [next_end, all] at h
      exact (sheets_last n (v d) (fun x a => f a x) s).symm.trans h.symm
    refine ⟨⟨r,d,⟨s,hs⟩⟩, Subtype.ext (funext fun k => ?_)⟩
    change build r d s k = w k
    rw [← show r+(k-r)=k by rw [add_comm r, sub_add_cancel], build_at, all]
  have hcard := Fintype.card_congr (Equiv.ofBijective emb ⟨inj,surj⟩)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma] at hcard
  simp only [Fintype.card_subtype] at hcard
  exact hcard.symm

end PEqualNP.Outside.L_lib_7526_aux

theorem PEqualNP.Outside.L_lib_7526 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n : ℕ) (V : Type) [Fintype V] (step : V → V → Prop)
    (arc : (Bool × Fin (n + 3)) ↪ V)
    (transport : Bool → V → Equiv.Perm (ZMod 3)),
  (∀ (d : Bool) (j : Fin (n + 2)) (v : V),
    step (arc (d, j.castSucc)) v ↔ v = arc (d, j.succ)) →
  (∀ (d : Bool) (j : Fin (n + 2)) (v : V),
    step v (arc (d, j.succ)) ↔ v = arc (d, j.castSucc)) →
  (∀ d : Bool, step (arc (d, Fin.last (n + 2))) (arc (d, 0))) →
  let lap := fun (mode d : Bool) (s : ZMod 3) =>
    (List.ofFn (fun j : Fin (n + 3) => arc (d, j))).foldl
      (fun sheet v => transport mode v sheet) s
  let fixedCount := fun (mode d : Bool) =>
    ((Finset.univ : Finset (ZMod 3)).filter (fun s => lap mode d s = s)).card
  let count := fun (mode : Bool) =>
    ((Finset.univ : Finset (Fin (n + 3) → V × ZMod 3)).filter (fun w =>
      (∃ (i : Fin (n + 3)) (d : Bool) (j : Fin (n + 3)), (w i).1 = arc (d, j)) ∧
      ∀ i : Fin (n + 3), step (w i).1 (w (i + 1)).1 ∧
        (w (i + 1)).2 = transport mode (w i).1 (w i).2)).card
  (∀ d : Bool, fixedCount true d = 1) →
  (∀ d : Bool, fixedCount false d = 0) →
  (count true, count false) = (2 * (n + 3), 0)) := by
  intro n V ft step arc transport ho hi hl lap fixedCount count ht hf
  have hc (mode : Bool) : count mode = (n+3) * ∑ d : Bool, fixedCount mode d :=
    PEqualNP.Outside.L_lib_7526_aux.count_walks n step arc (fun v s => transport mode v s) ho hi hl
  rw [hc true, hc false, Fintype.sum_bool, Fintype.sum_bool, ht, ht, hf, hf]
  simp [mul_comm]
