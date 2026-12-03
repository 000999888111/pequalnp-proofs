import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_397_aux

open PEqualNP.MetaComplexity

def W (gs : List BinaryGate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op (w.getD g.left false) (w.getD g.right false)]) x

theorem W_concat (gs : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op ((W gs x).getD g.left false) ((W gs x).getD g.right false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List BinaryGate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List BinaryGate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op ((W (A ++ B) x).getD g.left false) ((W (A ++ B) x).getD g.right false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List BinaryGate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List BinaryGate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op ((W A x).getD g.left false) ((W A x).getD g.right false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

abbrev Fn (n : Nat) := (Fin n → Bool) → Bool

def val {n : Nat} (A : List BinaryGate) (j : Nat) : Fn n :=
  fun x => (W A (List.ofFn x)).getD j false

def Rep {n : Nat} (A : List BinaryGate) (f : Fn n) : Prop :=
  (∃ c : Bool, ∀ x, f x = c) ∨ ∃ j < n + A.length, ∃ u : Bool → Bool, ∀ x, f x = u (val A j x)

def Complex {n : Nat} (f : Fn n) : Prop :=
  (∃ x y, f x ≠ f y) ∧ ∀ k : Fin n, (∃ x, f x ≠ x k) ∧ ∃ x, f x ≠ !x k

theorem val_input {n : Nat} (A : List BinaryGate) (i : Fin n) (x : Fin n → Bool) :
    val A i.val x = x i := by
  rw [val, W_input _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

theorem val_old {n : Nat} (A B : List BinaryGate) (j : Nat) (h : j < n + A.length)
    (x : Fin n → Bool) : val (A ++ B) j x = val A j x :=
  W_getD_prefix _ _ _ _ (by simpa using h)

theorem val_new {n : Nat} (A : List BinaryGate) (g : BinaryGate) (x : Fin n → Bool) :
    val (A ++ [g]) (n+A.length) x = g.op (val A g.left x) (val A g.right x) := by
  simpa only [val, List.length_ofFn] using W_last A g (List.ofFn x)

theorem val_missing {n : Nat} (A : List BinaryGate) (j : Nat) (h : n + A.length ≤ j)
    (x : Fin n → Bool) : val A j x = false := by
  rw [val, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [W_length] using h)]
  rfl

theorem unary_input {n : Nat} {f : Fn n} (hc : Complex f) (i : Fin n) (u : Bool → Bool)
    (he : ∀ x, f x = u (x i)) : False := by
  obtain ⟨⟨x,y,hxy⟩, h⟩ := hc
  obtain ⟨⟨z,hz⟩,t,ht⟩ := h i
  rw [he, he] at hxy
  rw [he] at hz ht
  cases hf : u false <;> cases hh : u true
  · cases hx : x i <;> cases hy : y i <;> simp_all
  · cases hzv : z i <;> simp_all
  · cases htv : t i <;> simp_all
  · cases hx : x i <;> cases hy : y i <;> simp_all

theorem realizeRep {n : Nat} {f : Fn n} (hc : Complex f) (A : List BinaryGate) (hr : Rep A f) :
    HasBinarySize n f A.length := by
  rcases hr with ⟨b,h⟩ | ⟨j,hj,u,he⟩
  · obtain ⟨x,y,hxy⟩ := hc.1
    exact (hxy ((h x).trans (h y).symm)).elim
  · induction A using List.reverseRecOn with
    | nil =>
      let i : Fin n := ⟨j, by simpa using hj⟩
      exact (unary_input hc i u (fun x => (he x).trans (congrArg u (val_input [] i x)))).elim
    | append_singleton A g ih =>
      by_cases ho : j < n + A.length
      · obtain ⟨C,hC,hf⟩ := ih ho (fun x => (he x).trans (congrArg u (val_old A [g] j ho x)))
        exact ⟨C, by simp; omega, hf⟩
      · have hj' : j = n + A.length := by simp at hj; omega
        subst j
        let g' : BinaryGate := ⟨fun a b => u (g.op a b), g.left, g.right⟩
        refine ⟨⟨A ++ [g'], n + A.length⟩, by simp [BinaryCircuit.size], ?_⟩
        intro x
        change val (A ++ [g']) _ x = f x
        rw [he, val_new, val_new]

theorem rep_map {n : Nat} {A : List BinaryGate} {f : Fn n} (hf : Rep A f) (u : Bool → Bool) :
    Rep A (fun x => u (f x)) := by
  rcases hf with ⟨b,h⟩ | ⟨j,hj,v,h⟩
  · exact Or.inl ⟨u b, fun x => congrArg u (h x)⟩
  · exact Or.inr ⟨j,hj,u ∘ v, fun x => congrArg u (h x)⟩

theorem rep_extend {n : Nat} {A : List BinaryGate} {f : Fn n} (hf : Rep A f) (B : List BinaryGate) :
    Rep (A ++ B) f := by
  rcases hf with h | ⟨j,hj,v,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, by simp; omega, v, fun x => (h x).trans (congrArg v (val_old A B j hj x).symm)⟩

def Sim {n : Nat} (p : (Fin n → Bool) → (Fin n → Bool)) (Q A : List BinaryGate) : Prop :=
  ∀ j, Rep A (fun x => val Q j (p x))

theorem loose {n : Nat} {A : List BinaryGate} {f : Fn n} (h : Rep A f) :
    ∃ j, ∃ u : Bool → Bool, ∀ x, f x = u (val A j x) := by
  rcases h with ⟨c,h⟩ | ⟨j,_,u,h⟩
  · exact ⟨0, fun _ => c, h⟩
  · exact ⟨j,u,h⟩

theorem stepSim {n : Nat} {p : (Fin n → Bool) → (Fin n → Bool)} {Q A : List BinaryGate}
    (hs : Sim p Q A) (g : BinaryGate) (k : Nat)
    (skip : k = 0 → Rep A (fun x => g.op (val Q g.left (p x)) (val Q g.right (p x)))) :
    ∃ D : List BinaryGate, D.length ≤ A.length + k ∧ Sim p (Q ++ [g]) D := by
  have build : ∃ B : List BinaryGate, B.length ≤ k ∧
      Rep (A ++ B) (fun x => g.op (val Q g.left (p x)) (val Q g.right (p x))) := by
    by_cases hz : k = 0
    · exact ⟨[], by simp, by simpa using skip hz⟩
    · obtain ⟨l,u,hu⟩ := loose (hs g.left)
      obtain ⟨r,v,hv⟩ := loose (hs g.right)
      let t : BinaryGate := ⟨fun a b => g.op (u a) (v b), l, r⟩
      refine ⟨[t], by simp; omega, Or.inr ⟨n+A.length, by simp, id, ?_⟩⟩
      intro x
      simp only [id_eq, val_new, t]
      rw [hu x, hv x]
  obtain ⟨B,hB,hf⟩ := build
  refine ⟨A ++ B, by simp; omega, ?_⟩
  intro j
  rcases lt_trichotomy j (n + Q.length) with hj | rfl | hj
  · simpa only [val_old Q [g] j hj] using rep_extend (hs j) B
  · simpa only [val_new] using hf
  · exact Or.inl ⟨false, fun x => val_missing _ _ (by simp; omega) _⟩

def reads (i : Nat) (g : BinaryGate) : Bool := decide (g.left = i ∨ g.right = i)

theorem reduceInput {n : Nat} (i : Fin n) (c : Bool) (Q : List BinaryGate) :
    ∃ A : List BinaryGate, A.length + (Q.filter (reads i.val)).length ≤ Q.length ∧
      Sim (fun x => Function.update x i c) Q A := by
  induction Q using List.reverseRecOn with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    intro j
    by_cases h : j < n
    · let a : Fin n := ⟨j,h⟩
      by_cases he : a = i
      · exact Or.inl ⟨c, fun x => by
          change val [] a.val (Function.update x i c) = c
          rw [val_input, he, Function.update_self]⟩
      · exact Or.inr ⟨j,by simpa, id,fun x => by
          change val [] a.val (Function.update x i c) = val [] a.val x
          rw [val_input, val_input, Function.update_of_ne he]⟩
    · exact Or.inl ⟨false, fun x => val_missing _ _ (by simp; omega) _⟩
  | append_singleton Q g ih =>
    obtain ⟨A,hA,hs⟩ := ih
    let k := if reads i.val g then 0 else 1
    have hi (x : Fin n → Bool) : val Q i.val (Function.update x i c) = c := by
      rw [val_input, Function.update_self]
    obtain ⟨D,hD,hd⟩ := stepSim hs g k (by
      intro hz
      have hr : reads i.val g = true := by simpa [k] using hz
      rcases of_decide_eq_true hr with hl | hr
      · simpa only [hl, hi] using rep_map (hs g.right) (g.op c)
      · simpa only [hr, hi] using rep_map (hs g.left) (fun a => g.op a c))
    refine ⟨D, ?_, hd⟩
    cases h : reads i.val g <;> simp [k,h] at hD ⊢ <;> omega

end PEqualNP.Outside.L_meta_397_aux

theorem PEqualNP.Outside.L_meta_397 :
∀ (n : ℕ) (C : PEqualNP.MetaComplexity.BinaryCircuit) (i : Fin n) (c : Bool) (s : ℕ), (∃ x y : Fin n → Bool, C.eval (List.ofFn (Function.update x i c)) ≠ C.eval (List.ofFn (Function.update y i c))) → (∀ k : Fin n, (∃ x : Fin n → Bool, C.eval (List.ofFn (Function.update x i c)) ≠ x k) ∧ ∃ x : Fin n → Bool, C.eval (List.ofFn (Function.update x i c)) ≠ !x k) → C.size ≤ s + (C.gates.filter (fun g => decide (g.left = i.val ∨ g.right = i.val))).length → PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => C.eval (List.ofFn (Function.update x i c))) s := by
  intro n C i c s hn hl hsize
  obtain ⟨A,hA,hs⟩ := PEqualNP.Outside.L_meta_397_aux.reduceInput i c C.gates
  obtain ⟨D,hD,hd⟩ := PEqualNP.Outside.L_meta_397_aux.realizeRep ⟨hn,hl⟩ A (hs C.output)
  refine ⟨D, ?_, hd⟩
  change C.gates.length ≤ s + (C.gates.filter (PEqualNP.Outside.L_meta_397_aux.reads i.val)).length at hsize
  omega
