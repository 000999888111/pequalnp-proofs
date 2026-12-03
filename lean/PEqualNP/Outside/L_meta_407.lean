import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_407_aux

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
def edge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) : Bool :=
  decide (∃ u v, G.Adj u v ∧ x u = true ∧ x v = true)

theorem edge_zero {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edge G (fun _ => false) = false := by simp [edge]

theorem edge_single {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    edge G (fun j => decide (j = i)) = false := by
  simp [edge]

theorem edge_complex {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∃ u v, G.Adj u v) : Complex (edge G) := by
  obtain ⟨u,v,huv⟩ := h
  have ht : edge G (fun _ => true) = true := decide_eq_true ⟨u,v,huv,rfl,rfl⟩
  refine ⟨⟨fun _ => true,fun _ => false, ?_⟩,fun i => ⟨⟨fun j => decide (j = i), ?_⟩, ⟨fun _ => false, ?_⟩⟩⟩
  · rw [ht,edge_zero G]; decide
  · rw [edge_single]; simp
  · rw [edge_zero]; exact Bool.noConfusion

def cut {n : Nat} (G : SimpleGraph (Fin n)) (i : Fin n) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ≠ i ∧ v ≠ i
  symm := ⟨fun _ _ ⟨h,a,b⟩ => ⟨h.symm,b,a⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

abbrev cutDec {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    DecidableRel (cut G i).Adj := fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ≠ i ∧ v ≠ i))

theorem fix_edge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n)
    (x : Fin n → Bool) :
    edge G (Function.update x i false) = @edge n (cut G i) (cutDec G i) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,huv,hu,hv⟩
    have hne (a : Fin n) (ha : Function.update x i false a = true) : a ≠ i := by
      rintro rfl
      simp at ha
    exact ⟨u,v,⟨huv,hne u hu,hne v hv⟩,by simpa [Function.update_of_ne (hne u hu)] using hu,
      by simpa [Function.update_of_ne (hne v hv)] using hv⟩
  · rintro ⟨u,v,⟨huv,hu,hv⟩,ha,hb⟩
    exact ⟨u,v,huv,by simpa [Function.update_of_ne hu] using ha,
      by simpa [Function.update_of_ne hv] using hb⟩

def Essential {n : Nat} (f : Fn n) (i : Fin n) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

theorem unused {n : Nat} (i : Fin n) (Q : List BinaryGate)
    (hu : ∀ g ∈ Q, g.left ≠ i.val ∧ g.right ≠ i.val)
    (x y : Fin n → Bool) (h : ∀ j, j ≠ i → x j = y j) :
    ∀ j, j ≠ i.val → val Q j x = val Q j y := by
  induction Q using List.reverseRecOn with
  | nil =>
    intro j hj
    by_cases h' : j < n
    · let a : Fin n := ⟨j,h'⟩
      exact (val_input [] a x).trans ((h a (fun he => hj (congrArg Fin.val he))).trans (val_input [] a y).symm)
    · rw [val_missing, val_missing] <;> simp <;> omega
  | append_singleton Q g ih =>
    have hQ := ih (fun a ha => hu a (List.mem_append_left _ ha))
    have hg := hu g (by simp)
    intro j hj
    rcases lt_trichotomy j (n+Q.length) with hl | rfl | hr
    · rw [val_old _ _ _ hl, val_old _ _ _ hl]
      exact hQ j hj
    · rw [val_new,val_new,hQ _ hg.1,hQ _ hg.2]
    · rw [val_missing, val_missing] <;> simp <;> omega

theorem save_one {n : Nat} {f b : Fn n} (i : Fin n) (c : Bool) (s : Nat)
    (he : Essential f i) (hc : Complex b) (hb : ∀ x, f (Function.update x i c) = b x)
    (hs : HasBinarySize n f s) : ∃ r, r + 1 ≤ s ∧ HasBinarySize n b r := by
  obtain ⟨C,hC,hf⟩ := hs
  have hval (x : Fin n → Bool) : val C.gates C.output x = f x := hf x
  obtain ⟨A,hA,ha⟩ := reduceInput i c C.gates
  have eq : (fun x => val C.gates C.output (Function.update x i c)) = b :=
    funext fun x => (hf _).trans (hb x)
  have hr := ha C.output
  change Rep A (fun x => val C.gates C.output (Function.update x i c)) at hr
  rw [eq] at hr
  refine ⟨A.length, ?_, realizeRep hc A hr⟩
  change C.gates.length ≤ s at hC
  suffices hn : 0 < (C.gates.filter (reads i.val)).length by omega
  by_contra! hn
  have hu : ∀ g ∈ C.gates, g.left ≠ i.val ∧ g.right ≠ i.val := by
    intro g hg
    by_contra! hh
    have : g ∈ C.gates.filter (reads i.val) :=
      List.mem_filter.mpr ⟨hg, decide_eq_true (by tauto)⟩
    have hp := List.length_pos_of_mem this
    omega
  by_cases ho : C.output = i.val
  · obtain ⟨x,y,hxy⟩ := hc.1
    have hh (z : Fin n → Bool) : b z = c := by
      rw [← hb, ← hval, ho, val_input, Function.update_self]
    exact hxy ((hh x).trans (hh y).symm)
  · obtain ⟨x,y,h,hxy⟩ := he
    exact hxy ((hf x).symm.trans ((unused i C.gates hu x y h _ ho).trans (hf y)))

theorem edge_essential {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n)
    (h : ∃ v, G.Adj i v) : Essential (edge G) i := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun j => decide (j = v),fun j => decide (j = i ∨ j = v),?_,?_⟩
  · intro j hj
    simp [hj]
  · have ht : edge G (fun j => decide (j = i ∨ j = v)) = true :=
      decide_eq_true ⟨i,v,hv,by simp,by simp⟩
    rw [ht, edge_single]
    decide

theorem save_vertex {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n)
    (hi : ∃ v, G.Adj i v) (hr : ∃ u v, G.Adj u v ∧ u ≠ i ∧ v ≠ i) (s : Nat)
    (hs : HasBinarySize n (edge G) s) :
    ∃ r, r + 1 ≤ s ∧ HasBinarySize n (@edge n (cut G i) (cutDec G i)) r :=
  save_one i false s (edge_essential G i hi) (@edge_complex n (cut G i) (cutDec G i) hr)
    (fix_edge G i) hs

end PEqualNP.Outside.L_meta_407_aux

theorem PEqualNP.Outside.L_meta_407 :
∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : Fin n), (∃ v : Fin n, G.Adj l v) → (∃ u v : Fin n, G.Adj u v ∧ u ≠ l ∧ v ≠ l) → ∀ s : ℕ, PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => decide (∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true)) s → ∃ r : ℕ, r + 1 ≤ s ∧ PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => decide (∃ u v : Fin n, G.Adj u v ∧ u ≠ l ∧ v ≠ l ∧ x u = true ∧ x v = true)) r := by
  intro n G _ l hi hr s hs
  obtain ⟨r,hp,C,hC,hf⟩ := PEqualNP.Outside.L_meta_407_aux.save_vertex G l hi hr s hs
  refine ⟨r,hp,C,hC,fun x => (hf x).trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [PEqualNP.Outside.L_meta_407_aux.edge, PEqualNP.Outside.L_meta_407_aux.cut, decide_eq_true_eq]
  grind
