import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_513_aux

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

def firstGates (g : Nat → BinaryGate) (m : Nat) := (List.range m).map g

theorem prefix_succ (g : Nat → BinaryGate) (m : Nat) :
    firstGates g (m+1) = firstGates g m ++ [g m] := by simp [firstGates, List.range_succ]

theorem prefix_len (g : Nat → BinaryGate) (m : Nat) : (firstGates g m).length = m := by simp [firstGates]

def dummy : BinaryGate := ⟨fun _ _ => false, 0, 0⟩

def gateAt (Q : List BinaryGate) (k : Nat) := Q.getD k dummy

theorem gateAt_eq (Q : List BinaryGate) (k : Fin Q.length) : gateAt Q k.val = Q.get k := by
  simp [gateAt, List.getD_eq_getElem?_getD, k.isLt]

theorem prefix_full (Q : List BinaryGate) : firstGates (gateAt Q) Q.length = Q := by
  apply List.ext_getElem (by simp [firstGates])
  intro k hk hq
  simp [firstGates, gateAt, List.getD_eq_getElem?_getD, hq]

theorem initialSim (n : Nat) : @Sim n id [] [] := by
  intro j
  by_cases hj : j < n
  · exact Or.inr ⟨j,by simpa,id,fun _ => rfl⟩
  · exact Or.inl ⟨false,fun x => val_missing _ _ (by simp; omega) x⟩

theorem compilePrefix {n : Nat} (g : Nat → BinaryGate) (cost : Nat → Nat) (m : Nat)
    (cheap : ∀ k < m, cost k = 0 → ∀ A, @Sim n id (firstGates g k) A →
      @Rep n A (fun x => (g k).op (val (firstGates g k) (g k).left x) (val (firstGates g k) (g k).right x))) :
    ∃ A : List BinaryGate, A.length ≤ ∑ k ∈ Finset.range m, cost k ∧
      @Sim n id (firstGates g m) A := by
  induction m with
  | zero => exact ⟨[],by simp,initialSim n⟩
  | succ m ih =>
    obtain ⟨A,ha,hs⟩ := ih (fun k hk => cheap k (by omega))
    obtain ⟨D,hd,he⟩ := stepSim hs (g m) (cost m) (fun hz => cheap m (by omega) hz A hs)
    exact ⟨D, by rw [Finset.sum_range_succ]; omega, by simpa only [prefix_succ] using he⟩

theorem prefix_wire {n : Nat} (g : Nat → BinaryGate) {j k : Nat} (hj : j < k) (x : Fin n → Bool) :
    val (firstGates g k) (n+j) x =
      (g j).op (val (firstGates g j) (g j).left x) (val (firstGates g j) (g j).right x) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prefix_succ]
    by_cases he : j = k
    · subst k
      simpa only [prefix_len] using val_new (firstGates g j) (g j) x
    · rw [val_old _ _ _ (by rw [prefix_len]; omega)]
      exact ih (by omega)

def forced (Q : List BinaryGate) (j : Nat) (c : Bool) (k : Nat) : BinaryGate :=
  if j = k then ⟨fun _ _ => c, 0, 0⟩ else gateAt Q k

theorem forced_full (Q : List BinaryGate) (j : Nat) (c : Bool) :
    firstGates (forced Q j c) Q.length = Q.set j ⟨fun _ _ => c, 0, 0⟩ := by
  apply List.ext_getElem (by simp [firstGates])
  intro k hk hh
  by_cases he : j = k
  · subst k
    simp [firstGates, forced, List.getElem_set_self]
  · have hk' : k < Q.length := by simpa using hh
    simp [firstGates, forced, he, List.getElem_set_ne, gateAt, List.getD_eq_getElem?_getD, hk']

def readsAfter (n j : Nat) (Q : List BinaryGate) (k : Nat) : Prop :=
  j < k ∧ ((gateAt Q k).left = n+j ∨ (gateAt Q k).right = n+j)

theorem forceReduce {n : Nat} (Q : List BinaryGate) (j : Fin Q.length) (c : Bool) :
    ∃ A : List BinaryGate, A.length + 1 + (Finset.univ.filter (fun k : Fin Q.length =>
        j.val < k.val ∧ ((Q.get k).left = n + j.val ∨ (Q.get k).right = n + j.val))).card ≤ Q.length ∧
      @Sim n id (Q.set j.val ⟨fun _ _ => c, 0, 0⟩) A := by
  classical
  let cost (k : Nat) := if k = j.val ∨ readsAfter n j.val Q k then 0 else 1
  let g := forced Q j.val c
  obtain ⟨A,hA,hs⟩ := compilePrefix (n := n) g cost Q.length (by
    intro k hk hz D hd
    have h : k = j.val ∨ readsAfter n j.val Q k := by
      by_contra hh
      simp [cost,hh] at hz
    rcases h with rfl | ⟨hj,hr⟩
    · exact Or.inl ⟨c, fun x => by simp [g,forced]⟩
    · have hv (x : Fin n → Bool) : val (firstGates g k) (n+j.val) x = c := by
        rw [prefix_wire g hj]
        simp [g,forced]
      have hne : j.val ≠ k := by omega
      have hg : g k = gateAt Q k := by simp [g,forced,hne]
      rcases hr with hl | hr
      · have hh : (g k).left = n+j.val := by simpa [hg] using hl
        simpa only [id_eq,hh,hv] using rep_map (hd (g k).right) ((g k).op c)
      · have hh : (g k).right = n+j.val := by simpa [hg] using hr
        simpa only [id_eq,hh,hv] using rep_map (hd (g k).left) (fun a => (g k).op a c))
  refine ⟨A, ?_, by simpa only [g,forced_full] using hs⟩
  rw [← Fin.sum_univ_eq_sum_range] at hA
  have eq : ∀ k : Fin Q.length, cost k.val + (if k = j then 1 else 0) +
        (if readsAfter n j.val Q k.val then 1 else 0) = 1 := by
    intro k
    by_cases he : k = j
    · subst k
      simp [cost,readsAfter]
    · have hn : k.val ≠ j.val := fun e => he (Fin.ext e)
      by_cases hr : readsAfter n j.val Q k.val <;> simp [cost,he,hn,hr]
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => eq k)
  simp only [Finset.sum_add_distrib] at ht
  have hh : (∑ k : Fin Q.length, if readsAfter n j.val Q k.val then 1 else 0) =
      (Finset.univ.filter (fun k : Fin Q.length => j.val < k.val ∧
        ((Q.get k).left = n+j.val ∨ (Q.get k).right = n+j.val))).card := by
    simp only [readsAfter,gateAt_eq,Finset.card_filter]
  simp [hh] at ht
  simp at ⊢
  omega
def atWire {n : Nat} (Q : List BinaryGate) (k j : Nat) (x : Fin n → Bool) :=
  val (firstGates (gateAt Q) k) j x

theorem compareSeq {n : Nat} (a b : Nat → BinaryGate) (x y : Fin n → Bool)
    (S : Nat → Prop) (m : Nat) (hx : ∀ i : Fin n, ¬S i.val → x i = y i)
    (hs : ∀ k < m, ¬S (n+k) →
      (∀ i, ¬S i → val (firstGates a k) i x = val (firstGates b k) i y) →
      (a k).op (val (firstGates a k) (a k).left x) (val (firstGates a k) (a k).right x) =
      (b k).op (val (firstGates b k) (b k).left y) (val (firstGates b k) (b k).right y)) :
    ∀ i, ¬S i → val (firstGates a m) i x = val (firstGates b m) i y := by
  induction m with
  | zero =>
    intro i hi
    by_cases h : i < n
    · exact (val_input _ ⟨i,h⟩ x).trans ((hx ⟨i,h⟩ hi).trans (val_input _ ⟨i,h⟩ y).symm)
    · rw [val_missing, val_missing] <;> simp [prefix_len] <;> omega
  | succ m ih =>
    have hh := ih (fun k hk => hs k (by omega))
    intro i hi
    rw [prefix_succ,prefix_succ]
    rcases lt_trichotomy i (n+m) with h | rfl | h
    · rw [val_old _ _ _ (by simpa [prefix_len] using h), val_old _ _ _ (by simpa [prefix_len] using h)]
      exact hh i hi
    · have ha := val_new (firstGates a m) (a m) x
      have hb := val_new (firstGates b m) (b m) y
      rw [prefix_len] at ha hb
      rw [ha,hb]
      exact hs m (by omega) hi hh
    · rw [val_missing,val_missing] <;> simp [prefix_len] <;> omega

def replaceGate (Q : List BinaryGate) (j : Nat) (c : Bool) :=
  Q.set j ⟨fun _ _ => c, 0, 0⟩

theorem force_agree {n : Nat} (Q : List BinaryGate) (j : Fin Q.length) (c : Bool)
    (S : Nat → Prop) (x y : Fin n → Bool) (o : Nat) (ho : ¬S o)
    (hx : ∀ i : Fin n, ¬S i.val → x i = y i)
    (hj : ¬S (n+j.val) → val Q (n+j.val) x = c)
    (hrest : ∀ k : Fin Q.length, k ≠ j → ¬S (n+k.val) →
      (¬S (Q.get k).left ∨ atWire Q k.val (Q.get k).left x = val (firstGates (forced Q j.val c) k.val) (Q.get k).left y) ∧
      (¬S (Q.get k).right ∨ atWire Q k.val (Q.get k).right x = val (firstGates (forced Q j.val c) k.val) (Q.get k).right y)) :
    val Q o x = val (replaceGate Q j.val c) o y := by
  have ht := compareSeq (gateAt Q) (forced Q j.val c) x y S Q.length hx (by
    intro k hk hS ih
    let t : Fin Q.length := ⟨k,hk⟩
    have eqg : gateAt Q k = Q.get t := gateAt_eq Q t
    by_cases he : k = j.val
    · subst k
      have hv := prefix_wire (gateAt Q) j.isLt x
      rw [prefix_full] at hv
      rw [← hv, hj hS]
      simp [forced]
    · obtain ⟨hl,hr⟩ := hrest t (fun e => he (congrArg Fin.val e)) hS
      simp only [forced,Ne.symm he,eqg]
      exact congrArg₂ _ (hl.elim (ih _) id) (hr.elim (ih _) id)) o ho
  simpa only [prefix_full,forced_full,replaceGate] using ht

theorem dead_agree {n : Nat} (Q : List BinaryGate) (j : Fin Q.length) (o : Nat)
    (ho : o ≠ n+j.val)
    (hn : ∀ k : Fin Q.length, j.val < k.val →
      (Q.get k).left ≠ n+j.val ∧ (Q.get k).right ≠ n+j.val)
    (c : Bool) (x : Fin n → Bool) : val Q o x = val (replaceGate Q j.val c) o x := by
  apply force_agree Q j c (fun t => t = n+j.val) x x o ho (fun _ _ => rfl) (by simp)
  intro k hk _
  by_cases hj : j.val < k.val
  · exact ⟨Or.inl (hn k hj).1,Or.inl (hn k hj).2⟩
  · have early (i : Nat) : i ≠ n+j.val ∨ atWire Q k.val i x =
        val (firstGates (forced Q j.val c) k.val) i x := by
      by_cases hi : i = n+j.val
      · subst i
        exact Or.inr ((val_missing _ _ (by rw [prefix_len]; omega) _).trans
          (val_missing _ _ (by rw [prefix_len]; omega) _).symm)
      · exact Or.inl hi
    exact ⟨early _,early _⟩
theorem least {n s : Nat} {f : Fn n} (h : HasBinarySize n f s) :
    ∃ C : BinaryCircuit, C.size ≤ s ∧ (∀ x, val C.gates C.output x = f x) ∧
      ∀ k, HasBinarySize n f k → C.size ≤ k := by
  classical
  have ex : ∃ k, HasBinarySize n f k := ⟨s,h⟩
  obtain ⟨C,hC,hf⟩ := Nat.find_spec ex
  exact ⟨C,hC.trans (Nat.find_min' ex h),hf,fun _ hk => hC.trans (Nat.find_min' ex hk)⟩

theorem essentialGate {n : Nat} (C : BinaryCircuit) (hc : Complex (val C.gates C.output : Fn n))
    (hmin : ∀ k, HasBinarySize n (val C.gates C.output) k → C.size ≤ k) (j : Fin C.gates.length) :
    n+j.val = C.output ∨ ∃ k : Fin C.gates.length, j.val < k.val ∧
      ((C.gates.get k).left = n+j.val ∨ (C.gates.get k).right = n+j.val) := by
  by_contra! hh
  obtain ⟨A,ha,hs⟩ := forceReduce (n := n) C.gates j false
  have eq : (val (replaceGate C.gates j.val false) C.output : Fn n) = val C.gates C.output :=
    funext fun x => (dead_agree C.gates j C.output (Ne.symm hh.1)
      (fun k hk => by have ht := hh.2 k hk; tauto) false x).symm
  have hr := hs C.output
  change Rep A (val (replaceGate C.gates j.val false) C.output : Fn n) at hr
  rw [eq] at hr
  have ht := hmin _ (realizeRep hc A hr)
  change C.gates.length ≤ A.length at ht
  omega

theorem necessary {n : Nat} (C : BinaryCircuit) (hc : Complex (val C.gates C.output : Fn n))
    (hmin : ∀ k, HasBinarySize n (val C.gates C.output) k → C.size ≤ k) (j : Fin C.gates.length)
    (cheap : ∀ A, @Sim n id (firstGates (gateAt C.gates) j.val) A →
      @Rep n A (fun x => (C.gates.get j).op (atWire C.gates j.val (C.gates.get j).left x)
        (atWire C.gates j.val (C.gates.get j).right x))) : False := by
  let cost (k : Nat) := if k = j.val then 0 else 1
  obtain ⟨A,ha,hs⟩ := compilePrefix (n := n) (gateAt C.gates) cost C.gates.length (by
    intro k hk hz A hA
    have he : k = j.val := by by_contra hn; simp [cost,hn] at hz
    subst k
    simpa only [atWire,gateAt_eq] using cheap A hA)
  rw [prefix_full] at hs
  have h := hmin _ (realizeRep hc A (hs C.output))
  rw [← Fin.sum_univ_eq_sum_range] at ha
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (k : Fin C.gates.length) _ =>
    show cost k.val + (if k = j then 1 else 0) = 1 by by_cases he : k = j <;> simp [cost,he,Fin.val_inj])
  simp [Finset.sum_add_distrib] at hsum
  change C.gates.length ≤ A.length at h
  omega

theorem gateNormal {n : Nat} (C : BinaryCircuit) (hc : Complex (val C.gates C.output : Fn n))
    (hmin : ∀ k, HasBinarySize n (val C.gates C.output) k → C.size ≤ k) (j : Fin C.gates.length) :
    (C.gates.get j).left < n+j.val ∧ (C.gates.get j).right < n+j.val ∧
    (C.gates.get j).left ≠ (C.gates.get j).right ∧
    (∃ b, (C.gates.get j).op true b ≠ (C.gates.get j).op false b) ∧
    (∃ a, (C.gates.get j).op a true ≠ (C.gates.get j).op a false) := by
  let g := C.gates.get j
  have need := necessary C hc hmin j
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! h
    apply need
    intro A hs
    have hv (x : Fin n → Bool) : atWire C.gates j.val g.left x = false :=
      val_missing _ _ (by rw [prefix_len]; exact h) _
    change Rep A (fun x => g.op (atWire C.gates j.val g.left x) (atWire C.gates j.val g.right x))
    simp only [hv]
    exact rep_map (hs g.right) (g.op false)
  · by_contra! h
    apply need
    intro A hs
    have hv (x : Fin n → Bool) : atWire C.gates j.val g.right x = false :=
      val_missing _ _ (by rw [prefix_len]; exact h) _
    change Rep A (fun x => g.op (atWire C.gates j.val g.left x) (atWire C.gates j.val g.right x))
    simp only [hv]
    exact rep_map (hs g.left) (fun a => g.op a false)
  · intro h
    apply need
    intro A hs
    rw [h]
    exact rep_map (hs g.right) (fun a => g.op a a)
  · by_contra! h
    apply need
    intro A hs
    have hv (a b : Bool) : g.op a b = g.op false b := by cases a <;> first | rfl | exact h _
    exact (show (fun x => g.op (atWire C.gates j.val g.left x) (atWire C.gates j.val g.right x)) =
      (fun x : Fin n → Bool => g.op false (atWire C.gates j.val g.right x)) from funext fun _ => hv ..) ▸
      rep_map (hs g.right) (g.op false)
  · by_contra! h
    apply need
    intro A hs
    have hv (a b : Bool) : g.op a b = g.op a false := by cases b <;> first | rfl | exact h _
    exact (show (fun x => g.op (atWire C.gates j.val g.left x) (atWire C.gates j.val g.right x)) =
      (fun x : Fin n → Bool => g.op (atWire C.gates j.val g.left x) false) from funext fun _ => hv ..) ▸
      rep_map (hs g.left) (fun a => g.op a false)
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

def Essential {n : Nat} (f : Fn n) (i : Fin n) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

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

def near {n : Nat} (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ (a.val + 1 = n ∧ b.val = 0)

def cycleG (n : Nat) (hn : 5 ≤ n) : SimpleGraph (Fin n) where
  Adj a b := near a b ∨ near b a
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun a => by simp [near]; omega⟩

abbrev cycleDec (n : Nat) (hn : 5 ≤ n) : DecidableRel (cycleG n hn).Adj :=
  fun a b => inferInstanceAs (Decidable
    ((a.val+1=b.val ∨ a.val+1=n ∧ b.val=0) ∨ (b.val+1=a.val ∨ b.val+1=n ∧ a.val=0)))

theorem near_iff {n : Nat} (a b : Fin n) : near a b ↔ (a.val+1) % n = b.val := by
  by_cases h : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    unfold near
    omega
  · have he : a.val + 1 = n := by omega
    simp [near,he,show n ≠ b.val by omega,eq_comm]

theorem cycle_eq {n : Nat} (hn : 5 ≤ n) (x : Fin n → Bool) :
    @edge n (cycleG n hn) (cycleDec n hn) x = decide (∃ i j : Fin n,
      (i.val+1) % n = j.val ∧ x i = true ∧ x j = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,decide_eq_true_eq]
  change (∃ i j, (near i j ∨ near j i) ∧ _) ↔ _
  simp only [near_iff]
  grind

theorem privateNbr {n : Nat} (hn : 5 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    ∃ v, (cycleG n hn).Adj a v ∧ v ≠ b ∧ ¬(cycleG n hn).Adj b v := by
  let l : Fin n := ⟨if a.val = 0 then n-1 else a.val-1,by split <;> omega⟩
  let r : Fin n := ⟨if a.val+1 = n then 0 else a.val+1,by split <;> omega⟩
  have hn' : a.val ≠ b.val := fun e => hab (Fin.ext e)
  change ∃ v, (near a v ∨ near v a) ∧ v ≠ b ∧ ¬(near b v ∨ near v b)
  have choose : ((near a l ∨ near l a) ∧ l ≠ b ∧ ¬(near b l ∨ near l b)) ∨
      ((near a r ∨ near r a) ∧ r ≠ b ∧ ¬(near b r ∨ near r b)) := by
    simp only [near,l,r]
    have ha := a.isLt
    have hb := b.isLt
    split <;> split <;> simp only [ne_eq,Fin.ext_iff] <;> grind
  exact choose.elim (fun h => ⟨l,h⟩) (fun h => ⟨r,h⟩)
theorem prefix_stable {n : Nat} (g : Nat → BinaryGate) {k m i : Nat} (hm : k ≤ m)
    (hi : i < n+k) (x : Fin n → Bool) :
    val (firstGates g m) i x = val (firstGates g k) i x := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    by_cases he : k = m+1
    · rw [he]
    · rw [prefix_succ,val_old _ _ _ (by rw [prefix_len]; omega)]
      exact ih (by omega)

def Proper {n : Nat} (Q : List BinaryGate) (o : Nat) : Prop :=
  o < n+Q.length ∧ ∀ j : Fin Q.length,
    (Q.get j).left < n+j.val ∧ (Q.get j).right < n+j.val ∧ (Q.get j).left ≠ (Q.get j).right ∧
    (∃ b, (Q.get j).op true b ≠ (Q.get j).op false b) ∧
    (∃ a, (Q.get j).op a true ≠ (Q.get j).op a false) ∧
    (n+j.val = o ∨ ∃ k : Fin Q.length, j.val < k.val ∧
      ((Q.get k).left = n+j.val ∨ (Q.get k).right = n+j.val))

def live (n : Nat) (Q : List BinaryGate) (o k : Nat) :=
  (Finset.range (n+k)).filter (fun i => i = o ∨ ∃ t : Fin Q.length, k ≤ t.val ∧
    ((Q.get t).left = i ∨ (Q.get t).right = i))

theorem live_end {n : Nat} {Q : List BinaryGate} {o : Nat} (hp : @Proper n Q o) :
    live n Q o Q.length = {o} := by
  ext i
  simp only [live,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
  constructor
  · rintro ⟨_,he | ⟨t,h,_⟩⟩
    · exact he
    · omega
  · rintro rfl
    exact ⟨hp.1,Or.inl rfl⟩

theorem live_new {n : Nat} {Q : List BinaryGate} {o : Nat} (hp : @Proper n Q o) (k : Fin Q.length) :
    n+k.val ∈ live n Q o (k.val+1) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (by omega), (hp.2 k).2.2.2.2.2⟩

theorem live_step {n : Nat} {Q : List BinaryGate} {o : Nat} (hp : @Proper n Q o) (k : Fin Q.length) :
    live n Q o k.val = insert (Q.get k).left (insert (Q.get k).right
      ((live n Q o (k.val+1)).erase (n+k.val))) := by
  have h := hp.2 k
  ext i
  simp only [live,Finset.mem_insert,Finset.mem_erase,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hlt,he | ⟨t,ht,hr⟩⟩
    · exact Or.inr (Or.inr ⟨by omega,by omega,Or.inl he⟩)
    · by_cases eq : k = t
      · subst t
        exact hr.elim (fun a => Or.inl a.symm) (fun a => Or.inr (Or.inl a.symm))
      · have hn : k.val ≠ t.val := fun e => eq (Fin.ext e)
        exact Or.inr (Or.inr ⟨by omega,by omega,Or.inr ⟨t,by omega,hr⟩⟩)
  · rintro (rfl | rfl | ⟨hne,hlt,ht | ⟨t,ht,hr⟩⟩)
    · exact ⟨h.1,Or.inr ⟨k,le_rfl,Or.inl rfl⟩⟩
    · exact ⟨h.2.1,Or.inr ⟨k,le_rfl,Or.inr rfl⟩⟩
    · exact ⟨by omega,Or.inl ht⟩
    · exact ⟨by omega,Or.inr ⟨t,by omega,hr⟩⟩

theorem wireLaw {n : Nat} {Q : List BinaryGate} {o : Nat} (hp : @Proper n Q o)
    (k : Fin Q.length) (x : Fin n → Bool) : val Q (n+k.val) x =
      (Q.get k).op (val Q (Q.get k).left x) (val Q (Q.get k).right x) := by
  have eq := prefix_wire (gateAt Q) k.isLt x
  have h := hp.2 k
  have e (u : Nat) (hu : u < n+k.val) : val (firstGates (gateAt Q) k.val) u x = val Q u x := by
    simpa only [prefix_full] using (prefix_stable (gateAt Q) (Nat.le_of_lt k.isLt) hu x).symm
  simpa only [prefix_full,gateAt_eq,e _ h.1,e _ h.2.1] using eq

theorem live_props {n : Nat} {Q : List BinaryGate} {o : Nat} (hp : @Proper n Q o)
    (k : Nat) (hk : k ≤ Q.length) :
    (live n Q o k).card ≤ Q.length-k+1 ∧
    ∀ x y : Fin n → Bool, (∀ t ∈ live n Q o k, val Q t x = val Q t y) → val Q o x = val Q o y := by
  generalize hm : Q.length-k = m
  induction m generalizing k with
  | zero =>
    obtain rfl : k = Q.length := by omega
    rw [live_end hp]
    exact ⟨by simp,fun x y h => h o (by simp)⟩
  | succ m ih =>
    let j : Fin Q.length := ⟨k,by omega⟩
    obtain ⟨hc,hd⟩ := ih (k+1) (by omega) (by omega)
    have e := live_step hp j
    have hn := live_new hp j
    change live n Q o k = insert (Q.get j).left (insert (Q.get j).right ((live n Q o (k+1)).erase (n+k))) at e
    constructor
    · rw [e]
      have ha := Finset.card_insert_le (Q.get j).left (insert (Q.get j).right ((live n Q o (k+1)).erase (n+k)))
      have hb := Finset.card_insert_le (Q.get j).right ((live n Q o (k+1)).erase (n+k))
      have he := Finset.card_erase_add_one hn
      change ((live n Q o (k+1)).erase (n+k)).card + 1 = (live n Q o (k+1)).card at he
      omega
    · intro x y h
      apply hd x y
      intro i hi
      by_cases hh : i = n+k
      · subst i
        change val Q (n+j.val) x = val Q (n+j.val) y
        rw [wireLaw hp j,wireLaw hp j]
        exact congrArg₂ _ (h _ (by rw [e]; simp)) (h _ (by rw [e]; simp))
      · exact h _ (by rw [e]; simp [hh,hi])

theorem live_start {n : Nat} {Q : List BinaryGate} {o : Nat} (hp : @Proper n Q o)
    (he : ∀ i : Fin n, Essential (val Q o) i) : live n Q o 0 = Finset.range n := by
  ext k
  constructor
  · intro h
    simpa using (Finset.mem_filter.mp h).1
  · intro h
    let i : Fin n := ⟨k,Finset.mem_range.mp h⟩
    by_contra hn
    obtain ⟨x,y,hxy,ho⟩ := he i
    apply ho
    apply (live_props hp 0 (by omega)).2 x y
    intro t ht
    have ht' : t < n := by simpa using (Finset.mem_filter.mp ht).1
    let a : Fin n := ⟨t,ht'⟩
    exact (val_input Q a x).trans ((hxy a (fun e => hn ((show t = k from congrArg Fin.val e) ▸ ht))).trans (val_input Q a y).symm)
theorem edge_pair {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : Fin n) :
    edge G (fun k => decide (k=a ∨ k=b)) = decide (G.Adj a b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,hu,h₁ | h₁,h₂ | h₂⟩ <;> subst u <;> subst v
    · exact (G.loopless.irrefl _ hu).elim
    · exact hu
    · exact hu.symm
    · exact (G.loopless.irrefl _ hu).elim
  · intro h
    exact ⟨a,b,h,Or.inl rfl,Or.inr rfl⟩

def addBits {n : Nat} (x y : Fin n → Bool) := fun i => x i ^^ y i

def unitBit {n : Nat} (i : Fin n) : Fin n → Bool := fun j => decide (j=i)

def Aff {n : Nat} (f : Fn n) : Prop :=
  ∀ x y, f (addBits x y) = (f x ^^ f y ^^ f (fun _ => false))

def Indep {n : Nat} (f : Fn n) (i : Fin n) : Prop :=
  ∀ x b, f (Function.update x i b) = f x

def Flips {n : Nat} (f : Fn n) (i : Fin n) : Prop :=
  ∀ x, f (Function.update x i false) ≠ f (Function.update x i true)

def Own {n : Nat} (V : Nat → Fn n) (S : Finset Nat) (w : Nat) (i : Fin n) : Prop :=
  ∀ a ∈ S, a ≠ w → Indep (V a) i

def Sensitive {n : Nat} (f : Fn n) (i : Fin n) (x : Fin n → Bool) : Prop :=
  f (Function.update x i false) ≠ f (Function.update x i true)

theorem aff_xor {n : Nat} {f g : Fn n} (hf : Aff f) (hg : Aff g) (p : Bool) :
    Aff (fun x => f x ^^ g x ^^ p) := by
  intro x y
  simp only [hf x y,hg x y]
  have eq : ∀ a b c d e f g : Bool, ((a ^^ b ^^ c) ^^ (d ^^ e ^^ f) ^^ g) =
      ((a ^^ d ^^ g) ^^ (b ^^ e ^^ g) ^^ (c ^^ f ^^ g)) := by decide
  exact eq ..

theorem aff_const {n : Nat} (f : Fn n) (hf : Aff f)
    (h : ∀ j, f (unitBit j) = f (fun _ => false)) : ∀ x, f x = f (fun _ => false) := by
  have aux (S : Finset (Fin n)) : f (fun i => decide (i ∈ S)) = f (fun _ => false) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have eq : (fun i => decide (i ∈ insert a S)) = addBits (unitBit a) (fun i => decide (i ∈ S)) := by
        funext i
        by_cases hi : i = a
        · subst i
          simp [addBits,unitBit,ha]
        · simp [addBits,unitBit,hi]
      rw [eq,hf,h,ih]
      simp
  intro x
  have eq : (fun i => decide (i ∈ Finset.univ.filter (fun j => x j))) = x := by funext i; simp
  rw [← eq]
  exact aux _

theorem twoNbr {n : Nat} (hn : 5 ≤ n) (i : Fin n) :
    ∃ a b, (cycleG n hn).Adj i a ∧ (cycleG n hn).Adj i b ∧ a ≠ b ∧ ¬(cycleG n hn).Adj a b := by
  let a : Fin n := ⟨if i.val=0 then n-1 else i.val-1,by split <;> omega⟩
  let b : Fin n := ⟨if i.val+1=n then 0 else i.val+1,by split <;> omega⟩
  refine ⟨a,b,?_⟩
  change (near i a ∨ near a i) ∧ (near i b ∨ near b i) ∧ a ≠ b ∧ ¬(near a b ∨ near b a)
  have := i.isLt
  simp only [near,a,b]
  split <;> split <;> simp only [ne_eq,Fin.ext_iff] <;> grind

theorem sensitive_pair {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i a : Fin n)
    (ha : G.Adj i a) (x : Fin n → Bool) (hx : x i = false) (hat : x a = true) (hz : edge G x = false) :
    Sensitive (edge G) i x := by
  have eq : Function.update x i false = x := by rw [← hx,Function.update_eq_self]
  have ht : edge G (Function.update x i true) = true := decide_eq_true
    ⟨i,a,ha,by simp,by simpa [Function.update_of_ne ha.ne.symm] using hat⟩
  change edge G (Function.update x i false) ≠ edge G (Function.update x i true)
  rw [eq,hz,ht]
  decide

theorem aff_slice {n : Nat} (hn : 5 ≤ n) (i : Fin n) (f : Fn n) (hf : Aff f) (hi : Indep f i) (c : Bool)
    (hc : ∀ x, Sensitive (@edge n (cycleG n hn) (cycleDec n hn)) i x → f x = c) :
    ∀ x, f x = f (fun _ => false) := by
  let G := cycleG n hn
  let := cycleDec n hn
  have one (a : Fin n) (ha : G.Adj i a) : f (unitBit a) = c := by
    apply hc
    apply sensitive_pair G i a ha
    · simp [unitBit,ha.ne]
    · simp [unitBit]
    · exact edge_single G a
  have both (a b : Fin n) (ha : G.Adj i a) (hb : b ≠ i) (hab : a ≠ b) (he : ¬G.Adj a b) :
      f (addBits (unitBit a) (unitBit b)) = c := by
    apply hc
    apply sensitive_pair G i a ha
    · simp [addBits,unitBit,ha.ne,hb.symm]
    · simp [addBits,unitBit,hab]
    · have eq : addBits (unitBit a) (unitBit b) = (fun k => decide (k=a ∨ k=b)) := by
        funext k
        by_cases e : k = a
        · subst k
          simp [addBits,unitBit,hab]
        · simp [addBits,unitBit,e]
      rw [eq,edge_pair]
      exact decide_eq_false he
  obtain ⟨a,b,ha,hb,hab,hne⟩ := twoNbr hn i
  have eq0 : f (fun _ => false) = c := by
    have hh := both a b ha hb.ne.symm hab hne
    rw [hf,one a ha,one b hb] at hh
    simpa using hh
  apply aff_const f hf
  intro j
  rw [eq0]
  by_cases hj : j = i
  · subst j
    have eq : Function.update (fun _ : Fin n => false) i true = unitBit i := by
      funext k
      by_cases h : k=i <;> simp [h,unitBit]
    exact (eq ▸ hi (fun _ => false) true).trans eq0
  · obtain ⟨v,hv,hjv,hnv⟩ := privateNbr hn i j (Ne.symm hj)
    have hh := both v j hv hj hjv (fun e => hnv e.symm)
    rw [hf,one v hv,eq0] at hh
    cases e : c <;> simpa [e] using hh

theorem projection {n : Nat} (hn : 5 ≤ n) (i j : Fin n) (hne : i ≠ j) :
    ∃ x : Fin n → Bool, ∀ a b, @edge n (cycleG n hn) (cycleDec n hn)
      (Function.update (Function.update x i a) j b) = b := by
  let G := cycleG n hn
  let := cycleDec n hn
  obtain ⟨v,hv,hvi,hiv⟩ := privateNbr hn j i hne.symm
  have hjv := hv.ne
  have hiv' := Ne.symm hvi
  refine ⟨unitBit v,fun a b => ?_⟩
  cases b with
  | true =>
    exact decide_eq_true ⟨j,v,hv,by simp,by simp [Function.update_of_ne hv.ne.symm,Function.update_of_ne hvi,unitBit]⟩
  | false =>
    cases a with
    | false =>
      have eq : Function.update (Function.update (unitBit v) i false) j false = unitBit v := by
        funext k
        by_cases e : k=j <;> by_cases e' : k=i <;> simp_all [unitBit,Function.update_of_ne]
      rw [eq]
      exact edge_single G v
    | true =>
      have eq : Function.update (Function.update (unitBit v) i true) j false = (fun k => decide (k=i ∨ k=v)) := by
        funext k
        by_cases e : k=j <;> by_cases e' : k=i <;> simp_all [unitBit,Function.update_of_ne]
      rw [eq,edge_pair]
      exact decide_eq_false hiv
def Determines {n : Nat} (V : Nat → Fn n) (S : Finset Nat) (f : Fn n) : Prop :=
  ∀ x y, (∀ a ∈ S, V a x = V a y) → f x = f y

theorem own_move {n : Nat} {V : Nat → Fn n} {S T : Finset Nat} {u w : Nat} {i : Fin n}
    (h : Own V S u i) (gone : u ∉ T) (old : ∀ z ∈ T, z ≠ w → z ∈ S) : Own V T w i := by
  intro z hz hzw
  exact h z (old z hz hzw) (fun e => gone (e ▸ hz))

theorem proj_collide : ∀ (op : Bool → Bool → Bool) (p q : Bool → Bool),
    p false ≠ p true → (∃ b, op false b ≠ op true b) →
    ∃ a b, op (p a) (q false) = op (p b) (q true) := by decide

theorem escape {n : Nat} (hn : 5 ≤ n) {V : Nat → Fn n} {T : Finset Nat} {w : Nat}
    (det : Determines V T (@edge n (cycleG n hn) (cycleDec n hn)))
    (a b : Fn n) (op : Bool → Bool → Bool) (he : ∀ x, V w x = op (a x) (b x))
    {i j : Fin n} (ownI : Own V T w i) (ownJ : Own V T w j)
    (ha : Indep a j) (hb : Indep b i) (rev : Flips a i) (essential : ∃ y, op false y ≠ op true y) : False := by
  have hne : i ≠ j := by
    rintro rfl
    exact rev (fun _ => false) ((ha _ false).trans (ha _ true).symm)
  obtain ⟨x,hx⟩ := projection hn i j hne
  let z (p q : Bool) := Function.update (Function.update x i p) j q
  have eqA (p q : Bool) : a (z p q) = a (Function.update x i p) := ha _ _
  have eqB (p q : Bool) : b (z p q) = b (Function.update x j q) := by
    dsimp [z]
    rw [Function.update_comm hne, hb]
  obtain ⟨p,q,hpq⟩ := proj_collide op (fun u => a (Function.update x i u)) (fun u => b (Function.update x j u))
    (rev x) essential
  have eq := det (z p false) (z q true) (by
    intro t ht
    by_cases e : t = w
    · subst t
      rw [he,he,eqA,eqA,eqB,eqB]
      exact hpq
    · have ai := ownI t ht e
      have aj := ownJ t ht e
      change V t (Function.update _ j false) = V t (Function.update _ j true)
      rw [aj,aj,ai,ai])
  exact Bool.noConfusion ((hx p false).symm.trans (eq.trans (hx q true)))

theorem xor_form : ∀ op : Bool → Bool → Bool,
    (∀ y, op false y ≠ op true y) → (∃ x, op x false ≠ op x true) →
    ∃ p : Bool, ∀ a b, op a b = (a ^^ b ^^ p) := by decide

theorem straight {n : Nat} (hn : 5 ≤ n) {V : Nat → Fn n} {T : Finset Nat} {w : Nat}
    (det : Determines V T (@edge n (cycleG n hn) (cycleDec n hn)))
    (a b : Fn n) (op : Bool → Bool → Bool) (he : ∀ x, V w x = op (a x) (b x))
    {i : Fin n} (ownI : Own V T w i) (hb : Indep b i) (rev : Flips a i)
    (affA : Aff a) (affB : Aff b) (varies : ∀ c, ¬∀ x, b x = c)
    (essential : ∃ x, op x false ≠ op x true) : Aff (V w) ∧ Flips (V w) i := by
  have span (y : Bool) : ∃ x, Sensitive (@edge n (cycleG n hn) (cycleDec n hn)) i x ∧ b x = y := by
    by_contra! avoid
    apply varies (b (fun _ => false))
    apply aff_slice hn i b affB hb (!y)
    intro x hx
    have hh := avoid x hx
    cases e : b x <;> cases y <;> simp_all
  have perm (y : Bool) : op false y ≠ op true y := by
    intro eq
    obtain ⟨x,hx,hval⟩ := span y
    apply hx
    apply det
    intro t ht
    by_cases et : t = w
    · subst t
      rw [he,he,hb,hb,hval]
      cases a (Function.update x i false) <;> cases a (Function.update x i true) <;> simp_all
    · have h := ownI t ht et
      rw [h,h]
  obtain ⟨p,hp⟩ := xor_form op perm essential
  have e : V w = fun x => a x ^^ b x ^^ p := funext fun x => (he x).trans (hp ..)
  rw [e]
  refine ⟨aff_xor affA affB p,?_⟩
  intro x
  simp only [hb x false,hb x true]
  intro hh
  exact rev x (Bool.xor_left_inj.mp (Bool.xor_left_inj.mp hh))

theorem gateVaries {n : Nat} (C : BinaryCircuit) (hc : Complex (val C.gates C.output : Fn n))
    (hmin : ∀ k, HasBinarySize n (val C.gates C.output) k → C.size ≤ k)
    (hp : @Proper n C.gates C.output) (j : Fin C.gates.length) :
    (∀ c, ¬∀ x : Fin n → Bool, val C.gates (C.gates.get j).left x = c) ∧
    (∀ c, ¬∀ x : Fin n → Bool, val C.gates (C.gates.get j).right x = c) := by
  have ep (a : Nat) (ha : a < n+j.val) (x : Fin n → Bool) : atWire C.gates j.val a x = val C.gates a x := by
    simpa only [atWire,prefix_full] using (prefix_stable (gateAt C.gates) (Nat.le_of_lt j.isLt) ha x).symm
  constructor
  · intro c h
    apply necessary C hc hmin j
    intro A hs
    have eq x := (ep _ (hp.2 j).1 x).trans (h x)
    simp only [eq]
    exact rep_map (hs (C.gates.get j).right) ((C.gates.get j).op c)
  · intro c h
    apply necessary C hc hmin j
    intro A hs
    have eq x := (ep _ (hp.2 j).2.1 x).trans (h x)
    simp only [eq]
    exact rep_map (hs (C.gates.get j).left) (fun a => (C.gates.get j).op a c)
def Good {n : Nat} (V : Nat → Fn n) (S : Finset Nat) (u : Nat) (r : Int) : Prop :=
  r ≤ 2 ∧ (r = -1 ∨ 0 < r → Aff (V u)) ∧
    (0 ≤ r → ∃ i, Own V S u i ∧ (0 < r → Flips (V u) i))

def forkRank (z : Int) : Int := if 0 < z then -1 else -2

theorem fork_paid (z : Int) (hz : z ≤ 2) : z ≤ 4 + 2*forkRank z := by
  unfold forkRank
  split <;> omega

theorem fork_good {n : Nat} {V : Nat → Fn n} {S : Finset Nat} {u : Nat} {z : Int}
    (h : Good V S u z) (T : Finset Nat) : Good V T u (forkRank z) := by
  by_cases hh : 0 < z
  · simp only [forkRank,hh,Good]
    exact ⟨by decide,fun _ => h.2.1 (Or.inr hh),by omega⟩
  · have he : forkRank z = -2 := by simp [forkRank,hh]
    rw [he]
    exact ⟨by decide,by omega,by omega⟩

theorem zero_good {n : Nat} {V : Nat → Fn n} {T : Finset Nat} {w : Nat} {i : Fin n}
    (h : Own V T w i) : Good V T w 0 :=
  ⟨by decide,by omega,fun _ => ⟨i,h,by omega⟩⟩

theorem join_positive {n : Nat} (hn : 5 ≤ n) (V : Nat → Fn n) (S T : Finset Nat) (u v w : Nat)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (det : Determines V T (@edge n (cycleG n hn) (cycleDec n hn)))
    (op : Bool → Bool → Bool) (he : ∀ x, V w x = op (V u x) (V v x))
    (essL : ∃ b, op false b ≠ op true b) (essR : ∃ a, op a false ≠ op a true)
    (varR : ∀ c, ¬∀ x, V v x = c)
    (a b : Int) (ga : Good V S u a) (gb : Good V S v b) (pos : 0 < a)
    (moveU : 0 ≤ a → ∀ i, Own V S u i → Own V T w i)
    (moveV : 0 ≤ b → ∀ i, Own V S v i → Own V T w i) :
    ∃ z : Int, a+b ≤ z ∧ Good V T w z := by
  obtain ⟨i,oi,flip⟩ := ga.2.2 (by omega)
  have ni := moveU (by omega) i oi
  by_cases hb : 0 ≤ b
  · obtain ⟨j,oj,_⟩ := gb.2.2 hb
    exact (escape hn det _ _ op he ni (moveV hb j oj) (oj u hu huv) (oi v hv huv.symm) (flip pos) essL).elim
  by_cases eb : b = -1
  · have hh := straight hn det _ _ op he ni (oi v hv huv.symm) (flip pos)
      (ga.2.1 (Or.inr pos)) (gb.2.1 (Or.inl eb)) varR essR
    exact ⟨1,by have := ga.1; omega,by decide,fun _ => hh.1,fun _ => ⟨i,ni,fun _ => hh.2⟩⟩
  · exact ⟨0,by have := ga.1; omega,zero_good ni⟩

theorem join_rank {n : Nat} (hn : 5 ≤ n) (V : Nat → Fn n) (S T : Finset Nat) (u v w : Nat)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (det : Determines V T (@edge n (cycleG n hn) (cycleDec n hn)))
    (op : Bool → Bool → Bool) (he : ∀ x, V w x = op (V u x) (V v x))
    (essL : ∃ b, op false b ≠ op true b) (essR : ∃ a, op a false ≠ op a true)
    (varL : ∀ c, ¬∀ x, V u x = c) (varR : ∀ c, ¬∀ x, V v x = c)
    (a b : Int) (ga : Good V S u a) (gb : Good V S v b)
    (moveU : 0 ≤ a → ∀ i, Own V S u i → Own V T w i)
    (moveV : 0 ≤ b → ∀ i, Own V S v i → Own V T w i) :
    ∃ z : Int, a+b ≤ z ∧ Good V T w z := by
  by_cases ha : 0 < a
  · exact join_positive hn V S T u v w hu hv huv det op he essL essR varR a b ga gb ha moveU moveV
  by_cases hb : 0 < b
  · simpa only [add_comm b a] using join_positive hn V S T v u w hv hu huv.symm det
      (fun s t => op t s) he essR essL varL b a gb ga hb moveV moveU
  by_cases h₁ : 0 ≤ a
  · obtain ⟨i,oi,_⟩ := ga.2.2 h₁
    exact ⟨0,by omega,zero_good (moveU h₁ _ oi)⟩
  by_cases h₂ : 0 ≤ b
  · obtain ⟨i,oi,_⟩ := gb.2.2 h₂
    exact ⟨0,by omega,zero_good (moveV h₂ _ oi)⟩
  exact ⟨-2,by omega,by decide,by omega,by omega⟩
theorem sum_remove (S : Finset Nat) (a : Nat) (f : Nat → Int) :
    (∑ i ∈ S, f i) = (∑ i ∈ S.erase a, f i) + (if a ∈ S then f a else 0) := by
  by_cases h : a ∈ S
  · simp [h]
  · simp [h]

theorem sum_remove_two (S : Finset Nat) {a b : Nat} (hne : a ≠ b) (f : Nat → Int) :
    (∑ i ∈ S, f i) = (∑ i ∈ (S.erase a).erase b, f i) +
      (if a ∈ S then f a else 0) + (if b ∈ S then f b else 0) := by
  have h := sum_remove S a f
  have h' := sum_remove (S.erase a) b f
  simp [hne.symm] at h'
  omega

def readRank (S : Finset Nat) (r : Nat → Int) (u : Nat) := if u ∈ S then forkRank (r u) else r u

def writeRank (r : Nat → Int) (u v w : Nat) (z : Int) (a : Nat) :=
  if a = w then z else if a = u ∨ a = v then forkRank (r a) else r a

theorem pay_step (S T : Finset Nat) (u v w : Nat) (r : Nat → Int) (z : Int)
    (he : S = insert u (insert v (T.erase w))) (hw : w ∈ T) (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) (hu : r u ≤ 2) (hv : r v ≤ 2)
    (hj : readRank T r u + readRank T r v ≤ z) :
    (∑ i ∈ S, (r i + 4)) ≤ (∑ i ∈ T, (writeRank r u v w z i + 4)) + 4 := by
  let q := writeRank r u v w z
  have old := sum_remove_two S huv (fun i => r i + 4)
  have nu := sum_remove T w (fun i => q i + 4)
  have nt := sum_remove_two (T.erase w) huv (fun i => q i + 4)
  have hmemU : u ∈ S := he ▸ Finset.mem_insert_self ..
  have hmemV : v ∈ S := he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have eq : (S.erase u).erase v = ((T.erase w).erase u).erase v := by
    rw [he]
    ext i
    simp
    tauto
  have same : (∑ i ∈ (S.erase u).erase v, (r i+4)) =
      (∑ i ∈ ((T.erase w).erase u).erase v, (q i+4)) := by
    rw [eq]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_erase] at hi
    simp [q,writeRank,hi.1,hi.2.1,hi.2.2.1]
  simp only [hmemU,hmemV,ite_true] at old
  simp only [hw,ite_true] at nu
  have hqw : q w = z := by simp [q,writeRank]
  have hqu : q u = forkRank (r u) := by simp [q,writeRank,huw]
  have hqv : q v = forkRank (r v) := by simp [q,writeRank,hvw]
  rw [hqw] at nu
  have ue : u ∈ T.erase w ↔ u ∈ T := by simp [huw]
  have ve : v ∈ T.erase w ↔ v ∈ T := by simp [hvw]
  simp only [ue,ve,hqu,hqv] at nt
  change _ ≤ (∑ i ∈ T, (q i + 4)) + 4
  have pu := fork_paid _ hu
  have pv := fork_paid _ hv
  by_cases ku : u ∈ T <;> by_cases kv : v ∈ T <;> simp only [readRank,ku,kv,ite_true,ite_false] at hj nt <;> omega

theorem old_good {n : Nat} (V : Nat → Fn n) (S T : Finset Nat) (u v w t : Nat)
    (hu : u ∈ S) (hv : v ∈ S) (htu : t ≠ u) (htv : t ≠ v) (r : Int) (hg : Good V S t r)
    (old : ∀ a ∈ T, a ≠ w → a ∈ S)
    (op : Bool → Bool → Bool) (he : ∀ x, V w x = op (V u x) (V v x)) : Good V T t r := by
  refine ⟨hg.1,hg.2.1,?_⟩
  intro hr
  obtain ⟨i,hi,hf⟩ := hg.2.2 hr
  refine ⟨i,?_,hf⟩
  intro a ha hat
  by_cases eq : a = w
  · subst a
    intro x b
    rw [he,he,hi u hu htu.symm,hi v hv htv.symm]
  · exact hi a (old a ha eq) hat

theorem count_cycle {n : Nat} (hn : 5 ≤ n) (Q : List BinaryGate) (o : Nat) (hp : @Proper n Q o)
    (hf : val Q o = @edge n (cycleG n hn) (cycleDec n hn))
    (hvar : ∀ j : Fin Q.length, (∀ c, ¬∀ x : Fin n → Bool, val Q (Q.get j).left x = c) ∧
      (∀ c, ¬∀ x : Fin n → Bool, val Q (Q.get j).right x = c))
    (hstart : live n Q o 0 = Finset.range n) :
    n+(n+1)/2 ≤ Q.length+1 := by
  let V (a : Nat) : Fn n := val Q a
  have process (k : Nat) (hk : k ≤ Q.length) : ∃ r : Nat → Int,
      (∀ a ∈ live n Q o k, Good V (live n Q o k) a (r a)) ∧
      6*(n : Int) ≤ (∑ i ∈ live n Q o k, (r i+4)) + 4*(k : Int) := by
    induction k with
    | zero =>
      rw [hstart]
      refine ⟨fun _ => 2,?_,by simp; omega⟩
      intro a ha
      let i : Fin n := ⟨a,Finset.mem_range.mp ha⟩
      have hi (x : Fin n → Bool) : V a x = x i := val_input Q i x
      refine ⟨le_rfl,fun _ x y => by simp [hi,addBits],fun _ => ⟨i,?_,?_⟩⟩
      · intro b hb hba x c
        let j : Fin n := ⟨b,Finset.mem_range.mp hb⟩
        have hj : j ≠ i := fun e => hba (congrArg Fin.val e)
        exact (val_input Q j _).trans ((Function.update_of_ne hj ..).trans (val_input Q j _).symm)
      · intro _ x
        simp [hi]
    | succ k ih =>
      obtain ⟨r,hg,hs⟩ := ih (by omega)
      let j : Fin Q.length := ⟨k,by omega⟩
      let u := (Q.get j).left
      let v := (Q.get j).right
      let w := n+k
      let S := live n Q o k
      let T := live n Q o (k+1)
      have hl := hp.2 j
      have he : S = insert u (insert v (T.erase w)) := live_step hp j
      have hw : w ∈ T := live_new hp j
      have hu : u ∈ S := he ▸ Finset.mem_insert_self ..
      have hv : v ∈ S := he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      have old (a : Nat) (ha : a ∈ T) (hne : a ≠ w) : a ∈ S := by
        rw [he]
        simp [ha,hne]
      have law (x : Fin n → Bool) : V w x = (Q.get j).op (V u x) (V v x) := wireLaw hp j x
      have det : Determines V T (@edge n (cycleG n hn) (cycleDec n hn)) := by
        rw [← hf]
        exact (live_props hp (k+1) hk).2
      have rd (a : Nat) (ha : a ∈ S) : Good V S a (readRank T r a) := by
        by_cases keep : a ∈ T
        · simpa only [readRank,keep,ite_true] using fork_good (hg a ha) S
        · simpa only [readRank,keep,ite_false] using hg a ha
      have mv (a : Nat) (h : 0 ≤ readRank T r a) (i : Fin n) (oi : Own V S a i) : Own V T w i := by
        apply own_move oi _ old
        intro h'
        simp [readRank,h',forkRank] at h
        split at h <;> omega
      obtain ⟨z,hz,hnew⟩ := join_rank hn V S T u v w hu hv hl.2.2.1 det (Q.get j).op law
        (by obtain ⟨b,hb⟩ := hl.2.2.2.1; exact ⟨b,hb.symm⟩)
        (by obtain ⟨a,ha⟩ := hl.2.2.2.2.1; exact ⟨a,ha.symm⟩)
        (hvar j).1 (hvar j).2 _ _ (rd u hu) (rd v hv) (mv u) (mv v)
      let r' := writeRank r u v w z
      refine ⟨r',?_,?_⟩
      · intro a ha
        by_cases e : a = w
        · subst a
          simpa only [r',writeRank,ite_true] using hnew
        have hin := old a ha e
        by_cases hit : a = u ∨ a = v
        · simpa only [r',writeRank,e,hit,ite_false,ite_true] using fork_good (hg a hin) T
        · simpa only [r',writeRank,e,hit,ite_false] using old_good V S T u v w a hu hv
            (fun h => hit (Or.inl h)) (fun h => hit (Or.inr h)) (r a) (hg a hin) old (Q.get j).op law
      · have hh := pay_step S T u v w r z he hw hl.2.2.1 (Nat.ne_of_lt hl.1) (Nat.ne_of_lt hl.2.1)
          (hg u hu).1 (hg v hv).1 hz
        change 6*(n : Int) ≤ (∑ i ∈ S, (r i + 4)) + 4*(k : Int) at hs
        change 6*(n : Int) ≤ (∑ i ∈ T, (writeRank r u v w z i + 4)) + 4*((k+1 : Nat) : Int)
        omega
  obtain ⟨r,hr,hbound⟩ := process Q.length le_rfl
  rw [live_end hp] at hr hbound
  have hout := hr o (by simp)
  have hfinal : r o ≤ 0 := by
    by_contra! hpos
    obtain ⟨i,_,hh⟩ := hout.2.2 (by omega)
    have h := hh hpos (fun _ => false)
    have hz : Function.update (fun _ : Fin n => false) i false = (fun _ => false) := Function.update_eq_self ..
    have hu : Function.update (fun _ : Fin n => false) i true = unitBit i := by
      funext t
      by_cases h : t=i <;> simp [unitBit,h]
    change val Q o _ ≠ val Q o _ at h
    have e : @edge n (cycleG n hn) (cycleDec n hn) (unitBit i) = false := @edge_single n _ (cycleDec n hn) i
    rw [hf,hz,hu,edge_zero,e] at h
    contradiction
  simp at hbound
  omega

theorem lower_cycle {n s : Nat} (hn : 5 ≤ n) (h : HasBinarySize n (@edge n (cycleG n hn) (cycleDec n hn)) s) :
    n+(n+1)/2 ≤ s+1 := by
  let G := cycleG n hn
  let := cycleDec n hn
  obtain ⟨C,hC,hf,hm⟩ := least h
  have eq : val C.gates C.output = edge G := funext hf
  have had (i : Fin n) : ∃ v, G.Adj i v := by
    let j : Fin n := ⟨(i.val+1) % n,Nat.mod_lt _ (by omega)⟩
    exact ⟨j,Or.inl ((near_iff i j).mpr rfl)⟩
  have hc : Complex (val C.gates C.output : Fn n) := by
    rw [eq]
    exact edge_complex G ⟨⟨0,by omega⟩,had _⟩
  have hp : @Proper n C.gates C.output := by
    constructor
    · by_contra! ht
      obtain ⟨x,y,hxy⟩ := hc.1
      exact hxy ((val_missing _ _ ht x).trans (val_missing _ _ ht y).symm)
    · intro j
      obtain ⟨hl,hr,hne,ha,hb⟩ := gateNormal C hc (eq ▸ hm) j
      exact ⟨hl,hr,hne,ha,hb,essentialGate C hc (eq ▸ hm) j⟩
  have ht := count_cycle hn C.gates C.output hp eq (gateVaries C hc (eq ▸ hm) hp)
    (live_start hp (fun i => by rw [eq]; exact edge_essential G i (had i)))
  change C.gates.length ≤ s at hC
  omega

end PEqualNP.Outside.L_meta_513_aux

theorem PEqualNP.Outside.L_meta_513 :
∀ n s : ℕ, 5 ≤ n → PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => decide (∃ i j : Fin n, (i.val + 1) % n = j.val ∧ x i = true ∧ x j = true)) s → n + (n + 1) / 2 ≤ s + 1 := by
  intro n s hn hs
  obtain ⟨C,hc,hf⟩ := hs
  exact PEqualNP.Outside.L_meta_513_aux.lower_cycle hn ⟨C,hc,fun x => (hf x).trans
    (PEqualNP.Outside.L_meta_513_aux.cycle_eq hn x).symm⟩
