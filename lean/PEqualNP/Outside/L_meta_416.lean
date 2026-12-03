import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_416_aux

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

def clampGate (n u : Nat) (c : Bool) (a : Nat → BinaryGate) (k : Nat) : BinaryGate :=
  ⟨fun b d => (a k).op (if u < n+k ∧ (a k).left = u then c else b)
    (if u < n+k ∧ (a k).right = u then c else d), (a k).left, (a k).right⟩

theorem same_clamp {n : Nat} (u : Nat) (c : Bool) (a : Nat → BinaryGate) (m : Nat) (x : Fin n → Bool)
    (h : ∀ k < m, u < n+k → val (firstGates a k) u x = c) :
    ∀ j, val (firstGates a m) j x = val (firstGates (clampGate n u c a) m) j x := by
  intro j
  apply compareSeq a (clampGate n u c a) x x (fun _ => False) m (fun _ _ => rfl) _ j (by simp)
  intro k hk _ ih
  have arg (l : Nat) : val (firstGates a k) l x =
      (if u < n+k ∧ l = u then c else val (firstGates (clampGate n u c a) k) l x) := by
    split
    · rename_i hh
      rw [hh.2]
      exact h k hk hh.1
    · exact ih l id
  exact congrArg₂ (a k).op (arg _) (arg _)

theorem same_wire {n : Nat} (u : Nat) (c : Bool) (a : Nat → BinaryGate) (m : Nat)
    (x : Fin n → Bool) (hu : u < n+m) :
    val (firstGates a m) u x = val (firstGates (clampGate n u c a) m) u x := by
  by_cases hi : u < n
  · exact (val_input _ ⟨u,hi⟩ x).trans (val_input _ ⟨u,hi⟩ x).symm
  · let k := u-n+1
    have hk : k ≤ m := by dsimp [k]; omega
    have h' : u < n+k := by dsimp [k]; omega
    rw [prefix_stable a hk h',prefix_stable (clampGate n u c a) hk h']
    exact same_clamp u c a k x (by intro t ht h; dsimp [k] at ht; omega) u

theorem combineRep {n : Nat} {A : List BinaryGate} {f g : Fn n} (hf : Rep A f) (hg : Rep A g)
    (op : Bool → Bool → Bool) : HasBinarySize n (fun x => op (f x) (g x)) (A.length+1) := by
  obtain ⟨l,p,hp⟩ := loose hf
  obtain ⟨r,q,hq⟩ := loose hg
  let t : BinaryGate := ⟨fun a b => op (p a) (q b),l,r⟩
  refine ⟨⟨A ++ [t],n+A.length⟩, by simp [BinaryCircuit.size],?_⟩
  intro x
  change val (A ++ [t]) _ x = _
  simp only [val_new,hp,hq,t]

theorem oneSide {n : Nat} (C : BinaryCircuit) (u : Nat) (cu b : Bool)
    (hu : u < n+C.size)
    (hmin : ∀ k, HasBinarySize n (val C.gates C.output) k → C.size ≤ k)
    (h : ∀ x : Fin n → Bool, val C.gates u x ≠ cu → val C.gates C.output x = b) :
    (Finset.univ.filter (fun k : Fin C.gates.length => u < n+k.val ∧
      ((C.gates.get k).left = u ∨ (C.gates.get k).right = u))).card ≤ 1 := by
  let a := gateAt C.gates
  let g := clampGate n u cu a
  let readU (k : Nat) := u < n+k ∧ ((a k).left = u ∨ (a k).right = u)
  let cost (k : Nat) := if readU k then 0 else 1
  obtain ⟨A,ha,hs⟩ := compilePrefix (n := n) g cost C.gates.length (by
    intro k hk hz D hd
    have hit : readU k := by by_contra e; simp [cost,e] at hz
    rcases hit with ⟨early,hl | hr⟩
    · simpa only [id_eq,g,clampGate,early,hl,and_self,ite_true,true_and] using rep_map (hd (a k).right)
        (fun d => (a k).op cu (if (a k).right = u then cu else d))
    · simpa only [id_eq,g,clampGate,early,hr,and_self,ite_true,true_and] using rep_map (hd (a k).left)
        (fun d => (a k).op (if (a k).left = u then cu else d) cu))
  let op (v f : Bool) := if v = cu then f else b
  have hout := combineRep (hs u) (hs C.output) op
  have eq (x : Fin n → Bool) :
      op (val (firstGates g C.gates.length) u x) (val (firstGates g C.gates.length) C.output x) =
        val C.gates C.output x := by
    have he := same_wire u cu a C.gates.length x hu
    change val (firstGates a C.gates.length) u x = val (firstGates g C.gates.length) u x at he
    rw [← he]
    have af : firstGates a C.gates.length = C.gates := prefix_full _
    rw [af]
    by_cases hv : val C.gates u x = cu
    · simp only [op,hv,ite_true]
      have hh := same_clamp u cu a C.gates.length x (fun k hk he =>
        (prefix_stable a (Nat.le_of_lt hk) he x).symm.trans (by rw [af]; exact hv)) C.output
      rw [af] at hh
      exact hh.symm
    · simp [op,hv,h x hv]
  obtain ⟨D,hD,hd⟩ := hout
  have hsz := hmin (A.length+1) ⟨D,hD,fun x => (hd x).trans (eq x)⟩
  change C.gates.length ≤ A.length+1 at hsz
  rw [← Fin.sum_univ_eq_sum_range] at ha
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (k : Fin C.gates.length) _ =>
    show cost k.val + (if readU k.val then 1 else 0) = 1 by by_cases he : readU k.val <;> simp [cost,he])
  simp only [Finset.sum_add_distrib] at hsum
  have hc : (∑ k : Fin C.gates.length, if readU k.val then 1 else 0) = (Finset.univ.filter
      (fun k : Fin C.gates.length => u < n+k.val ∧ ((C.gates.get k).left = u ∨ (C.gates.get k).right = u))).card := by
    simp only [readU,a,gateAt_eq,Finset.card_filter]
  rw [hc] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hsum
  omega

end PEqualNP.Outside.L_meta_416_aux

theorem PEqualNP.Outside.L_meta_416 :
∀ (n : ℕ) (C : PEqualNP.MetaComplexity.BinaryCircuit), (∀ s : ℕ, PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => C.eval (List.ofFn x)) s → C.size ≤ s) → (∃ x y : Fin n → Bool, C.eval (List.ofFn x) ≠ C.eval (List.ofFn y)) → ∀ u : ℕ, u < n + C.size → u ≠ C.output → (Finset.univ.filter (fun k : Fin C.gates.length => u < n + k.val ∧ ((C.gates.get k).left = u ∨ (C.gates.get k).right = u))).Nonempty → ((∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD u false = true → C.eval (List.ofFn x) = true) ∨ (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD u false = false → C.eval (List.ofFn x) = true) ∨ (∀ x : Fin n → Bool, C.eval (List.ofFn x) = true → (C.wires (List.ofFn x)).getD u false = true) ∨ (∀ x : Fin n → Bool, C.eval (List.ofFn x) = true → (C.wires (List.ofFn x)).getD u false = false)) → (Finset.univ.filter (fun k : Fin C.gates.length => u < n + k.val ∧ ((C.gates.get k).left = u ∨ (C.gates.get k).right = u))).card = 1 := by
  intro n C hm _ u hu _ hr h
  apply Nat.le_antisymm _ (Finset.card_pos.mpr hr)
  have hs := PEqualNP.Outside.L_meta_416_aux.oneSide (n := n) C u
  rcases h with h | h | h | h
  · exact hs false true hu hm (fun x hx => h x (Bool.eq_true_of_not_eq_false hx))
  · exact hs true true hu hm (fun x hx => h x (Bool.eq_false_iff.mpr hx))
  · apply hs true false hu hm
    intro x hx
    exact Bool.eq_false_iff.mpr (fun he => hx (h x he))
  · apply hs false false hu hm
    intro x hx
    exact Bool.eq_false_iff.mpr (fun he => hx (h x he))
