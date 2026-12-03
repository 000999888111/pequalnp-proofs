import PEqualNP.Defs
import Mathlib.Combinatorics.Pigeonhole

namespace PEqualNP.Outside.L_meta_60940_aux

abbrev Tuple (k n : Nat) := Fin k → Fin n
abbrev Menu (k n : Nat) := Fin k → Finset (Fin n)

def live {k n : Nat} (x : Menu k n) := Finset.univ.filter (fun a : Tuple k n => ∀ i, a i ∈ x i)

theorem live_eq {k n : Nat} (x : Menu k n) : live x = Fintype.piFinset x := by
  ext a
  simp [live]

theorem mem_live {k n : Nat} {x : Menu k n} {a : Tuple k n} : a ∈ live x ↔ ∀ i, a i ∈ x i := by
  simp [live]

theorem box_card {k n : Nat} (x : Menu k n) : (live x).card = ∏ i, (x i).card := by
  rw [live_eq,Fintype.card_piFinset]

theorem firstTerm (a b j : Nat) :
    a^(j+1) + (j+1)*b*a^j ≤ (a+b)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ (a^(j+1) + (j+1)*b*a^j)*(a+b) := by rw [pow_succ a (j+1), pow_succ a j]; ring_nf; omega
      _ ≤ (a+b)^(j+1)*(a+b) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem decay {t w d : Nat} (ht : 0 < t) (hd : 0 < d) (hw : t < d*w) :
    2*t^d < (t+w)^d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := Nat.mul_lt_mul_of_pos_right hw (pow_pos ht j)
  have h' := firstTerm t w j
  rw [pow_succ t j] at h' ⊢
  simp only [Nat.succ_eq_add_one] at h ⊢
  nlinarith only [h,h']

theorem hitting {D M : Type} [Fintype D] [Fintype M] [DecidableEq D] [DecidableEq M]
    (box : M → Finset D) (d l : Nat) (hd : 0 < d) (hl : 0 < l)
    (hM : Fintype.card M ≤ 2^l) (hD : Fintype.card D ≤ d*(l*d)) :
    ∃ H : Finset D, H.card ≤ l*d ∧ ∀ x, Disjoint H (box x) → (box x).card ≤ l*d := by
  classical
  let N := Fintype.card D
  let w := l*d
  by_cases small : N ≤ w
  · exact ⟨∅,by simp,fun x _ => (Finset.card_le_univ _).trans small⟩
  have cut := decay (t := N-w) (w := w) (d := d) (by omega) hd (by
    change N ≤ d*w at hD
    have : 0 < w := Nat.mul_pos hl hd
    omega)
  rw [Nat.sub_add_cancel (by omega)] at cut
  have bound : 2^l * (N-w)^w < N^w := by
    have h := Nat.pow_lt_pow_left cut (by omega : l ≠ 0)
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm d l] at h
    exact h
  let big := Finset.univ.filter (fun x : M => w < (box x).card)
  let bad := fun x : M => Fintype.piFinset (fun _ : Fin w => (box x)ᶜ)
  have few : (big.biUnion bad).card < Fintype.card (Fin w → D) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    apply lt_of_le_of_lt Finset.card_biUnion_le
    calc
      ∑ x ∈ big, (bad x).card ≤ ∑ _x ∈ big, (N-w)^w := by
        apply Finset.sum_le_sum
        intro x hx
        have hb := (Finset.mem_filter.mp hx).2
        simp only [bad,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
          Finset.card_compl]
        exact Nat.pow_le_pow_left (Nat.sub_le_sub_left hb.le _) _
      _ ≤ 2^l * (N-w)^w := by
        simpa using Nat.mul_le_mul_right ((N-w)^w) ((Finset.card_le_univ big).trans hM)
      _ < _ := bound
  have missing : ∃ f, f ∉ big.biUnion bad := by
    by_contra! h
    have eq := Finset.eq_univ_of_forall h
    rw [eq,Finset.card_univ] at few
    omega
  obtain ⟨f,hf⟩ := missing
  refine ⟨Finset.univ.image f,by simpa [w] using (Finset.card_image_le (s := Finset.univ) (f := f)),?_⟩
  intro x hx
  by_contra! h
  apply hf (Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩)
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Finset.mem_compl.mpr (fun hi => Finset.disjoint_left.mp hx (Finset.mem_image_of_mem f (Finset.mem_univ i)) hi)

theorem hitBox {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n) :
    ∃ H : Finset (Tuple k n), H.card ≤ k*n*(Nat.sqrt (n-1)+1)^(k-1) ∧
      ∀ x, Disjoint H (live x) → (live x).card ≤ k*n*(Nat.sqrt (n-1)+1)^(k-1) := by
  let c := (n-1).sqrt+1
  apply hitting live (c^(k-1)) (k*n) (pow_pos (by dsimp [c]; omega) _) (Nat.mul_pos (by omega) hn)
  · simp [Menu,Fintype.card_finset,← pow_mul,Nat.mul_comm]
  · have hc : n ≤ c*c := by
      have h := Nat.lt_succ_sqrt (n-1)
      change n-1 < c*c at h
      omega
    have hpow := Nat.pow_le_pow_left hc (k-1)
    rw [mul_pow] at hpow
    have hkn : n ≤ k*n := by nlinarith
    simp only [Tuple,Fintype.card_fun,Fintype.card_fin]
    calc
      n^k = n*n^(k-1) := by
        calc
          _ = n^((k-1)+1) := congrArg (n^·) (by omega)
          _ = _ := by rw [pow_succ, Nat.mul_comm]
      _ ≤ (k*n)*(c^(k-1)*c^(k-1)) := Nat.mul_le_mul hkn hpow
      _ = _ := by ring

theorem packing {k n w : Nat} (hn : 0 < n) (H : Finset (Tuple (k+1) n)) (hc : H.card ≤ w)
    (hx : ∀ x, Disjoint H (live x) → (live x).card ≤ w) :
    n*n.sqrt^k ≤ 2*w := by
  classical
  let s := n.sqrt
  have hs : 0 < s := Nat.sqrt_pos.mpr hn
  let P := s^k
  have hP : 0 < P := pow_pos hs k
  let col (j : Fin n) : Fin s := ⟨j.val / s % s,Nat.mod_lt _ hs⟩
  let label (b d : Fin s) : Fin n := ⟨b.val*s+d.val, by
    calc
      _ < (b.val+1)*s := by have := d.isLt; rw [Nat.add_mul]; omega
      _ ≤ s*s := Nat.mul_le_mul_right _ b.isLt
      _ ≤ n := Nat.sqrt_le n⟩
  have hcol (b d : Fin s) : col (label b d) = b := by
    apply Fin.ext
    change (b.val*s+d.val)/s % s = b.val
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hs,Nat.div_eq_of_lt d.isLt,Nat.zero_add,Nat.mod_eq_of_lt b.isLt]
  let group (a : Tuple (k+1) n) := fun i : Fin k => col (a i.succ)
  let U := (Finset.univ : Finset (Fin k → Fin s))
  have cu : U.card = P := by simp [U,P]
  have hf : H.card < U.card*(w/P+1) := by
    rw [cu,Nat.mul_comm]
    exact lt_of_le_of_lt hc ((Nat.div_lt_iff_lt_mul hP).mp (by omega))
  obtain ⟨b,_,hb⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := group) hf
  let F := H.filter (fun a => group a = b)
  let A := F.image (fun a => a 0)
  have hA : A.card ≤ w/P := (Finset.card_image_le.trans (show F.card ≤ w/P by exact Nat.le_of_lt_succ hb))
  let bank (i : Fin k) := Finset.univ.image (label (b i))
  have cb (i : Fin k) : (bank i).card = s := by
    have inj : Function.Injective (label (b i)) := by
      intro a d h
      have := congrArg Fin.val h
      apply Fin.ext
      dsimp [label] at this
      omega
    simp [bank,Finset.card_image_of_injective _ inj]
  let x : Menu (k+1) n := Fin.cons Aᶜ bank
  have dis : Disjoint H (live x) := by
    apply Finset.disjoint_left.mpr
    intro a ha hax
    have hm := mem_live.mp hax
    have hg : group a = b := by
      funext i
      have hi : a i.succ ∈ bank i := hm i.succ
      obtain ⟨d,_,hd⟩ := Finset.mem_image.mp hi
      change col (a i.succ) = b i
      rw [← hd,hcol]
    have h0 : a 0 ∈ Aᶜ := hm 0
    exact (Finset.mem_compl.mp h0) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hg⟩))
  have count := hx x dis
  rw [box_card,Fin.prod_univ_succ] at count
  change Aᶜ.card * (∏ i, (bank i).card) ≤ w at count
  simp only [cb,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.card_compl] at count
  have ba : A.card ≤ n := by simpa using Finset.card_le_univ A
  have small := (Nat.mul_le_mul_right P hA).trans (Nat.div_mul_le_self w P)
  change (n-A.card)*P ≤ w at count
  change n*P ≤ 2*w
  calc
    _ = ((n-A.card)+A.card)*P := by rw [Nat.sub_add_cancel ba]
    _ ≤ _ := by rw [Nat.add_mul]; omega

theorem coverWitness {k n : Nat} (hn : 0 < n) (x : Menu k n) :
    ∃ W ⊆ live x, W.card ≤ n ∧ (W.Nonempty ↔ (live x).Nonempty) ∧
      ∀ i j, ((live x).Nonempty ∧ j ∈ x i ↔ ∃ a ∈ W, a i = j) := by
  classical
  by_cases he : (live x).Nonempty
  · obtain ⟨z,hz⟩ := he
    let f (j : Fin n) : Tuple k n := fun i => if j ∈ x i then j else z i
    let W := Finset.univ.image f
    have sub : W ⊆ live x := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact mem_live.mpr (fun i => by dsimp [f]; split <;> first | assumption | exact mem_live.mp hz i)
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    refine ⟨W,sub,by simpa [W] using Finset.card_image_le (s := Finset.univ) (f := f),
      iff_of_true (Finset.univ_nonempty.image _) ⟨z,hz⟩,?_⟩
    intro i j
    exact ⟨fun ⟨_,hj⟩ => ⟨f j, Finset.mem_image_of_mem _ (Finset.mem_univ j),by simp [f,hj]⟩,
      fun ⟨a,ha,eq⟩ => ⟨⟨z,hz⟩,eq ▸ mem_live.mp (sub ha) i⟩⟩

  · exact ⟨∅,Finset.empty_subset _,by simp,by simp [he],by simp [he]⟩

theorem projection {k n w : Nat} (x : Menu k n) (V : Finset (Tuple k n)) (hV : V.card ≤ w)
    (h : ∀ a : Tuple k n, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i)
    (i : Fin k) (hfull : x i = Finset.univ) (hne : ∀ j, (x j).Nonempty) : n ≤ w := by
  classical
  choose f hf using hne
  have eq : V.image (fun t => t i) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    let a := Function.update f i j
    have ha (c : Fin k) : a c ∈ x c := by
      by_cases hc : c = i
      · simp [a,hc,hfull]
      · simpa [a,hc] using hf c
    obtain ⟨t,ht,he⟩ := h a ha i
    exact Finset.mem_image.mpr ⟨t,ht,by simpa [a] using he⟩
  have hle := Finset.card_image_le (s := V) (f := fun t => t i)
  rw [eq,Finset.card_univ,Fintype.card_fin] at hle
  omega

theorem localFloor {k n w : Nat} (hk : 2 ≤ k) (hn : 0 < n) (u : Menu k n)
    (hu : ∃ V : Finset (Tuple k n), V.card ≤ w ∧
      ∀ a : Tuple k n, (∀ i, a i ∈ u i) → ∀ i, ∃ t ∈ V, t i = a i)
    (hx : ∀ x : Menu k n, (∀ a : Tuple k n, (∀ i, a i ∈ u i) → ¬ ∀ i, a i ∈ x i) →
      ∃ V : Finset (Tuple k n), V.card ≤ w ∧
        ∀ a : Tuple k n, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i) : n ≤ w := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_cases hf : ∀ i, u i = Finset.univ
  · obtain ⟨V,hV,h⟩ := hu
    exact projection u V hV h ⟨0,by omega⟩ (hf _) (by simp [hf])
  obtain ⟨i,hi⟩ := not_forall.mp hf
  have missing : ∃ j, j ∉ u i := by
    by_contra! h
    exact hi (Finset.eq_univ_of_forall h)
  obtain ⟨j,hj⟩ := missing
  let x : Menu k n := Function.update (fun _ => Finset.univ) i {j}
  obtain ⟨V,hV,h⟩ := hx x (fun a hau hax => hj (by
    have eq : a i = j := Finset.mem_singleton.mp (by simpa [x] using hax i)
    rw [← eq]
    exact hau i))
  let z : Fin k := ⟨0,by omega⟩
  let o : Fin k := ⟨1,by omega⟩
  have other : ∃ c : Fin k, c ≠ i := by
    by_cases h : i = z
    · exact ⟨o,by rw [h]; intro he; have := congrArg Fin.val he; contradiction⟩
    · exact ⟨z,Ne.symm h⟩
  obtain ⟨c,hc⟩ := other
  apply projection x V hV h c (by simp [x,hc])
  intro d
  by_cases h : d = i <;> simp [x,h]

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem top_val (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem W_append (pre gs : List Gate) (x : List Bool) : W (pre ++ gs) x = W gs (W pre x) := by
  simp [W, Circuit.wires, List.foldl_append]

def OK (N : ℕ) (gs : List Gate) : Prop :=
  ∀ j (h : j < gs.length), (gs[j].op = GateOp.and ∨ gs[j].op = GateOp.or ∨ gs[j].op = GateOp.not) ∧ gs[j].inputs.length ≤ 2 ∧
    ∀ i ∈ gs[j].inputs, i < N + j

theorem OK_nil (N : ℕ) : OK N [] := by
  intro j h
  simp at h

theorem OK_snoc (N : ℕ) (gs : List Gate) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (u v : ℕ)
    (hok : OK N gs) (hu : u < N + gs.length) (hv : v < N + gs.length) : OK N (gs ++ [⟨op, [u, v]⟩]) := by
  intro j h
  by_cases hj : j < gs.length
  · rw [List.getElem_append_left hj]
    exact hok j hj
  · have e : j = gs.length := by
      rw [List.length_append, List.length_singleton] at h
      omega
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨hop, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv

theorem OK_ops (N : ℕ) (gs : List Gate) (hok : OK N gs) :
    ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
    g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact ⟨(hok j hj).1, (hok j hj).2.1⟩

theorem and_eval (l : List Bool) : GateOp.and.eval l = true ↔ ∀ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem or_eval (l : List Bool) : GateOp.or.eval l = true ↔ ∃ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem eval_step (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : Bool) (r : List Bool) :
    op.eval (op.eval [a, b] :: r) = op.eval (a :: b :: r) := by
  rcases hop with rfl | rfl
  · simp [GateOp.eval, Bool.and_assoc]
  · simp [GateOp.eval, Bool.or_assoc]

theorem chain (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) :
    ∀ (l : List ℕ) (gs : List Gate) (w0 : ℕ), OK N gs → w0 < N + gs.length →
      (∀ t ∈ l, t < N + gs.length) →
      ∃ (ext : List Gate) (w : ℕ), OK N (gs ++ ext) ∧ ext.length = l.length ∧ w < N + gs.length + ext.length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD w false = op.eval ((w0 :: l).map fun t => (W gs x).getD t false) := by
  intro l
  induction l with
  | nil =>
    intro gs w0 hok hw0 _
    refine ⟨[], w0, by simpa using hok, rfl, by simpa using hw0, by simp, ?_⟩
    intro x _
    rcases hop with rfl | rfl <;> simp [GateOp.eval]
  | cons t l ih =>
    intro gs w0 hok hw0 hl
    have ht : t < N + gs.length := hl t (by simp)
    have hop3 : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by
      rcases hop with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    obtain ⟨ext, w, hok', hlen, hw, hex, hv⟩ := ih (gs ++ [⟨op, [w0, t]⟩]) (N + gs.length)
      (OK_snoc N gs op hop3 w0 t hok hw0 ht) (by simp)
      (fun t' ht' => by
        have := hl t' (List.mem_cons_of_mem _ ht')
        rw [List.length_append, List.length_singleton]
        omega)
    have eapp : gs ++ [⟨op, [w0, t]⟩] ++ ext = gs ++ (⟨op, [w0, t]⟩ :: ext) := by simp
    refine ⟨⟨op, [w0, t]⟩ :: ext, w, by rw [← eapp]; exact hok', by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton] at hw
      rw [List.length_cons]
      omega
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · exact hex g hg
    · intro x hx
      rw [← eapp, hv x hx]
      have htop := top_val gs ⟨op, [w0, t]⟩ x
      rw [hx] at htop
      have hmap : (l.map fun t' => (W (gs ++ [⟨op, [w0, t]⟩]) x).getD t' false) =
          l.map fun t' => (W gs x).getD t' false := by
        apply List.map_congr_left
        intro t' ht'
        exact W_stable gs _ x t' (by rw [hx]; exact hl t' (List.mem_cons_of_mem _ ht'))
      rw [List.map_cons, htop, hmap]
      simp only [List.map_cons, List.map_nil]
      exact eval_step op hop _ _ _

theorem multi (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {ι : Type} [DecidableEq ι]
    (L : ι → List ℕ) : ∀ (T : Finset ι) (gs : List Gate) (c0 : ℕ), OK N gs → c0 < N + gs.length →
      (∀ a ∈ T, ∀ t ∈ L a, t < N + gs.length) →
      ∃ (ext : List Gate) (wire : ι → ℕ), OK N (gs ++ ext) ∧ ext.length = ∑ a ∈ T, (L a).length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ a ∈ T, wire a < N + gs.length + ext.length ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD (wire a) false = op.eval ((c0 :: L a).map fun t => (W gs x).getD t false) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro gs c0 hok _ _
    exact ⟨[], fun _ => 0, by simpa using hok, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    intro gs c0 hok hc hL
    obtain ⟨ext, wire, hok1, hlen1, hex1, hw1⟩ := ih gs c0 hok hc
      (fun a' ha' => hL a' (Finset.mem_insert_of_mem ha'))
    obtain ⟨ext2, w, hok2, hlen2, hw, hex2, hv⟩ := chain N op hop (L a) (gs ++ ext) c0 hok1
      (by rw [List.length_append]; omega)
      (fun t ht => by
        have := hL a (Finset.mem_insert_self a T) t ht
        rw [List.length_append]
        omega)
    refine ⟨ext ++ ext2, Function.update wire a w, by rw [← List.append_assoc]; exact hok2, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert ha, List.length_append, hlen1, hlen2]
      omega
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hex1 g h
      · exact hex2 g h
    · intro a' ha'
      by_cases e : a' = a
      · subst e
        rw [Function.update_self]
        refine ⟨by rw [List.length_append] at hw ⊢; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, hv x hx]
        congr 1
        apply List.map_congr_left
        intro t ht
        refine W_stable gs ext x t ?_
        rw [hx]
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hc
        · exact hL a' (Finset.mem_insert_self a' T) t ht
      · rw [Function.update_of_ne e]
        obtain ⟨hb, hv'⟩ := hw1 a' (Finset.mem_of_mem_insert_of_ne ha' e)
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, W_stable (gs ++ ext) ext2 x (wire a') (by
          rw [hx, List.length_append]
          omega), hv' x hx]

theorem wmono : ∀ gs : List Gate, (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ x y : List Bool, x.length = y.length → (∀ t, x.getD t false = true → y.getD t false = true) →
    ∀ t, (W gs x).getD t false = true → (W gs y).getD t false = true := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ x y _ hxy t
    simpa [W_nil] using hxy t
  | append_singleton gs g ih =>
    intro hops x y hlen hxy t
    have ih' := ih (fun g' hg' => hops g' (List.mem_append_left _ hg')) x y hlen hxy
    have hl : (W gs x).length = (W gs y).length := by rw [W_length, W_length, hlen]
    rw [W_snoc, W_snoc]
    by_cases ht : t < (W gs x).length
    · rw [List.getD_append _ _ _ _ ht, List.getD_append _ _ _ _ (hl ▸ ht)]
      exact ih' t
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
      by_cases h0 : t - (W gs y).length = 0
      · rw [h0, List.getD_cons_zero, List.getD_cons_zero]
        rcases hops g (by simp) with hg | hg
        · rw [hg, and_eval, and_eval]
          intro h b hb
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ih' i (h _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
        · rw [hg, or_eval, or_eval]
          rintro ⟨b, hb, hbt⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, ih' i hbt⟩
      · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hd]
        simp

theorem flat_len (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.length = k * n := by
  intro k
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    intro f
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih]
    ring

theorem flat_get (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool) (i : Fin k) (j : Fin n),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.getD (i.val * n + j.val) false = f i j := by
  intro k
  induction k with
  | zero => intro f i; exact i.elim0
  | succ k ih =>
    intro f i j
    rw [List.ofFn_succ, List.flatten_cons]
    induction i using Fin.cases with
    | zero =>
      rw [List.getD_append _ _ _ _ (by simp)]
      simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by
        rw [List.length_ofFn, Fin.val_succ]
        nlinarith)]
      have e : (i.succ.val * n + j.val) - (List.ofFn (fun j => f 0 j)).length = i.val * n + j.val := by
        rw [List.length_ofFn, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      rw [e]
      exact ih (fun i j => f i.succ j) i j

def inp (k n : ℕ) (x : Fin k → Finset (Fin n)) : List Bool :=
  (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false, true]

theorem inp_len (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).length = k * n + 2 := by
  rw [inp, List.length_append, flat_len]
  rfl

theorem idx_lt {k n : ℕ} (i : Fin k) (j : Fin n) : i.val * n + j.val < k * n := by
  have h1 : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n i.2
  have h2 := j.2
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem inp_lab (k n : ℕ) (x : Fin k → Finset (Fin n)) (i : Fin k) (j : Fin n) :
    (inp k n x).getD (i.val * n + j.val) false = decide (j ∈ x i) := by
  rw [inp, List.getD_append _ _ _ _ (by rw [flat_len]; exact idx_lt i j)]
  exact flat_get n k (fun i j => decide (j ∈ x i)) i j

theorem inp_false (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).getD (k * n) false = false := by
  rw [inp, List.getD_append_right _ _ _ _ (by rw [flat_len]), flat_len]
  simp

theorem inp_true (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).getD (k * n + 1) false = true := by
  rw [inp, List.getD_append_right _ _ _ _ (by rw [flat_len]; omega), flat_len]
  simp

theorem inp_mono (k n : ℕ) (x y : Fin k → Finset (Fin n)) (hxy : ∀ i, x i ⊆ y i) :
    ∀ t, (inp k n x).getD t false = true → (inp k n y).getD t false = true := by
  intro t
  by_cases ht : t < k * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at ht
      · exact h
    have hi : t / n < k := by
      rw [Nat.div_lt_iff_lt_mul hn]
      exact ht
    have e : t = (⟨t / n, hi⟩ : Fin k).val * n + (⟨t % n, Nat.mod_lt t hn⟩ : Fin n).val := by
      show t = t / n * n + t % n
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod t n).symm
    rw [e, inp_lab, inp_lab]
    intro h
    exact decide_eq_true (hxy _ (of_decide_eq_true h))
  · rw [inp, inp, List.getD_append_right _ _ _ _ (by rw [flat_len]; omega),
      List.getD_append_right _ _ _ _ (by rw [flat_len]; omega), flat_len, flat_len]
    exact id

theorem ncApp (G T : List Gate) (a b c : ℕ) : PEqualNP.NotBracket.notCount ⟨G ++ T, a⟩ =
    PEqualNP.NotBracket.notCount ⟨G, b⟩ + PEqualNP.NotBracket.notCount ⟨T, c⟩ := by
  simp [PEqualNP.NotBracket.notCount, List.filter_append]

theorem ncOneNot (g : Gate) (a : ℕ) (h : g.op = GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 1 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem ncOneOther (g : Gate) (a : ℕ) (h : g.op ≠ GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 0 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem nc_zero (gs : List Gate) (a : ℕ) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    PEqualNP.NotBracket.notCount ⟨gs, a⟩ = 0 := by
  induction gs with
  | nil => simp [PEqualNP.NotBracket.notCount]
  | cons g gs ih =>
    have e := ncApp [g] gs a a a
    rw [List.singleton_append] at e
    rw [e, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      ncOneOther g a (by rcases h g (by simp) with h' | h' <;> simp [h'])]

theorem nc_pos (gs : List Gate) (g : Gate) (hg : g ∈ gs) (h : g.op = GateOp.not) :
    1 ≤ PEqualNP.NotBracket.notCount ⟨gs, 0⟩ := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
  have e1 := ncApp s (g :: t) 0 0 0
  have e2 := ncApp [g] t 0 0 0
  rw [List.singleton_append] at e2
  rw [e1, e2, ncOneNot g 0 h]
  omega

theorem split_not : ∀ gs : List Gate,
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ 1 →
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) ∨
    ∃ (pre : List Gate) (g : Gate) (suf : List Gate), gs = pre ++ g :: suf ∧ g.op = GateOp.not ∧
      (∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧
      (∀ g' ∈ suf, g'.op = GateOp.and ∨ g'.op = GateOp.or) := by
  intro gs
  induction gs with
  | nil =>
    intro _ _
    left
    simp
  | cons g gs ih =>
    intro hops hnc
    have e := ncApp [g] gs 0 0 0
    rw [List.singleton_append] at e
    have hops' : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not :=
      fun g' hg' => hops g' (List.mem_cons_of_mem _ hg')
    by_cases hg : g.op = GateOp.not
    · rw [e, ncOneNot g 0 hg] at hnc
      right
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro g' hg'
      rcases hops' g' hg' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have := nc_pos gs g' hg' h
        omega
    · rw [e, ncOneOther g 0 hg] at hnc
      have hgao : g.op = GateOp.and ∨ g.op = GateOp.or := by
        rcases hops g (by simp) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hg
      rcases ih hops' (by omega) with h | ⟨pre, g0, suf, rfl, h1, h2, h3⟩
      · left
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hgao
        · exact h g' hg'
      · right
        refine ⟨g :: pre, g0, suf, rfl, h1, ?_, h3⟩
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hgao
        · exact h2 g' hg'

theorem mono_split (pre suf : List Gate) (g : Gate)
    (hpre : ∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or)
    (hsuf : ∀ g' ∈ suf, g'.op = GateOp.and ∨ g'.op = GateOp.or)
    (x y : List Bool) (hlen : x.length = y.length)
    (hxy : ∀ t, x.getD t false = true → y.getD t false = true)
    (htop : (W (pre ++ [g]) x).getD (x.length + pre.length) false = true →
      (W (pre ++ [g]) y).getD (x.length + pre.length) false = true) :
    ∀ t, (W (pre ++ g :: suf) x).getD t false = true → (W (pre ++ g :: suf) y).getD t false = true := by
  have e : pre ++ g :: suf = (pre ++ [g]) ++ suf := by simp
  rw [e, W_append (pre ++ [g]) suf x, W_append (pre ++ [g]) suf y]
  apply wmono suf hsuf
  · rw [W_length, W_length, hlen]
  · intro t
    by_cases ht : t < x.length + pre.length
    · rw [W_stable pre [g] x t ht, W_stable pre [g] y t (hlen ▸ ht)]
      exact wmono pre hpre x y hlen hxy t
    · by_cases ht2 : t = x.length + pre.length
      · subst ht2
        exact htop
      · intro h
        rw [List.getD_eq_default _ _ (by
          rw [W_length, List.length_append, List.length_singleton]
          omega)] at h
        exact absurd h (by simp)

theorem anti_top (pre : List Gate) (g : Gate) (hg : g.op = GateOp.not)
    (hpre : ∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or)
    (x y : List Bool) (hlen : x.length = y.length)
    (hxy : ∀ t, x.getD t false = true → y.getD t false = true) :
    (W (pre ++ [g]) y).getD (x.length + pre.length) false = true →
      (W (pre ++ [g]) x).getD (x.length + pre.length) false = true := by
  have h1 := top_val pre g x
  have h2 := top_val pre g y
  rw [← hlen] at h2
  rw [h1, h2, hg]
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons r rs =>
    simp only [GateOp.eval, List.map_cons, List.headD_cons]
    intro h
    cases hx : (W pre x).getD r false
    · rfl
    · have := wmono pre hpre x y hlen hxy r hx
      rw [this] at h
      exact absurd h (by simp)

theorem regions {k n : ℕ} (C : Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hnc : PEqualNP.NotBracket.notCount C ≤ 1) :
    ∃ top : (Fin k → Finset (Fin n)) → Bool,
      (∀ x y : Fin k → Finset (Fin n), (∀ i, x i ⊆ y i) → (top x = true → top y = true) →
        ∀ t, (W C.gates (inp k n x)).getD t false = true → (W C.gates (inp k n y)).getD t false = true) ∧
      ∀ x y : Fin k → Finset (Fin n), (∀ i, x i ⊆ y i) → top y = true → top x = true := by
  have hops3 : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have h1 := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1
  have hnc' : PEqualNP.NotBracket.notCount ⟨C.gates, 0⟩ ≤ 1 := hnc
  rcases split_not C.gates hops3 hnc' with h0 | ⟨pre, g, suf, hgs, hg, hpre, hsuf⟩
  · refine ⟨fun _ => true, ?_, ?_⟩
    · intro x y hxy _ t h
      exact wmono C.gates h0 _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) _ h
    · intro _ _ _ _
      rfl
  · rw [hgs]
    refine ⟨fun x => (W (pre ++ [g]) (inp k n x)).getD ((inp k n x).length + pre.length) false, ?_, ?_⟩
    · intro x y hxy htop t h
      dsimp only at htop
      refine mono_split pre suf g hpre hsuf _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) ?_ _ h
      intro h'
      have := htop h'
      rw [inp_len] at this ⊢
      exact this
    · intro x y hxy h
      dsimp only at h ⊢
      have h' : (W (pre ++ [g]) (inp k n y)).getD ((inp k n x).length + pre.length) false = true := by
        rw [inp_len] at h ⊢
        exact h
      exact anti_top pre g hg hpre _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) h'

theorem lower_joint {k n w : ℕ} (F : Finset (Fin k → Fin n)) (C : Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C) (hnc : PEqualNP.NotBracket.notCount C ≤ 1)
    (tap : (Fin k → Fin n) → ℕ)
    (hrep : ∀ x : Fin k → Finset (Fin n),
      (∀ a, (W C.gates (inp k n x)).getD (tap a) false = true → a ∈ F ∧ ∀ i, a i ∈ x i) ∧
      (Finset.univ.filter (fun a : Fin k → Fin n => (W C.gates (inp k n x)).getD (tap a) false = true)).card ≤ w ∧
      ((∃ a ∈ F, ∀ i, a i ∈ x i) → ∃ a, (W C.gates (inp k n x)).getD (tap a) false = true)) :
    ∃ H : Finset (Fin k → Fin n), H ⊆ F ∧ H.card ≤ w ∧
      ∀ x : Fin k → Finset (Fin n), (∀ a ∈ H, ¬ ∀ i, a i ∈ x i) →
        (F.filter (fun a => ∀ i, a i ∈ x i)).card ≤ w := by
  classical
  obtain ⟨top, hmono, hanti⟩ := regions (k := k) (n := n) C hfan hnc
  have hlow : ∀ x : Fin k → Finset (Fin n), top x = true →
      (F.filter (fun a => ∀ i, a i ∈ x i)).card ≤ w := by
    intro x hx
    refine (Finset.card_le_card ?_).trans (hrep x).2.1
    intro a ha
    obtain ⟨haF, hax⟩ := Finset.mem_filter.mp ha
    obtain ⟨a', ha'⟩ := (hrep (fun i => {a i})).2.2 ⟨a, haF, fun i => Finset.mem_singleton_self _⟩
    have ea : a' = a :=
      funext (fun i => Finset.mem_singleton.mp (((hrep (fun i => {a i})).1 a' ha').2 i))
    subst ea
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hmono _ x (fun i => Finset.singleton_subset_iff.mpr (hax i)) (fun _ => hx) _ ha'⟩
  by_cases hall : ∀ x, top x = true
  · exact ⟨∅, Finset.empty_subset _, by simp, fun x _ => hlow x (hall x)⟩
  · obtain ⟨x1, hx1⟩ := not_forall.mp hall
    have hT : ¬ top (fun _ => Finset.univ) = true :=
      fun h => hx1 (hanti x1 _ (fun i => Finset.subset_univ _) h)
    refine ⟨Finset.univ.filter (fun a : Fin k → Fin n =>
      (W C.gates (inp k n (fun _ => Finset.univ))).getD (tap a) false = true), ?_, (hrep _).2.1, ?_⟩
    · intro a ha
      exact ((hrep _).1 a (Finset.mem_filter.mp ha).2).1
    · intro x hdis
      by_cases hx : top x = true
      · exact hlow x hx
      · have hnone : ∀ a, ¬ (W C.gates (inp k n x)).getD (tap a) false = true := by
          intro a ha
          refine hdis a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) ((hrep x).1 a ha).2
          exact hmono x _ (fun i => Finset.subset_univ _) (fun h => absurd h hx) _ ha
        have he : F.filter (fun a => ∀ i, a i ∈ x i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
          obtain ⟨a', ha'⟩ := (hrep x).2.2 ⟨a, h1, h2⟩
          exact hnone a' ha'
        rw [he]
        simp

theorem construct2 {k n : ℕ} (F Bu : Finset (Fin k → Fin n)) :
    ∃ (gs : List Gate) (out : ℕ) (tap : (Fin k → Fin n) → ℕ), OK (k * n + 2) gs ∧
      PEqualNP.NotBracket.notCount ⟨gs, out⟩ ≤ 1 ∧
      gs.length ≤ (k + 3) * F.card + 1 ∧ out < k * n + 2 + gs.length ∧
      (∀ a, tap a < k * n + 2 + gs.length) ∧
      ∀ x : Fin k → Finset (Fin n),
        ((W gs (inp k n x)).getD out false = true ↔ ∃ a ∈ F, ∀ i, a i ∈ x i) ∧
        ∀ a, ((W gs (inp k n x)).getD (tap a) false = true ↔
          a ∈ F ∧ (∀ i, a i ∈ x i) ∧ (a ∈ Bu ∨ ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i)) := by
  classical
  obtain ⟨g1, w1, hok1, hlen1, hop1, hw1⟩ := multi (k * n + 2) GateOp.and (Or.inl rfl)
    (fun a : Fin k → Fin n => List.ofFn (fun i : Fin k => i.val * n + (a i).val)) F [] (k * n + 1)
    (OK_nil _) (by simp) (by
      intro a _ t ht
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ht
      have := idx_lt i (a i)
      simp only [List.length_nil]
      omega)
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hok1 hw1
  have hT : ∀ a ∈ F, ∀ x : Fin k → Finset (Fin n),
      ((W g1 (inp k n x)).getD (w1 a) false = true ↔ ∀ i, a i ∈ x i) := by
    intro a ha x
    rw [(hw1 a ha).2 _ (inp_len k n x), and_eval]
    constructor
    · intro h i
      have h1 := h _ (List.mem_map.mpr ⟨i.val * n + (a i).val,
        List.mem_cons_of_mem _ ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩), rfl⟩)
      rw [W_nil, inp_lab] at h1
      exact of_decide_eq_true h1
    · intro h b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [W_nil, inp_true]
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ht
        rw [W_nil, inp_lab]
        exact decide_eq_true (h i)
  obtain ⟨g2, wg, hok2, hlen2, hwg, hop2, hvg⟩ := chain (k * n + 2) GateOp.or (Or.inr rfl)
    ((F.filter (fun a => a ∈ Bu)).toList.map w1) g1 (k * n) hok1 (by omega) (by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      rw [Finset.mem_toList] at ha
      exact (hw1 a (Finset.mem_filter.mp ha).1).1)
  have hG : ∀ x : Fin k → Finset (Fin n), ((W (g1 ++ g2) (inp k n x)).getD wg false = true ↔
      ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i) := by
    intro x
    rw [hvg _ (inp_len k n x), or_eval]
    constructor
    · rintro ⟨b, hb, hbt⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [W_input g1 _ _ (by rw [inp_len]; omega), inp_false] at hbt
        exact absurd hbt (by simp)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        rw [Finset.mem_toList] at ha
        obtain ⟨haF, haB⟩ := Finset.mem_filter.mp ha
        exact ⟨a, haF, haB, (hT a haF x).mp hbt⟩
    · rintro ⟨a, haF, haB, hax⟩
      exact ⟨_, List.mem_map.mpr ⟨w1 a, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨a, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨haF, haB⟩), rfl⟩), rfl⟩, (hT a haF x).mpr hax⟩
  have hok3 : OK (k * n + 2) (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]]) :=
    OK_snoc _ _ GateOp.not (Or.inr (Or.inr rfl)) wg wg hok2 (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega)
  have hN : ∀ x : Fin k → Finset (Fin n),
      ((W (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]]) (inp k n x)).getD (k * n + 2 + (g1 ++ g2).length) false = true ↔
        ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i) := by
    intro x
    have htop := top_val (g1 ++ g2) (Gate.mk GateOp.not [wg, wg]) (inp k n x)
    rw [inp_len] at htop
    rw [htop, ← hG x]
    simp [GateOp.eval]
  obtain ⟨g4, w4, hok4, hlen4, hop4, hw4⟩ := multi (k * n + 2) GateOp.and (Or.inl rfl)
    (fun a : Fin k → Fin n => [w1 a]) (F.filter (fun a => a ∉ Bu)) (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]])
    (k * n + 2 + (g1 ++ g2).length) hok3 (by simp) (by
      intro a ha t ht
      rw [List.mem_singleton] at ht
      subst ht
      have := (hw1 a (Finset.mem_filter.mp ha).1).1
      simp only [List.length_append, List.length_singleton]
      omega)
  have hst : ∀ a ∈ F, ∀ (ex : List Gate) (x : Fin k → Finset (Fin n)),
      ((W (g1 ++ ex) (inp k n x)).getD (w1 a) false = true ↔ ∀ i, a i ∈ x i) := by
    intro a ha ex x
    rw [W_stable g1 ex _ _ (by rw [inp_len]; exact (hw1 a ha).1)]
    exact hT a ha x
  have hS4 : ∀ a ∈ F, a ∉ Bu → ∀ x : Fin k → Finset (Fin n),
      ((W (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (inp k n x)).getD (w4 a) false = true ↔
        (¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i) ∧ ∀ i, a i ∈ x i) := by
    intro a haF haB x
    rw [(hw4 a (Finset.mem_filter.mpr ⟨haF, haB⟩)).2 _ (inp_len k n x), and_eval]
    have e1 := hst a haF (g2 ++ [Gate.mk GateOp.not [wg, wg]]) x
    rw [← List.append_assoc] at e1
    constructor
    · intro h
      exact ⟨(hN x).mp (h _ (by simp)), e1.mp (h _ (by simp))⟩
    · rintro ⟨h1, h2⟩ b hb
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (hN x).mpr h1
      · exact e1.mpr h2
  obtain ⟨S, hSdef⟩ : ∃ S : (Fin k → Fin n) → ℕ, ∀ a, S a = if a ∈ Bu then w1 a else w4 a :=
    ⟨_, fun _ => rfl⟩
  have hSb : ∀ a ∈ F, S a < k * n + 2 + (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4).length := by
    intro a ha
    rw [hSdef]
    split_ifs with h
    · have := (hw1 a ha).1
      simp only [List.length_append]
      omega
    · have := (hw4 a (Finset.mem_filter.mpr ⟨ha, h⟩)).1
      simp only [List.length_append] at this ⊢
      omega
  have hS : ∀ a ∈ F, ∀ x : Fin k → Finset (Fin n),
      ((W (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (inp k n x)).getD (S a) false = true ↔
        (∀ i, a i ∈ x i) ∧ (a ∈ Bu ∨ ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i)) := by
    intro a ha x
    rw [hSdef]
    split_ifs with h
    · have e1 := hst a ha (g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) x
      rw [← List.append_assoc, ← List.append_assoc] at e1
      rw [e1]
      exact ⟨fun h' => ⟨h', Or.inl h⟩, fun h' => h'.1⟩
    · rw [hS4 a ha h x]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, Or.inr h1⟩
      · rintro ⟨h2, h1 | h1⟩
        · exact absurd h1 h
        · exact ⟨h1, h2⟩
  have hfalse : ∀ x : Fin k → Finset (Fin n),
      (W (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (inp k n x)).getD (k * n) false = false := by
    intro x
    rw [W_input _ _ _ (by rw [inp_len]; omega), inp_false]
  obtain ⟨g5, wo, hok5, hlen5, hwo, hop5, hvo⟩ := chain (k * n + 2) GateOp.or (Or.inr rfl)
    (F.toList.map w1) (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (k * n) hok4 (by omega) (by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      have := (hw1 a (Finset.mem_toList.mp ha)).1
      simp only [List.length_append]
      omega)
  refine ⟨g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4 ++ g5, wo, fun a => if a ∈ F then S a else k * n,
    hok5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ncApp _ g5 _ 0 0, ncApp _ g4 _ 0 0, ncApp _ [Gate.mk GateOp.not [wg, wg]] _ 0 0, ncApp g1 g2 _ 0 0,
      nc_zero g1 0 (fun g hg => Or.inl (hop1 g hg)), nc_zero g2 0 (fun g hg => Or.inr (hop2 g hg)),
      nc_zero g4 0 (fun g hg => Or.inl (hop4 g hg)), nc_zero g5 0 (fun g hg => Or.inr (hop5 g hg)),
      ncOneNot _ 0 rfl]
  · have h2 : (F.filter (fun a => a ∈ Bu)).card ≤ F.card := Finset.card_filter_le _ _
    have h4 : (F.filter (fun a => a ∉ Bu)).card ≤ F.card := Finset.card_filter_le _ _
    simp only [List.length_append, hlen1, hlen2, hlen4, hlen5, List.length_ofFn, Finset.sum_const,
      smul_eq_mul, List.length_map, Finset.length_toList, List.length_cons, List.length_nil]
    nlinarith
  · simp only [List.length_append] at hwo ⊢
    omega
  · intro a
    show (if a ∈ F then S a else k * n) < _
    split_ifs with h
    · have := hSb a h
      simp only [List.length_append] at this ⊢
      omega
    · omega
  · intro x
    refine ⟨?_, ?_⟩
    · rw [hvo _ (inp_len k n x), or_eval]
      constructor
      · rintro ⟨b, hb, hbt⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
        rcases List.mem_cons.mp ht with rfl | ht
        · rw [hfalse] at hbt
          exact absurd hbt (by simp)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
          have haF := Finset.mem_toList.mp ha
          have e1 := hst a haF (g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) x
          rw [← List.append_assoc, ← List.append_assoc] at e1
          exact ⟨a, haF, e1.mp hbt⟩
      · rintro ⟨a, haF, hax⟩
        have e1 := hst a haF (g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) x
        rw [← List.append_assoc, ← List.append_assoc] at e1
        exact ⟨_, List.mem_map.mpr ⟨w1 a, List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨a, Finset.mem_toList.mpr haF, rfl⟩), rfl⟩, e1.mpr hax⟩
    · intro a
      show (W _ _).getD (if a ∈ F then S a else k * n) false = true ↔ _
      split_ifs with haF
      · rw [W_stable _ g5 _ _ (by rw [inp_len]; exact hSb a haF), hS a haF x]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨haF, h1, h2⟩
        · rintro ⟨-, h1, h2⟩
          exact ⟨h1, h2⟩
      · rw [W_input _ _ _ (by rw [inp_len]; omega), inp_false]
        constructor
        · intro h
          exact absurd h (by simp)
        · rintro ⟨h, -⟩
          exact absurd h haF

theorem upper2 {k n w : ℕ} (F H : Finset (Fin k → Fin n)) (hHF : H ⊆ F) (hHc : H.card ≤ w)
    (hx : ∀ x : Fin k → Finset (Fin n), Disjoint H (F.filter (fun a => ∀ i, a i ∈ x i)) →
      (F.filter (fun a => ∀ i, a i ∈ x i)).card ≤ w) :
    ∃ C : Circuit, (PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (k * n + 2) C ∧ C.output < k * n + 2 + C.size ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧
      ∃ tap : (Fin k → Fin n) → Fin (k * n + 2 + C.size), ∀ x : Fin k → Finset (Fin n),
        Finset.univ.filter (fun a : Fin k → Fin n => (C.wires (inp k n x)).getD (tap a).val false = true) ⊆
          F.filter (fun a => ∀ i, a i ∈ x i) ∧
        (Finset.univ.filter (fun a : Fin k → Fin n =>
          (C.wires (inp k n x)).getD (tap a).val false = true)).card ≤ w ∧
        ((Finset.univ.filter (fun a : Fin k → Fin n =>
          (C.wires (inp k n x)).getD (tap a).val false = true)).Nonempty ↔
            (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
        (C.eval (inp k n x) = true ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty)) ∧
      C.size ≤ (k + 4) * (F.card + 1) := by
  classical
  obtain ⟨gs, out, tap, hok, hnc, hlen, hout, htap, hval⟩ := construct2 F H
  have hops := OK_ops _ gs hok
  refine ⟨⟨gs, out⟩, ⟨?_, ?_, hout, hnc, ⟨fun a => ⟨tap a, htap a⟩, ?_⟩⟩, ?_⟩
  · intro g hg
    refine ⟨?_, (hops g hg).2⟩
    rcases (hops g hg).1 with h | h | h <;> simp [h]
  · intro j hj i hi
    have hj' : j < gs.length := hj
    have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, out⟩ j = gs[j] := by
      show gs.getD j _ = gs[j]
      rw [List.getD_eq_getElem _ _ hj']
    rw [e] at hi
    exact (hok j hj').2.2 i hi
  · intro x
    obtain ⟨ho, ht⟩ := hval x
    have hmem : ∀ a : Fin k → Fin n,
        a ∈ Finset.univ.filter (fun a : Fin k → Fin n =>
          (Circuit.wires ⟨gs, out⟩ (inp k n x)).getD (tap a) false = true) ↔
        a ∈ F ∧ (∀ i, a i ∈ x i) ∧ (a ∈ H ∨ ¬ ∃ b ∈ F, b ∈ H ∧ ∀ i, b i ∈ x i) := by
      intro a
      rw [Finset.mem_filter]
      have := ht a
      constructor
      · rintro ⟨-, h⟩
        exact this.mp h
      · intro h
        exact ⟨Finset.mem_univ _, this.mpr h⟩
    have hsub : Finset.univ.filter (fun a : Fin k → Fin n =>
        (Circuit.wires ⟨gs, out⟩ (inp k n x)).getD (tap a) false = true) ⊆
          F.filter (fun a => ∀ i, a i ∈ x i) := by
      intro a ha
      obtain ⟨h1, h2, -⟩ := (hmem a).mp ha
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    have hbox : (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty ↔ ∃ a ∈ F, ∀ i, a i ∈ x i := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
      · rintro ⟨a, h1, h2⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    refine ⟨hsub, ?_, ⟨fun h => h.mono hsub, ?_⟩, ?_⟩
    · by_cases hg : ∃ b ∈ F, b ∈ H ∧ ∀ i, b i ∈ x i
      · refine (Finset.card_le_card ?_).trans hHc
        intro a ha
        obtain ⟨-, -, h3 | h3⟩ := (hmem a).mp ha
        · exact h3
        · exact absurd hg h3
      · refine (Finset.card_le_card hsub).trans (hx x ?_)
        rw [Finset.disjoint_left]
        intro a haH hax
        exact hg ⟨a, hHF haH, haH, (Finset.mem_filter.mp hax).2⟩
    · rintro ⟨a, ha⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      by_cases hg : ∃ b ∈ F, b ∈ H ∧ ∀ i, b i ∈ x i
      · obtain ⟨b, hbF, hbH, hbx⟩ := hg
        exact ⟨b, (hmem b).mpr ⟨hbF, hbx, Or.inl hbH⟩⟩
      · exact ⟨a, (hmem a).mpr ⟨h1, h2, Or.inr hg⟩⟩
    · rw [hbox]
      exact ho
  · show gs.length ≤ _
    nlinarith
theorem cert_abs {k n w : ℕ} (F : Finset (Fin k → Fin n))
    (val : (Fin k → Finset (Fin n)) → Fin k → Fin n → Bool) (top : (Fin k → Finset (Fin n)) → Bool)
    (hrep : ∀ x : Fin k → Finset (Fin n), ∃ V : Finset (Fin k → Fin n),
      (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧ ((∃ a ∈ F, ∀ i, a i ∈ x i) → V.Nonempty) ∧
      ∀ i j, (val x i j = true ↔ ∃ a ∈ V, a i = j))
    (hmono : ∀ x y : Fin k → Finset (Fin n), (∀ i, x i ⊆ y i) → (top x = true → top y = true) →
      ∀ i j, val x i j = true → val y i j = true)
    (hanti : ∀ x y : Fin k → Finset (Fin n), (∀ i, x i ⊆ y i) → top y = true → top x = true) :
    ∃ u : Fin k → Finset (Fin n),
      (∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ u i) ∧ V.card ≤ w ∧
        ∀ a ∈ F, (∀ i, a i ∈ u i) → ∀ i, ∃ t ∈ V, t i = a i) ∧
      ∀ x : Fin k → Finset (Fin n), (∀ a ∈ F, (∀ i, a i ∈ u i) → ¬ ∀ i, a i ∈ x i) →
        ∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i := by
  classical
  have hlow : ∀ x : Fin k → Finset (Fin n), top x = true →
      ∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
        ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i := by
    intro x hx
    obtain ⟨Vx, h1, h2, -, h4⟩ := hrep x
    refine ⟨Vx, h1, h2, ?_⟩
    intro a haF hax i
    obtain ⟨Va, g1, -, g3, g4⟩ := hrep (fun i => {a i})
    obtain ⟨a', ha'⟩ := g3 ⟨a, haF, fun i => Finset.mem_singleton_self _⟩
    have ea : a' = a := funext (fun i => Finset.mem_singleton.mp ((g1 a' ha').2 i))
    subst ea
    have hs := (g4 i (a' i)).mpr ⟨a', ha', rfl⟩
    exact (h4 i (a' i)).mp (hmono _ x (fun i => Finset.singleton_subset_iff.mpr (hax i)) (fun _ => hx)
      i (a' i) hs)
  by_cases hall : ∀ x, top x = true
  · exact ⟨fun _ => ∅, hlow _ (hall _), fun x _ => hlow x (hall x)⟩
  · obtain ⟨x1, hx1⟩ := not_forall.mp hall
    have hT : ¬ top (fun _ => Finset.univ) = true :=
      fun h => hx1 (hanti x1 _ (fun i => Finset.subset_univ _) h)
    obtain ⟨VT, t1, t2, -, t4⟩ := hrep (fun _ => Finset.univ)
    refine ⟨fun i => Finset.univ.filter (fun j => val (fun _ => Finset.univ) i j = true),
      ⟨VT, ?_, t2, ?_⟩, ?_⟩
    · intro a ha
      exact ⟨(t1 a ha).1, fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (t4 i (a i)).mpr ⟨a, ha, rfl⟩⟩⟩
    · intro a _ hau i
      exact (t4 i (a i)).mp (Finset.mem_filter.mp (hau i)).2
    · intro x hdis
      by_cases hx : top x = true
      · exact hlow x hx
      · obtain ⟨Vx, h1, h2, h3, h4⟩ := hrep x
        have hVe : Vx = ∅ := by
          by_contra hne
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          refine hdis a (h1 a ha).1 (fun i => ?_) (h1 a ha).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono x _ (fun i => Finset.subset_univ _)
            (fun h => absurd h hx) i (a i) ((h4 i (a i)).mpr ⟨a, ha, rfl⟩)⟩
        refine ⟨∅, by simp, by simp, ?_⟩
        intro a haF hax i
        have := h3 ⟨a, haF, hax⟩
        rw [hVe] at this
        exact absurd this (by simp)

theorem lower {k n w : ℕ} (F : Finset (Fin k → Fin n)) (C : Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C) (hnc : PEqualNP.NotBracket.notCount C ≤ 1)
    (tap : Fin k → Fin n → ℕ)
    (hrep : ∀ x : Fin k → Finset (Fin n), ∃ V : Finset (Fin k → Fin n),
      (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧ ((∃ a ∈ F, ∀ i, a i ∈ x i) → V.Nonempty) ∧
      ∀ i j, ((W C.gates (inp k n x)).getD (tap i j) false = true ↔ ∃ a ∈ V, a i = j)) :
    ∃ u : Fin k → Finset (Fin n),
      (∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ u i) ∧ V.card ≤ w ∧
        ∀ a ∈ F, (∀ i, a i ∈ u i) → ∀ i, ∃ t ∈ V, t i = a i) ∧
      ∀ x : Fin k → Finset (Fin n), (∀ a ∈ F, (∀ i, a i ∈ u i) → ¬ ∀ i, a i ∈ x i) →
        ∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i := by
  have hops3 : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have h1 := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1
  have hnc' : PEqualNP.NotBracket.notCount ⟨C.gates, 0⟩ ≤ 1 := hnc
  rcases split_not C.gates hops3 hnc' with h0 | ⟨pre, g, suf, hgs, hg, hpre, hsuf⟩
  · apply cert_abs F (fun x i j => (W C.gates (inp k n x)).getD (tap i j) false) (fun _ => true) hrep
    · intro x y hxy _ i j h
      exact wmono C.gates h0 _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) _ h
    · intro _ _ _ _
      rfl
  · rw [hgs] at hrep
    apply cert_abs F (fun x i j => (W (pre ++ g :: suf) (inp k n x)).getD (tap i j) false)
      (fun x => (W (pre ++ [g]) (inp k n x)).getD ((inp k n x).length + pre.length) false) hrep
    · intro x y hxy htop i j h
      refine mono_split pre suf g hpre hsuf _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) ?_ _ h
      intro h'
      have := htop h'
      rw [inp_len] at this ⊢
      exact this
    · intro x y hxy h
      have h' : (W (pre ++ [g]) (inp k n y)).getD ((inp k n x).length + pre.length) false = true := by
        rw [inp_len] at h ⊢
        exact h
      exact anti_top pre g hg hpre _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) h'

def Sem (k n : ℕ) (gs : List Gate) (w : ℕ) (f : (Fin k → Finset (Fin n)) → Prop) : Prop :=
  w < k * n + 2 + gs.length ∧ ∀ x, ((W gs (inp k n x)).getD w false = true ↔ f x)

theorem Sem_mono {k n : ℕ} {gs : List Gate} {w : ℕ} {f : (Fin k → Finset (Fin n)) → Prop}
    (h : Sem k n gs w f) (ext : List Gate) : Sem k n (gs ++ ext) w f := by
  refine ⟨by rw [List.length_append]; have := h.1; omega, fun x => ?_⟩
  rw [W_stable gs ext _ _ (by rw [inp_len]; exact h.1)]
  exact h.2 x

theorem Sem_iff {k n : ℕ} {gs : List Gate} {w : ℕ} {f f' : (Fin k → Finset (Fin n)) → Prop}
    (h : Sem k n gs w f) (hf : ∀ x, f x ↔ f' x) : Sem k n gs w f' :=
  ⟨h.1, fun x => (h.2 x).trans (hf x)⟩

theorem Sem_in {k n : ℕ} (gs : List Gate) (c : Fin k) (v : Fin n) :
    Sem k n gs (c.val * n + v.val) (fun x => v ∈ x c) := by
  refine ⟨by have := idx_lt c v; omega, fun x => ?_⟩
  rw [W_input gs _ _ (by rw [inp_len]; have := idx_lt c v; omega), inp_lab]
  exact decide_eq_true_iff

theorem Sem_false {k n : ℕ} (gs : List Gate) : Sem k n gs (k * n) (fun _ => False) := by
  refine ⟨by omega, fun x => ?_⟩
  rw [W_input gs _ _ (by rw [inp_len]; omega), inp_false]
  simp

theorem Sem_true {k n : ℕ} (gs : List Gate) : Sem k n gs (k * n + 1) (fun _ => True) := by
  refine ⟨by omega, fun x => ?_⟩
  rw [W_input gs _ _ (by rw [inp_len]; omega), inp_true]
  simp

theorem semAnd {k n : ℕ} {ι : Type} [DecidableEq ι]
    (L : ι → List (ℕ × ((Fin k → Finset (Fin n)) → Prop))) (T : Finset ι) (gs : List Gate) (c0 : ℕ)
    (f0 : (Fin k → Finset (Fin n)) → Prop) (hok : OK (k * n + 2) gs) (h0 : Sem k n gs c0 f0)
    (hL : ∀ a ∈ T, ∀ p ∈ L a, Sem k n gs p.1 p.2) :
    ∃ (ext : List Gate) (wire : ι → ℕ), OK (k * n + 2) (gs ++ ext) ∧
      ext.length = ∑ a ∈ T, (L a).length ∧ (∀ g ∈ ext, g.op = GateOp.and) ∧
      ∀ a ∈ T, Sem k n (gs ++ ext) (wire a) (fun x => f0 x ∧ ∀ p ∈ L a, p.2 x) := by
  obtain ⟨ext, wire, hok', hlen, hop, hw⟩ := multi (k * n + 2) GateOp.and (Or.inl rfl)
    (fun a => (L a).map Prod.fst) T gs c0 hok h0.1 (by
      intro a ha t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact (hL a ha p hp).1)
  refine ⟨ext, wire, hok', by simpa using hlen, hop, fun a ha => ⟨by rw [List.length_append]; have := (hw a ha).1; omega, fun x => ?_⟩⟩
  rw [(hw a ha).2 _ (inp_len k n x), and_eval]
  constructor
  · intro h
    refine ⟨(h0.2 x).mp (h _ (List.mem_map.mpr ⟨c0, List.mem_cons_self, rfl⟩)), fun p hp => ?_⟩
    exact ((hL a ha p hp).2 x).mp (h _ (List.mem_map.mpr ⟨p.1,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩))
  · rintro ⟨h1, h2⟩ b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (h0.2 x).mpr h1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact ((hL a ha p hp).2 x).mpr (h2 p hp)

theorem semOr {k n : ℕ} {ι : Type} [DecidableEq ι]
    (L : ι → List (ℕ × ((Fin k → Finset (Fin n)) → Prop))) (T : Finset ι) (gs : List Gate) (c0 : ℕ)
    (f0 : (Fin k → Finset (Fin n)) → Prop) (hok : OK (k * n + 2) gs) (h0 : Sem k n gs c0 f0)
    (hL : ∀ a ∈ T, ∀ p ∈ L a, Sem k n gs p.1 p.2) :
    ∃ (ext : List Gate) (wire : ι → ℕ), OK (k * n + 2) (gs ++ ext) ∧
      ext.length = ∑ a ∈ T, (L a).length ∧ (∀ g ∈ ext, g.op = GateOp.or) ∧
      ∀ a ∈ T, Sem k n (gs ++ ext) (wire a) (fun x => f0 x ∨ ∃ p ∈ L a, p.2 x) := by
  obtain ⟨ext, wire, hok', hlen, hop, hw⟩ := multi (k * n + 2) GateOp.or (Or.inr rfl)
    (fun a => (L a).map Prod.fst) T gs c0 hok h0.1 (by
      intro a ha t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact (hL a ha p hp).1)
  refine ⟨ext, wire, hok', by simpa using hlen, hop, fun a ha => ⟨by rw [List.length_append]; have := (hw a ha).1; omega, fun x => ?_⟩⟩
  rw [(hw a ha).2 _ (inp_len k n x), or_eval]
  constructor
  · rintro ⟨b, hb, hbt⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Or.inl ((h0.2 x).mp hbt)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact Or.inr ⟨p, hp, ((hL a ha p hp).2 x).mp hbt⟩
  · rintro (h1 | ⟨p, hp, h2⟩)
    · exact ⟨_, List.mem_map.mpr ⟨c0, List.mem_cons_self, rfl⟩, (h0.2 x).mpr h1⟩
    · exact ⟨_, List.mem_map.mpr ⟨p.1, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩,
        ((hL a ha p hp).2 x).mpr h2⟩

def Works (k n : Nat) (joint : Bool) (w : Nat) (C : Circuit) :=
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (k*n+2) C ∧
  C.output < k*n+2+C.size ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∃ (tupleTap : Tuple k n → Fin (k*n+2+C.size)) (localTap : Fin k → Fin n → Fin (k*n+2+C.size)),
  ∀ x : Menu k n, (C.eval (inp k n x) = true ↔ (live x).Nonempty) ∧
    ∃ V : Finset (Tuple k n), V ⊆ live x ∧ V.card ≤ w ∧ (V.Nonempty ↔ (live x).Nonempty) ∧
      (if joint then ∀ a, ((C.wires (inp k n x)).getD (tupleTap a).val false = true ↔ a ∈ V)
      else ∀ i j, ((C.wires (inp k n x)).getD (localTap i j).val false = true ↔ ∃ a ∈ V, a i = j))

theorem localBuild {k n : Nat} (hn : 0 < n) : ∃ C, Works k n false n C ∧
    PEqualNP.NotBracket.notCount C = 0 ∧ C.size ≤ 3*k*(n+1) := by
  classical
  let N := k*n+2
  let inputs (i : Fin k) := List.ofFn (fun j : Fin n =>
    (i.val*n+j.val, fun x : Menu k n => j ∈ x i))
  obtain ⟨g1,w1,ok1,len1,ops1,sem1⟩ := semOr inputs Finset.univ [] (k*n) _ (OK_nil _) (Sem_false _) (by
    intro i _ p hp
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hp
    exact Sem_in _ i j)
  simp only [List.nil_append] at ok1 sem1
  have hb (i : Fin k) : Sem k n g1 (w1 i) (fun x => (x i).Nonempty) := by
    apply Sem_iff (sem1 i (Finset.mem_univ _))
    intro x
    simp [inputs,Finset.Nonempty,List.mem_ofFn']
  let banks := List.ofFn (fun i : Fin k => (w1 i,fun x : Menu k n => (x i).Nonempty))
  obtain ⟨g2,w2,ok2,len2,ops2,sem2⟩ := semAnd (fun _ : Unit => banks) Finset.univ g1 (k*n+1) _
    ok1 (Sem_true _) (by
      intro _ _ p hp
      obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hp
      exact hb i)
  have ho : Sem k n (g1++g2) (w2 ()) (fun x => (live x).Nonempty) := by
    apply Sem_iff (sem2 () (Finset.mem_univ _))
    intro x
    have e : (live x).Nonempty ↔ ∀ i, (x i).Nonempty := by
      constructor
      · rintro ⟨a,ha⟩ i
        exact ⟨_,mem_live.mp ha i⟩
      · intro h
        choose a ha using h
        exact ⟨a,mem_live.mpr ha⟩
    simp [banks,List.mem_ofFn',e]
  let labs (ij : Fin k × Fin n) := [(ij.1.val*n+ij.2.val,fun x : Menu k n => ij.2 ∈ x ij.1)]
  obtain ⟨g3,w3,ok3,len3,ops3,sem3⟩ := semAnd labs Finset.univ (g1++g2) (w2 ()) _ ok2 ho (by
    intro ij _ p hp
    obtain rfl := List.mem_singleton.mp hp
    exact Sem_in _ ij.1 ij.2)
  let gs := (g1++g2)++g3
  let C : Circuit := ⟨gs,w2 ()⟩
  have ho' := Sem_mono ho g3
  have hl (i : Fin k) (j : Fin n) :
      Sem k n gs (w3 (i,j)) (fun x => (live x).Nonempty ∧ j ∈ x i) := by
    apply Sem_iff (sem3 (i,j) (Finset.mem_univ _))
    intro x
    simp [labs]
  have ops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    rcases List.mem_append.mp hg with h|h
    · rcases List.mem_append.mp h with h|h
      exacts [Or.inr (ops1 _ h),Or.inl (ops2 _ h)]
    · exact Or.inl (ops3 _ h)
  have hz : PEqualNP.NotBracket.notCount C = 0 := nc_zero _ _ ops
  have fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    exact ⟨by rcases ops g hg with h|h <;> simp [h],(OK_ops _ _ ok3 g hg).2⟩
  have back : PEqualNP.MetaComplexity.NestedCover.ReadsBack N C := by
    intro j hj i hi
    have e : PEqualNP.MetaComplexity.NestedCover.gateAt C j = gs[j] := List.getD_eq_getElem _ _ hj
    rw [e] at hi
    exact (ok3 j hj).2.2 i hi
  refine ⟨C,⟨fan,back,ho'.1,by omega,(fun _ => ⟨_,ho'.1⟩),(fun i j => ⟨_,(hl i j).1⟩),?_⟩,hz,?_⟩
  · intro x
    obtain ⟨V,sub,small,ne,rep⟩ := coverWitness hn x
    exact ⟨ho'.2 x,V,sub,small,ne,fun i j => ((hl i j).2 x).trans (rep i j)⟩
  · simp [inputs] at len1
    simp [banks] at len2
    simp [labs] at len3
    change ((g1++g2)++g3).length ≤ _
    simp only [List.length_append,len1,len2,len3]
    nlinarith

theorem localLower {k n w : Nat} (hk : 2 ≤ k) (hn : 0 < n) {C : Circuit}
    (h : Works k n false w C) : n ≤ w := by
  classical
  obtain ⟨hf,_,_,hnc,_,tap,rep⟩ := h
  obtain ⟨u,⟨V,_,hc,h⟩,hx⟩ := lower (Finset.univ : Finset (Tuple k n)) C hf hnc (fun i j => (tap i j).val) (by
    intro x
    obtain ⟨_,T,sub,small,ne,ht⟩ := rep x
    exact ⟨T,fun a ha => ⟨Finset.mem_univ _, mem_live.mp (sub ha)⟩,small,
      fun ⟨a,_,ha⟩ => ne.mpr ⟨a,mem_live.mpr ha⟩,ht⟩)
  apply localFloor hk hn u ⟨V,hc,fun a => h a (Finset.mem_univ _)⟩
  intro x hd
  obtain ⟨T,_,ht,hr⟩ := hx x (fun a _ => hd a)
  exact ⟨T,ht,fun a => hr a (Finset.mem_univ _)⟩

theorem jointLower {k n w : Nat} (hk : 2 ≤ k) (hn : 0 < n) {C : Circuit}
    (h : Works k n true w C) : n*n.sqrt^(k-1) ≤ 2*w := by
  classical
  obtain ⟨hf,_,_,hnc,tap,_,rep⟩ := h
  obtain ⟨H,_,small,hH⟩ := lower_joint (Finset.univ : Finset (Tuple k n)) C hf hnc (fun a => (tap a).val) (by
    intro x
    obtain ⟨_,V,sub,hc,ne,ht⟩ := rep x
    change ∀ a, _ ↔ a ∈ V at ht
    refine ⟨fun a ha => ⟨Finset.mem_univ _,mem_live.mp (sub ((ht a).mp ha))⟩,?_,?_⟩
    · convert hc using 1
      congr 1
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ht a
    · rintro ⟨a,_,ha⟩
      obtain ⟨b,hb⟩ := ne.mpr ⟨a,mem_live.mpr ha⟩
      exact ⟨b,(ht b).mpr hb⟩)
  cases k with
  | zero => omega
  | succ k =>
    exact packing hn H small (fun x hd => hH x (fun a ha hb => Finset.disjoint_left.mp hd ha (mem_live.mpr hb)))

theorem jointBuild {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n) :
    ∃ C, Works k n true (k*n*(Nat.sqrt (n-1)+1)^(k-1)) C ∧ C.size ≤ (k+4)*(n^k+1) := by
  classical
  obtain ⟨H,small,hit⟩ := hitBox hk hn
  obtain ⟨C,⟨fan,back,out,nc,tap,rep⟩,size⟩ := upper2 Finset.univ H (Finset.subset_univ _) small hit
  refine ⟨C,⟨fan,back,out,nc,tap,(fun _ _ => ⟨_,out⟩),?_⟩,by simpa [Tuple] using size⟩
  intro x
  obtain ⟨sub,hc,ne,eval⟩ := rep x
  exact ⟨eval,_,sub,hc,ne,fun a => by simp⟩

theorem raiseWidth {k n w w' : Nat} {j : Bool} {C : Circuit} (h : Works k n j w C) (hw : w ≤ w') :
    Works k n j w' C := by
  obtain ⟨fan,back,out,nc,t,l,h⟩ := h
  refine ⟨fan,back,out,nc,t,l,?_⟩
  intro x
  obtain ⟨he,V,sub,hc,ne,hr⟩ := h x
  exact ⟨he,V,sub,hc.trans hw,ne,hr⟩

end PEqualNP.Outside.L_meta_60940_aux

theorem PEqualNP.Outside.L_meta_60940 :
∀ (k n : Nat), 2 ≤ k → 0 < n →
  let D := Fin k → Fin n
  let M := Fin k → Finset (Fin n)
  let b := k*n+2
  let works := fun (joint : Bool) (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    ∃ (tupleTap : D → Fin (b+C.size)) (localTap : Fin k → Fin n → Fin (b+C.size)),
    ∀ x : M,
      let wires := (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
      let live := Finset.univ.filter (fun a : D => ∀ i, a i ∈ x i)
      (C.eval wires = true ↔ live.Nonempty) ∧
      ∃ W : Finset D, W ⊆ live ∧ W.card ≤ w ∧ (W.Nonempty ↔ live.Nonempty) ∧
        (if joint then
          ∀ a, ((C.wires wires).getD (tupleTap a).val false = true ↔ a ∈ W)
        else
          ∀ i j, ((C.wires wires).getD (localTap i j).val false = true ↔ ∃ a ∈ W, a i = j))
  (∀ w, (∃ C, works false w C) ↔ n ≤ w) ∧
  (∃ C, works false n C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size ≤ 3*k*(n+1)) ∧
  (∀ w C, works true w C → n*(Nat.sqrt n)^(k-1) ≤ 2*w) ∧
  ∃ C, works true (k*n*(Nat.sqrt (n-1)+1)^(k-1)) C ∧ C.size ≤ (k+4)*(n^k+1) := by
  intro k n hk hn
  change (∀ w, (∃ C, L_meta_60940_aux.Works k n false w C) ↔ n ≤ w) ∧ _
  obtain ⟨C,hC,hz,hs⟩ := L_meta_60940_aux.localBuild (k := k) hn
  refine ⟨fun w => ⟨fun ⟨D,hD⟩ => L_meta_60940_aux.localLower hk hn hD,
    fun h => ⟨C,L_meta_60940_aux.raiseWidth hC h⟩⟩,⟨C,hC,hz,hs⟩,
    fun _ _ h => L_meta_60940_aux.jointLower hk hn h,L_meta_60940_aux.jointBuild hk hn⟩
