import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130074__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xcccccccc00000000,0xfff0fff0fff0fff0,0xffffccccffff0000,0xfafafafafafafafa,0xffffffffcccccccc,0x4444444444444444,0xcccccccc,0x5050505050505050,0xf0f0f0f0,0xfcfcfcfcf0f0f0f0,0xc0c0c0c0c0c0c0c0,0xffccffccff00ff00,0x5454545450505050,0xeaeaeaeaeaeaeaea,0xffffffffaaaaaaaa,0x33333333cccccccc],[0xfafafafaeaeaeaea,0xeeeeeeeeeeeeeeee,0xfafafafaaaaaaaaa,0x30303030f0f0f0f0,0xaaaaaaaaeeeeeeee,0xbbbbbbbbeeeeeeee,0xfffcfffcfff0fff0,0xffffc0c0ffffc0c0,0xfffff0f0ffff0000,0x4444444400000000,0xf0c0f0c0f000f00,0xf000f000f000f000,0xeeeeeeeeaaaaaaaa,0xeaeaeaeaaaaaaaaa,0xffff0f0cffff0f00,0xc8c8c8c8c8c8c8c8],[0x4444444450505050,0xf0f0f0f000000000,0xccccccccf0f0f0f0,0xf0f0f0f0c0c0c0c0,0xccccccccc0c0c0c0,0xffffffccffffff00,0xfcfcfcfcfcfcfcfc,0xffff4444ffff0000,0xc0c0c0c0c0c0c0c,0xfafafafa,0x33303330fff0fff0,0xc0c0c0c000000000,0x5454545454545454,0xf000f000f000f00,0xfffff0f0ffffc0c0,0xfcfcfcfc],[0xff30ff30fff0fff0,0xa0a0a0a0a0a0a0a0,0xfcfcfcfc00000000,0xffc0ffc0ffc0ffc0,0x5555555544444444,0xfffffcfcffff0000,0xc0c0c0c0f0f0f0f0,0xffffff00ffffff00,0xffff0f00ffff0f00,0xffffffffeeeeeeee,0xff50ff50ff50ff50,0x30300000f0f0,0x5555545455555050,0xaaaaaaaafafafafa,0xfffffcfcfffff0f0,0xfff0fff0ff00ff00],[0xc0c0c0c00000000,0xc0c0c0ccccccccc,0xffffc0c0ffff0000,0xecececececececec,0xfcfcfcfccccccccc,0xeeeeeeee,0xfff0fff0,0x30303030,0x3c3c3c3cf0f0f0f0,0x50505050,0xf0f0f0f0fcfcfcfc,0xf0f0f0ff0f0f0f0,0xff00ff00fff0fff0,0xfffffffff0f0f0f0,0xfffffffcfffffff0,0xffffccccffffc0c0],[0xa0a0a0aaaaaaaaa,0xaaa0aaa0aaa0aaa,0xcccccccc88888888,0xf0f0f0c0f0f0f00,0xfafafafa00000000,0x4040404040404040,0xc0c0c0c030303030,0xbbbbbbbbaaaaaaaa,0xffff4040ffff4040,0xccc0ccc0ccc0ccc0,0xf000f000f000f0,0xf0f00000f0f0,0xddddddddcccccccc,0xffffeeeeffffaaaa,0xeaeaeaeaeeeeeeee,0x32323232fafafafa],[0xffffccc0ffffccc0,0xcccccccc0c0c0c0c,0x30003000f000f00,0x404040444444444,0x33330000ffff0000,0x5555444455550000,0xfcfcfcfcc0c0c0c0,0xf4f4f4f4f0f0f0f0,0xfffffff0ffff0000,0xff000000ff00,0xb0b0b0b0f0f0f0f0,0xff44ff44ff00ff00,0xaa00aa00aa00aa,0xa000a000a000a000,0xf0f0f0f0e0e0e0e0,0xcfcccfcc0f000f00],[0xfffffafaffffeaea,0xf3f3f3f3fcfcfcfc,0xeaeaeaeafafafafa,0xfffffff0ffffff00,0x33003300ff00ff00,0xffffffffc0c0c0c0,0x5550555055505550,0xfff0fff0ffc0ffc0,0x3333333300000000,0x5555555500000000,0xffffe0e0ffffe0e0,0xbabababafafafafa,0x50f050f050f050f0,0xeecceecceecceecc,0xffffcfccffff0f00,0xffff0300ffff0f00],[0xfafaeaeafafaaaaa,0xa8a8a8a8a0a0a0a0,0xfffff0f0fffff0f0,0xffff0c0cffff0000,0x3030303030303030,0xc8c8c8c8fafafafa,0xcccccccc04040404,0xf0f0f0f00000000,0x88888888cccccccc,0xffc0ffc0ff00ff00,0xe0e0e0e0e0e0e0e0,0xfaaafaaafaaafaaa,0xfffffcfcffffc0c0,0x1414141450505050,0xf3f0f3f0fff0fff0,0xf0f0],[0x33300000fff0,0x4040404cccccccc,0x505050550505050,0xf040f040f000f00,0xc8c8c8c800000000,0xfafafafac8c8c8c8,0x1010101050505050,0xf0f0f0f030303030,0xeccceccceccceccc,0x4444444410101010,0xbbb0bbb0fff0fff0,0xffffffc0ffffffc0,0xeeeaeeeaeeeaeeea,0xc0c0c0c0,0xeeeceeeceeeceeec,0xaaa0aaa0aaa0aaa0],[0xaa00aa00aa00aa00,0xaaaabbbbaaaaeeee,0x33330000cccc,0x3f3c3f3cfff0fff0,0xffffccccffffcccc,0xff0cff0cff00ff00,0xfffafffaaaaaaaaa,0xf0f0c0c0f0f00000,0x4040404050505050,0xcccccccc30303030,0x4444444440404040,0xffccffccfff0fff0,0xff00ff30ff00fff0,0x5544554455005500,0xccccccccccccc0c0,0xdcdcdcdc50505050],[0xc8c8c8c888888888,0xc8c8c8c8d8d8d8d8,0x44444444,0xa8a8a8a8a8a8a8a8,0xff40ff40ff40ff40,0x8888888888888888,0xffa0ffa0ffa0ffa0,0xfffff0f0ffffe0e0,0x33333333eeeeeeee,0xffff3333ffffcccc,0x3330333033303330,0xf0f0c0c0f0f0000,0x5555555550505050,0xc0c0c0cf0f0f0f0,0xfffff0f0ffffa0a0,0xfff0fff0ccc0ccc0],[0xfafafafafefefefe,0xffffeaeaffffeaea,0xfff0fff000000000,0x4444444454545454,0xf0f0f0f0a0a0a0a0,0xa0a0a0a0f0f0f0f0,0xffff0000ffffc0c0,0xffe0ffe0ffe0ffe0,0xaaaaaaaaeaeaeaea,0xff30ff30ff30ff30,0xc0c0c0c0cccccccc,0x404040404040404,0xccccccccfcfcfcfc,0x5000500050005000,0xa0f0a0f0a0f0a0f0,0x3232323232323232],[0x404040410101010,0xfbfbfbfbeeeeeeee,0x404040450505050,0xc0c0c0c30303030,0x32323232eaeaeaea,0xfbf0fbf0fff0fff0,0xffff4444ffff4040,0xbbbbbbbbcccccccc,0x8888888822222222,0xf3f3f3f3cccccccc,0xffff0f04ffff0f00,0xfffffff0ffffffc0,0xfffffff0ffffccc0,0xfffafffaeeeaeeea,0x3000300fff0fff0,0x404040454545454],[0x4040404eeeeeeee,0xa0a0a0a2a2a2a2a,0xaf8caf8caf00af00,0x33103310ff50ff50,0xf0f0c0c0f0f0f0f0,0xffffccccfffff0f0,0xffffc8c8ffff0000,0xaaaaaaaaaaaaeeee,0xf3f3f3f3f0f0f0f0,0xfafafafaeeeeeeee,0xcccc,0xaaaaaaaa22222222,0xfcfcfcfc30303030,0xffffffff30303030,0xf0c0f0c0f000f000,0x30303030fcfcfcfc],[0xccc0ccc000000000,0xfefefefefafafafa,0xffccffccffc0ffc0,0xf3f3f3f300000000,0xe0e0e0e0e0e0e0e,0xf050f050f050f050,0xecfcecfcecfcecfc,0xa000a000a000a0,0x5f005f005f005f00,0xccfcccfcccfcccfc,0x575457545f505f50,0xfffffff0fffffff0,0x33303330,0x5454545410101010,0xfffff0f0,0xcccc0000cccc],[0xffb0ffb0fff0fff0,0xfff4fff4fff0fff0,0xeeeeeeee00000000,0xab00ab00af00af00,0xffffffffffff0000,0xff54ff54ff50ff50,0x5555444455555050,0xfffcfffccccccccc,0xffffccc0ffff0000,0xfbfbfbfbaaaaaaaa,0xc000ccccccccc,0xf000f00fff0fff0,0x4444444404040404,0xcccccccc000c000c,0xaaaaaaaafffafffa,0xf0f0f0f0cccccccc],[0xcccccccc40404040,0xff00ff00ffc0ffc0,0xffffffffeaeaeaea,0xccccccccc8c8c8c8,0x3f3f3f3f00000000,0xf0f0f0f0c0c0c0c,0xff00ff00ff00ff0,0xcffccffccffccffc,0x1030103010301030,0x3222322232223222,0xcfcccfcccfcccfcc,0xffecffecffecffec,0xa0a0a0a0a0a0a0a,0xaa0aaa0aaa0aaa0a,0xf0a0f0a0f0a0f0a0,0xc8c8c8c810101010],[0xfafbfafbeaeeeaee,0xfff00000fff0,0xf0c0f0c3f303f30,0xff3cff3cfff0fff0,0xffffcf00ffff0f00,0x4040404010101010,0xffccffccff30ff30,0xffff3300ffff0f00,0xffffff00ffff0f00,0xffffab00ffffaf00,0xffffffffffffcccc,0xffffefccffffaf00,0xf0f0f3f0f0f0fff0,0xc8c8c8c832323232,0xeaeaeaeababababa,0xf0f0c0c0f0f03030],[0xf0f3f0f3c0ccc0cc,0xffffaf8cffffaf00,0xf0f0fff0f0f0fff0,0xff00fff0ff00fff0,0xffc0ffc0ff30ff30,0xffffbbbbffffeeee,0xfbfbfbfbfefefefe,0xfafbfafbaaaaaaaa,0xfffffafaffffaaaa,0xc0000cccc,0x3000000fff0,0x101000005050,0xf0f0f0c0f0f0f000,0xff0fff0cff0fff00,0x30300000fcfc,0x32320000fafa],[0x33000000ff00,0xb0b00000f0f0,0xffffff44ffffff00,0xcccc0000f0f0,0xfafa0000eaea,0xfa00fa00ea00ea,0x3000300cf00cf00,0xc0c0c0cc0c0c0c0,0x5555555510101010,0xf000f003f003f00,0xf0c0f0cfff0fff0,0xf0f00003f3f0000,0x1111111144444444,0x11111111cccccccc,0xcf00cf000f000f00,0xcccccccc50505050],[0xff00ff000f000f00,0xff44ff44ff50ff50,0x44444444f0f0f0f0,0xffff5454ffff0000,0x5555554455555500,0xa0a0b0b0a0a0f0f0,0xaaaaa8a8aaaaa0a0,0xaaaababaaaaafafa,0xbabababaeaeaeaea,0xc0c0c0c0c0c0f0f0,0xc0c0c0c0c0ccc0cc,0xfefefefeeaeaeaea,0xffff5050ffff4040,0xffffd0d0ffffc0c0,0xfffffcfcffffcccc,0xf0f0f0f0f0f0fcfc],[0xaaaaaaaaffffeaea,0xff33ff33ffccffcc,0xfbfbfbfbeaeaeaea,0xfffafffaffeaffea,0xeeeaeeeaaaaaaaaa,0xffffeeeaffffeeea,0xffffeee0ffffeee0,0xfcfc,0x3c3c3c3c3c3c3c3c,0x54545454,0x55505550,0xffff5050ffff0000,0xfafafafa22222222,0xbabababababababa,0xffffc0c0,0xc0c0000cccc],[0xc0c0c0cfcfcfcfc,0x2a2a2a2aaaaaaaaa,0xbbbabbbafffafffa,0x40404040f0f0f0f0,0xf0f0f0f0b0b0b0b0,0xffff4440ffff4440,0x5050505040404040,0x5555404055554040,0x88888888aaaaaaaa,0xcfcfcfcf00000000,0xc0c0c0c0d0d0d0d0,0xccc0ccc0fff0fff0,0xd0d0d0d0c0c0c0c0,0xffffffffffffc0c0,0xffffccccffff4040,0xffffffccffffffc0],[0xe0e0e0e0f0f0f0f0,0xffc0ffc0fff0fff0,0xfff0fff0ff30ff30,0xeee0eee0eee0eee0,0xc0c0c0c4c4c4c4c,0x10101010f0f0f0f0,0x4440444044404440,0xaeaeaeaeaeaeaeae,0xffffffff0c0c0c0c,0xeeeeeeeeeaeaeaea,0xcfcfcfcfcccccccc,0x2a2a2a2a2a2a2a2a,0x8080808080808080,0xceecceecceecceec,0xeffceffceffceffc,0xefccefccefccefcc],[0xaa00aa00aa00aa0,0x3022302230223022,0x5aaa5aaa5aaa5aaa,0x5af05af05af05af0,0x5ff05ff05ff05ff0,0xa00aa00aa00aa00a,0xefecefecefecefec,0xaff0aff0aff0aff0,0xfaa0faa0faa0faa0,0xf010f010f010f010,0xf500f500f500f500,0xec00ec00ec00ec,0xaf00af00af00af00,0xafa0afa0afa0afa0,0xccecccecccecccec,0xf0aaf0aaf0aaf0aa],[0xe0c0e0c0e0c0e0c0,0xfa00fa00fa00fa,0xa0aaa0aaa0aaa0aa,0xb0b0b0b0b0b0b0b0,0xff22ff22ff22ff22,0x2222222222222222,0xfffffffcffffcfc0,0xaaaafafbaaaaeaee,0x3f3c3f3c3f303f30,0xf0f30000c0cc,0xf0f3f3c0f0ffff0,0x3f3f0f0cffff0f00,0x33333330ffffccc0,0xffffc300ffff0f00,0xff44ff44ff10ff10,0x4444444411101110],[0xffffbb00ffffaf00,0xffff5454ffff4040,0x5555444455551010,0xfaf0fbf0faf0fff0,0x5555575455555f50,0xfffffcfcffffe0e0,0xfffcfffccfc0cfc0,0xf3f0f3f0cfc0cfc0,0xf0f03030f0f0f0f0,0xaaaaeaeaaaaaaaaa,0xaaaaeaeaaaaaeaee,0xb8b8b8b8e0e0e0e0,0xffffb0b0ffffe0e0,0xff40ff40ff10ff10,0xffb0ffb0ffe0ffe0,0xf4f4f4f4e0e0e0e0],[0xf8f8f8f8e0e0e0e0,0x10101010,0x3c3c3c3c30303030,0xfffcfffc33303330,0x30000000f00,0x33100000ff50,0xbbb00000fff0,0xbbbb0000eeee,0xc0c000000000,0xc0c00000c0cc,0xffff0000cccc,0xbb00bb00ee00ee,0xb0b0b0b0e0e0e0e,0xf050f040f050f00,0xf0f30000f0ff0000,0xf0f3c0c0f0ff0000],[0xffff3030fffff0f0,0xf0f0f040f0f0f00,0xffff0c0cffffc0c0,0xf0f3c3c0f0ff0f0,0x33333030ffffc0c0,0xc300c3000f000f00,0xbb00bb00af00af00,0x4444444455505550,0x5454545440404040,0xccccffffcccccccc,0xdcdcdcdccccccccc,0xefccefccaf00af00,0xaa00ab00aa00af00,0xff55ff54ff55ff50,0xaaa0bbb0aaa0fff0,0xafafaf8cafafaf00],[0xc3c0c3c00f000f00,0xcccccccc33303330,0xcfcccfccfff0fff0,0xfcfcfcfce0e0e0e0,0xffff3030ffffc0c0,0xffffccccffff3030,0xffccffcc0f000f00,0xff00ffb0ff00fff0,0xfffffff4fffffff0,0xb0b0b0b0e0e0e0e0,0xbabababaeeeeeeee,0xffbbffbbffeeffee,0xc8c8c8c8eaeaeaea,0xfff0,0x3c3c3c3c,0x5454545400000000],[0xfffffff0ffff0f00,0x3737373700000000,0xcdcdcdcd00000000,0xf000000fff0,0xcccc00000000,0x4000444444444,0xf000f00ff00ff00,0xf0f0000ffff0000,0x30303030c0c0c0c0,0x30303030cccccccc,0x3c3c3c3ccccccccc,0x3f003f00ff00ff00,0x3f3f0000ffff0000,0x3f3f3f3fcccccccc,0x4444444400040004,0xfff0fff0ffa0ffa0],[0x4444444455545554,0x5555444055554440,0x88888888a0a0a0a0,0xccc8ccc888888888,0xccccccc0cccc0000,0xccccccccfafafafa,0xccccccccfff0fff0,0xececececf0f0f0f0,0xeeeeeeeefafafafa,0xffffffffccc0ccc0,0xcccccccc00000c0c,0xff30ff30ff70ff70,0xfcfcfcfcb8b8b8b8,0xeeeaeeeafffafffa,0xff10ff10ff50ff50,0xf5f5f4f4f5f5f0f0],[0xffff4040ffff0000,0xfffff4f4fffff0f0,0xffffc0c0ffff8080,0xffffc4c4ffffc0c0,0xffffdcdcffff5050,0xfffffefefffffafa,0xffffe0e0ffffa0a0,0xff00ff00ff00fff0,0xff00ff00ffffffc0,0xff55ff40ff55ff40,0xff55ff44ff55ff00,0xffccffc0ffccff00,0xfff0ccc0fff00000,0xfff0ffc0fff0ff00,0xffff0000ffffccc0,0xffffff40ffffff40],[0xffffffc0ffffff00,0xffffffe0ffffffe0,0xaaaaaaaaeeeaeeea,0xbabababafefefefe,0xff50ff50ff10ff10,0xc8c8c8c8aaaaaaaa,0xcacacacaaaaaaaaa,0xe4e4e4e4e0e0e0e0,0xffeaffeaffaaffaa,0xff10ff10ff10ff10,0xccc0ccc0,0x5050505000000000,0xdcdcdcdc,0xeaeaeaea,0xfff0fff00f000f00,0xfefefefe],[0xc0c00000c0c,0x8080808aaaaaaaa,0xe0e0e0eeeeeeeee,0xf0f0f0fcccccccc,0x4040404000000000,0x4040404044444444,0x40404040cccccccc,0xafafafafaaaaaaaa,0xffffffff50505050,0x4c4c4c4c0c0c0c0c,0x5555555554545454,0x8c8c8c8ccccccccc,0xaaa0aaa0fff0fff0,0xaeaeaeaeeeeeeeee,0xc0c0c0c080808080,0xf3f3f3f3c0c0c0c0],[0xc0c0c0c0c4c4c4c4,0xc4c4c4c4c0c0c0c0,0xc8c8c8c8cccccccc,0xccccc0c0cccc0000,0xfcfcfcfcf8f8f8f8,0xcccccccc8c8c8c8c,0xccccccccfffcfffc,0xcfcfcfcf8a8a8a8a,0xcfcfcfcfc0c0c0c0,0xe0e0e0e0a0a0a0a0,0xe0e0e0e0eeeeeeee,0xeeeeeeeeaeaeaeae,0xeeeeeeeee0e0e0e0,0xaaaaaaaaaeaeaeae,0xf5f5f5f5f0f0f0f0,0xc0c0c0c],[0x8c8c8c8c8c8c8c8c,0xdcdcdcdcdcdcdcdc,0xf4f4f4f4f4f4f4f4,0xfefefefefefefefe,0xfffffffffcfcfcfc]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1a1a1a1a1a1a1a1a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,0x10]
def n1_QM : List Nat := [1,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x2e2e2e2e2e2e2e2e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x20]
def n2_QM : List Nat := [1,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d2_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_d2 : List (List Nat) := n2_d2_0
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := n2_l2_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 3 := lowSearch n2_B n2_l2 (by decide +kernel)

def n3_T : Nat := 0x3e3e3e3e3e3e3e3e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,0x10,0x20]
def n3_QM : List Nat := [1,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 7 5 3 8 0x1249 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x6868686868686868
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2],false),(0xaaaaaaaaaaaaaaaa,3,[1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 2) n4_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n4_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,0x20,0x40]
def n4_QM : List Nat := [1,2,4,0x10,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 3 3 31 3 5 32 0x421 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0,1,2,3,5,4,15,8,6]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d2_0 := decStates n4_I wBank 10 1 [0x50625a98]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 3 [0x10]) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
def n4_d3_0 := decStates n4_I wBank 10 3 [0x1896a598c1ec58f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 1) (nx := n4_x2) (decHints n4_P 4 [0x3020]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
def n4_x3 := toC16 n4_d3
set_option maxHeartbeats 0 in
theorem n4_len3 : 3 = n4_d3.length := by decide +kernel
def n4_d4_0 := decStates n4_I wBank 10 1 [0x5a8f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l4_0 : LevelN true n4_T 4 n4_d4_0 := levelStep_fast (nl := 3) (nx := n4_x3) (decHints n4_P 15 [0x71411e062250100]) n4_cfg n4_l3 n4_len3 rfl (by decide +kernel)
def n4_d4 : List (List Nat) := n4_d4_0
theorem n4_l4 : LevelN true n4_T 4 n4_d4 := n4_l4_0
def n4_x4 := toC16 n4_d4
set_option maxHeartbeats 0 in
theorem n4_len4 : 1 = n4_d4.length := by decide +kernel
def n4_d5_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l5_0 : LevelN true n4_T 5 n4_d5_0 := levelStep_fast (nl := 1) (nx := n4_x4) (decHints n4_P 12 [0x20412181003]) n4_cfg n4_l4 n4_len4 rfl (by decide +kernel)
def n4_d5 : List (List Nat) := n4_d5_0
theorem n4_l5 : LevelN true n4_T 5 n4_d5 := n4_l5_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 6 := lowSearch n4_B n4_l5 (by decide +kernel)

def n5_T : Nat := 0x8282828282828282
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,0x80]
def n5_QM : List Nat := [1,4,8,0x10,0x20,0x40]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 63 2 6 64 0x41 0xfff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0xacacacacacacacac
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,0x20,0x80]
def n6_QM : List Nat := [1,2,0x10,0x40]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d2_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 := lowSearch n6_B n6_l2 (by decide +kernel)

def n8_T : Nat := 0xefe0efe0efe0efe
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n8_B n2_B n2_L (by decide +kernel)
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800]
def n8_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n8_d3_0 := decStates n8_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 1 [0]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0xffe0ffe0ffe0ffe
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n9_B n3_B n3_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[0],[0,2],[2]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800]
def n9_QM : List Nat := [1,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d4_0 := decStates n9_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0xae0]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 := lowSearch n9_B n9_l4 (by decide +kernel)

def n10_T : Nat := 0x1aa81aa81aa81aa8
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0x3333333333333333,6,[0,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3030303030303030,3,[0,3],false),(0x3300330033003300,3,[0,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x2222222222222222,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n10_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n10_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n10_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n10_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n10_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n10_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n10_B n0_B n0_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,1,2)]),(5,[]),(0,[(0,0,2),(0,1,2)]),(0,[(0,0,2),(2,1,3)]),(0,[(0,1,2),(0,0,3)]),(0,[(0,0,1),(0,1,2)]),(6,[]),(0,[(0,0,1),(2,2,3)]),(0,[(0,1,2),(2,0,3)]),(0,[(0,0,1)]),(0,[(0,0,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[2]],[3,5,7,9,11,12],[0,1,2,4,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,0x20,0x80,0x200,0x800,0x1000]
def n10_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x400,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 16 16 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[6,3,1,2,0,11,4,9,14,13,5,10,19,18,20,16],[22,8,17,55,24,21,33,28,42,43,46,23,41,34,35,47],[38,44,31,30,25,26,29,32,49,50,37,48,40,27,52,12],[66,71,7,69,61,63,72,73,62,68,45,70,39,64,83,57],[120,125,78,103,106,123,51,60,54,74,65,36,56,67,115,94],[95,92,81,86,59,104,105,107,87,114,101,76,88,77,124,131],[75,98,90,15,79]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d2_0 := decStates n10_I wBank 10 4 [0x1b634841b2785130,0x58364f18036c7108,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 1 [1]) n10_cfg (LevelN_nil true n10_T 1) rfl rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxHeartbeats 0 in
theorem n10_len2 : 4 = n10_d2.length := by decide +kernel
def n10_d3_0 := decStates n10_I wBank 10 35 [0xf168941b10c6c31,0x99a2899036c811b,0x49f144c87c144a80,0x218a2704c0a2580d,0x5d163110c512c06c,0x24a0d8fa8c188368,0x310041b464c41b64,0x2636c90f0363e8f8,0x106d952306d94236,0x32c18948363e8626,0x1b2789f31468ce29,0x5b2e46458364f990,0x41b45c859806c8c1,0xd88662008364c18,0xca51b06c43312d8,0x67b149ea2194b322,0x22c982c06c9e2106,0x1160d88670]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 4) (nx := n10_x2) (decHints n10_P 11 [0xb1b1112b11b14b7b,4]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxHeartbeats 0 in
theorem n10_len3 : 35 = n10_d3.length := by decide +kernel
def n10_d4_0 := decStates n10_I wBank 10 62 [0x3310cf72d3e0f727,0x19f036138368e0d8,0x59a1b09c1b0c46c3,0x13886cd968863616,0x1c7d2805a353e05a,0x5128862d16b382d1,0x4512e334512e1f45,0x188a274368a25c03,0x6c51330c4512e06c,0x28c168368b118020,0x6ccd3306d192d1f,0x720396a3a0397002,0x30c47c2b1b47c2b3,0x363e15836500f86,0x106c6d331f47c2d,0x6930369696c36938,0x13322c6d2e10c6d2,0x15a3a18970365006,0x2cb606c313367431,0x96b3c18969ea189,0x312d46831293e43,0x189683621862724c,0x38ac8b06c313a1f4,0x64f919ec67168366,0x67c1b272789f2d06,0x7ad0168024583666,0xcb4981d06c982d1,0x4219683621948362,0x74f61d46c432d2d,0x4f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 35) (nx := n10_x3) (decHints n10_P 162 [0x4bfb134b030fb75d,0x660b757b6d00ffd1,0xc8b3b5b41b8c7d6,0xbb2bab1b02b8b9b4,0x10fcbac00111c19c,0x3b04bc043b46d21b,0x69b45b5dcc1dbbc6,0xb3c0402c38d08cdc,0xe13c00554124fb6e,0x4cec2c1120feb541,0x2b1d110d1fc00404,0xb15c02dfc4ab5c11,0xc119b5db5bdc01dc,0x5eb119d6c4b8d0ce,0x1113d4c55156c511,0x110d6]) n10_cfg n10_l3 n10_len3 rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
def n10_x4 := toC16 n10_d4
set_option maxHeartbeats 0 in
theorem n10_len4 : 62 = n10_d4.length := by decide +kernel
def n10_d5_0 := decStates n10_I wBank 10 33 [0x2f4706c2f0c4f72f,0x345e0d8d84e188d8,0x1689c31168bc071,0x23e0d8a25ed08b94,0x4bc1b334bccf1d14,0x3e0f9403e1783603,0x7c1b1b4bc311b4bc,0x58625e500625e368,0x4b60c4bc1b0c4ac1,0x19c3ed10f8861896,0x6c8c8b06cbc9f1f,0xf0da3c3e7a8f802,0x431d3e475]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l5_0 : LevelN true n10_T 5 n10_d5_0 := levelStep_fast (nl := 62) (nx := n10_x4) (decHints n10_P 496 [0x4b267b8b111f3d7,0x22b33ab230f0029,0x7d23b1b255b8b070,0xb3b330020221f226,0xd10f3326b3221e62,0x40f3d373320ac211,0x23331f29b212d0b1,0xcb69c227d22250f6,0x1e11e01e11e30066,0x1fccbc7c200235e0,0x302002499477c2c4,0xe961f51f8cbb9903,0x31e0301e11e01e11,0x5cbc360fad71e01e,0x3008c360f20b7323,0x2002eb70f1c6bfd2,0xfdb300371c46b6b4,0x1fbb281f6c6b6b71,0x100f80f4c7dcdb19,0x497cfb7cec90f6c3,0x80f6b1c44776d70d,0xa1f25a0f0202e74d,0x32371bdb0fdb019d,0xd0bc0f2e0bb390f2,0x222d0f323230b0bc,0xb3bb0f3ccdd3b1f,0xd0f4d24c6e0f001e,0xf7be0fdc5541e103,0xd1fc0f585115c1,0x1f004d3371e04114,0x20f403300010f1fe,0x34d00733445502f5,0xf15d40012fad551e,0x1132231e0441122,0xfdd3ec00f0f20220,0xb1e120ed029fc132,0xe11e0f0f05c2cedf,0xf8b090703c012e01,0x330226266646430,0x332e54544e303022,0x5e21e5be31e20220,0xe250f21d1140f1e6,0x8821211e21161161,0x11855b5a0f511811,0xcdbd62f0c52f42f5,0x72f12d1]) n10_cfg n10_l4 n10_len4 rfl (by decide +kernel)
def n10_d5 : List (List Nat) := n10_d5_0
theorem n10_l5 : LevelN true n10_T 5 n10_d5 := n10_l5_0
def n10_x5 := toC16 n10_d5
set_option maxHeartbeats 0 in
theorem n10_len5 : 33 = n10_d5.length := by decide +kernel
def n10_d6_0 := decStates n10_I wBank 10 7 [0x47c071f1687c6c1f,0x23e018f8363e18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l6_0 : LevelN true n10_T 6 n10_d6_0 := levelStep_fast (nl := 33) (nx := n10_x5) (decHints n10_P 319 [0x2224222624282f22,0x32b35353336c2020,0x2e2656521e32237b,0x241bd23234e21b26,0xa224421224c62,0x1e25b23b00ab1661,0x21e0226212211001,0x3383341335341000,0x331331cd33323,0xcb515110011e303,0x1880d85c8411e03b,0x24b2fcbb7c333448,0xc33000301881addd,0xc818181080132b32,0xcc1aa18b0ab001f3,0x1f3c32d9c9b3dbbb,0xd1b228dedcb3d000,0x1a10a01aa41aa419,0x22eb22e0222a61a2,0x1e3033e0301e100,0xe1ac01040004042e,0xc21e092f70f6e01,0xe01c01e21e01e100,0x104000401e11e032,0x25e0eb200]) n10_cfg n10_l5 n10_len5 rfl (by decide +kernel)
def n10_d6 : List (List Nat) := n10_d6_0
theorem n10_l6 : LevelN true n10_T 6 n10_d6 := n10_l6_0
def n10_x6 := toC16 n10_d6
set_option maxHeartbeats 0 in
theorem n10_len6 : 7 = n10_d6.length := by decide +kernel
def n10_d7_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l7_0 : LevelN true n10_T 7 n10_d7_0 := levelStep_fast (nl := 7) (nx := n10_x6) (decHints n10_P 16 [0xbcbac2b0cab1b1e4,0x9b7b5b3b5e49c4]) n10_cfg n10_l6 n10_len6 rfl (by decide +kernel)
def n10_d7 : List (List Nat) := n10_d7_0
theorem n10_l7 : LevelN true n10_T 7 n10_d7 := n10_l7_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 8 := lowSearch n10_B n10_l7 (by decide +kernel)

def n12_T : Nat := 0x3cea3cea3cea3cea
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0x5555555555555555,6,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n12_B n4_B n4_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1]],[1,3,5,6,7,10,11,12,13],[0,2,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000]
def n12_QM : List Nat := [1,4,0x10,0x100,0x200,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d6_0 := decStates n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l6_0 : LevelN true n12_T 6 n12_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 2 [0x8fe0]) n12_cfg (LevelN_nil true n12_T 5) rfl rfl (by decide +kernel)
def n12_d6 : List (List Nat) := n12_d6_0
theorem n12_l6 : LevelN true n12_T 6 n12_d6 := n12_l6_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 7 := lowSearch n12_B n12_l6 (by decide +kernel)

def n13_T : Nat := 0x3eea3eea3eea3eea
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0x5555555555555555,6,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n13_B n4_B n4_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[1],[1,2],[2],[2,1],[1,2,1]],[1,3,5,6,7,9,10,11,12,13],[0,2,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n13_QM : List Nat := [1,4,0x10,0x100,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d6_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l6_0 : LevelN true n13_T 6 n13_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 2 [0x6fe0]) n13_cfg (LevelN_nil true n13_T 5) rfl rfl (by decide +kernel)
def n13_d6 : List (List Nat) := n13_d6_0
theorem n13_l6 : LevelN true n13_T 6 n13_d6 := n13_l6_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 7 := lowSearch n13_B n13_l6 (by decide +kernel)

def n15_T : Nat := 0x8890889088908890
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true),(0xff00ff00ff00ff,4,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 4) n15_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n15_B n5_B n5_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0]],[4,7,11,15],[0,1,2,3,5,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [0x10,0x80,0x800,0x8000]
def n15_QM : List Nat := [1,2,4,8,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0,1,2,4,6,3,5]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d3_0 := decStates n15_I wBank 10 3 [0x6905da31b044b52c,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 0 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxHeartbeats 0 in
theorem n15_len3 : 3 = n15_d3.length := by decide +kernel
def n15_d4_0 := decStates n15_I wBank 10 3 [0x111f2d47da51f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 3) (nx := n15_x3) (decHints n15_P 6 [0x221340]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
def n15_x4 := toC16 n15_d4
set_option maxHeartbeats 0 in
theorem n15_len4 : 3 = n15_d4.length := by decide +kernel
def n15_d5_0 := decStates n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 := levelStep_fast (nl := 3) (nx := n15_x4) (decHints n15_P 16 [0x1e11e01e11e06235,0x11e0]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 := lowSearch n15_B n15_l5 (by decide +kernel)

def n17_T : Nat := 0xeefaeefaeefaeefa
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n17_QM : List Nat := [1,4,0x100,0x1000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 := lowSearch n17_B n17_l3 (by decide +kernel)

def n19_T : Nat := 0x3eeeee203eeeee2
def n19_R : List Nat := [0,1,2,3,4]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,2,18)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0x5555555555555555,8,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n19_B n10_B n10_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[3]],[1,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,24,25],[0,2,3,4,8,12,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n19_QM : List Nat := [1,4,8,0x10,0x100,0x1000,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n19_d8_0 := decStates n19_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l8_0 : LevelN true n19_T 8 n19_d8_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 2 [0x18fe0]) n19_cfg (LevelN_nil true n19_T 7) rfl rfl (by decide +kernel)
def n19_d8 : List (List Nat) := n19_d8_0
theorem n19_l8 : LevelN true n19_T 8 n19_d8 := n19_l8_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 9 := lowSearch n19_B n19_l8 (by decide +kernel)

def n20_T : Nat := 0x3eeeeea03eeeeea
def n20_R : List Nat := [0,1,2,3,4]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0x5555555555555555,8,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n20_B n10_B n10_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[3]],[1,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,24,25],[0,2,4,8,12,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n20_QM : List Nat := [1,4,0x10,0x100,0x1000,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n20_d8_0 := decStates n20_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l8_0 : LevelN true n20_T 8 n20_d8_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 2 [0x16fe0]) n20_cfg (LevelN_nil true n20_T 7) rfl rfl (by decide +kernel)
def n20_d8 : List (List Nat) := n20_d8_0
theorem n20_l8 : LevelN true n20_T 8 n20_d8 := n20_l8_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 9 := lowSearch n20_B n20_l8 (by decide +kernel)

def n22_T : Nat := 0xffafeee0ffafeee
def n22_R : List Nat := [0,1,2,3,4]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0x3333333333333333,7,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n22_B n13_B n13_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[2]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,24,25,26,27],[0,4,8,16,18,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def n22_QM : List Nat := [1,0x10,0x100,0x10000,0x40000,0x10000000,0x20000000,0x40000000,0x80000000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 511 23 9 512 0x40201008040201008040201008040201008040201008040201 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n22_d7_0 := decStates n22_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l7_0 : LevelN true n22_T 7 n22_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0x1afe0]) n22_cfg (LevelN_nil true n22_T 6) rfl rfl (by decide +kernel)
def n22_d7 : List (List Nat) := n22_d7_0
theorem n22_l7 : LevelN true n22_T 7 n22_d7 := n22_l7_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 8 := lowSearch n22_B n22_l7 (by decide +kernel)

def n23_T : Nat := 0x8880889088808890
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xffff0000ffff,6,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n23_B n15_B n15_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[0]],[4,7,11,15,23,27,31],[0,1,2,3,5,6,8,9,10,12,13,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [0x10,0x80,0x800,0x8000,0x800000,0x8000000,0x80000000]
def n23_QM : List Nat := [1,2,4,8,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 33554431 7 25 33554432 0x40000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n23_d6_0 := decStates n23_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_0 : LevelN true n23_T 6 n23_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 2 [0x20fe0]) n23_cfg (LevelN_nil true n23_T 5) rfl rfl (by decide +kernel)
def n23_d6 : List (List Nat) := n23_d6_0
theorem n23_l6 : LevelN true n23_T 6 n23_d6 := n23_l6_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 7 := lowSearch n23_B n23_l6 (by decide +kernel)

def n25_T : Nat := 0x37373734ffffefe0
def n25_R : List Nat := [0,1,2,3,4,5]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,0,16),(5,2,34)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0x5555555555555555,8,[4,3,5,1,2],false),(0xff00ff00ff00ff,9,[4,2,0,1,5],false),(0xffff0000ffff,9,[3,2,0,1,5],false),(0xf000f000f000f0,5,[4,0,1,5],false),(0x50005000500050,4,[4,1,5],false),(0xff000000ff,8,[2,0,1,5],false),(0xff00ff00ff00ff00,7,[5,1,2,0,4],true),(0x5000000050,3,[1,5],false),(0x5000500050005000,4,[4,1,5],false),(0xc0c0c0c0c0c0c0c,4,[4,3,5,0],false),(0xc000c000c000c,3,[4,5,0],false),(0xc0c00000c0c,3,[3,5,0],false),(0xf0f0f0f00000000,4,[4,3,1,0],false),(0x55005500550055,7,[4,1,2,5],false),(0x55005500000000,4,[4,1,2],false),(0x33333333,4,[4,0,3,2],false),(0xf000f00000000,3,[4,1,0],false),(0xf0f00000000,3,[3,1,0],false),(0x44004400440044,4,[4,2,5],false),(0x1111111111111111,4,[4,5,3,2],false),(0x3333,3,[0,3,2],false),(0xff000000ff00,6,[1,5,2,0],true),(0x5500000055,6,[1,2,5],false),(0x4400000044,3,[2,5],false),(0x5500000000,3,[1,2],false),(0x55555555,4,[4,1,3,2],false),(0x111100001111,3,[5,3,2],false),(0xf0000000f000,4,[0,1,5],false),(0x5555,3,[1,3,2],false),(0x555500005555,7,[3,1,5,2],false),(0x500000005000,3,[1,5],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n25_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 4) n25_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 4) n25_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 8) n25_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 4) n25_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 12) n25_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n25_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 2) n25_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 2) n25_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 32) n25_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 32) n25_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 32) n25_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 32) n25_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 2) n25_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 8) n25_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n25_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 32) n25_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 12) n25_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 12) n25_B n0_B n0_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(0,0,2)]),(1,[(1,1,3)]),(6,[]),(7,[]),(2,[(3,1,3)]),(8,[]),(1,[(3,1,3)]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(5,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(1,[(2,3,4),(0,1,4)]),(2,[(0,1,4),(2,3,5)]),(19,[]),(20,[]),(21,[(2,0,1)]),(1,[(2,3,4),(3,1,3)]),(6,[(3,0,1),(1,3,5)]),(1,[(2,3,4),(1,2,5),(3,1,3)]),(1,[(0,3,4),(1,3,4),(3,1,5)]),(22,[(0,0,2)]),(5,[(0,2,3),(3,0,4)]),(2,[(2,1,4),(2,3,5)]),(5,[(0,2,3),(0,0,4)]),(5,[(0,2,3),(0,0,2)]),(21,[(0,0,1)]),(1,[(3,1,3),(0,3,4)]),(23,[]),(24,[]),(5,[(3,0,2),(0,2,3)]),(1,[(0,1,3),(1,2,5)]),(22,[]),(25,[]),(13,[(0,1,2)]),(2,[(3,1,4),(2,3,5)]),(2,[(0,1,3),(2,4,5)]),(1,[(3,1,4),(2,3,5)]),(26,[]),(2,[(1,1,4),(0,3,5)]),(2,[(2,1,3),(2,4,5)]),(2,[(3,1,3),(2,4,5)]),(1,[(0,1,4)]),(5,[(2,0,3)]),(2,[(1,1,4)]),(27,[]),(13,[(0,2,3)]),(5,[(0,0,3)]),(1,[(0,3,4),(0,1,4)]),(5,[(0,2,3),(0,0,3)]),(5,[(1,2,3),(0,0,4),(0,2,3)]),(13,[(0,1,3),(0,2,3)]),(1,[(1,3,4),(0,1,5),(0,3,4)]),(1,[(3,3,4),(2,1,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(2,3,4),(2,1,5)]),(1,[(0,3,4),(2,1,3)]),(1,[(1,1,3),(3,4,5)]),(1,[(0,3,4),(2,1,4)]),(2,[(0,3,4),(2,1,4)]),(5,[(0,2,3),(2,0,3)]),(1,[(0,3,4),(2,1,5)]),(22,[(0,0,2),(2,1,3)]),(1,[(2,1,4),(2,3,5)]),(1,[(2,1,3)]),(2,[(1,1,3)]),(2,[(1,1,3),(3,4,5)]),(2,[(1,1,3),(0,4,5)]),(2,[(1,1,4),(3,3,5)]),(1,[(1,1,4),(0,3,5)]),(5,[(1,0,3),(0,2,4)]),(21,[]),(6,[(2,0,1)]),(28,[]),(22,[(0,1,2)]),(6,[(2,0,1),(1,3,5)]),(5,[(0,2,3),(2,0,2)]),(29,[(0,1,3)]),(1,[(1,1,3),(3,2,5)]),(2,[(1,1,3),(3,2,5)]),(30,[]),(2,[(1,3,4),(0,1,5)]),(2,[(0,1,4),(1,2,5),(0,3,4)]),(1,[(0,1,4),(1,2,5)]),(5,[(0,0,2),(1,1,4)]),(2,[(0,1,4),(2,3,4)]),(5,[(2,2,3),(0,0,3)]),(2,[(0,1,4),(1,2,5),(2,3,4)]),(1,[(0,1,4),(1,2,5),(2,3,4)]),(2,[(0,1,3),(1,2,5),(0,3,4)]),(2,[(0,1,3),(3,3,4)]),(2,[(0,1,3),(1,2,5),(3,3,4)]),(13,[(0,1,2),(0,1,3)]),(22,[(0,0,1),(0,0,2)]),(5,[(0,0,3),(1,1,4),(0,2,3)]),(1,[(0,1,3),(0,3,4),(1,1,6)]),(22,[(0,0,2),(0,1,2)]),(1,[(0,1,4),(1,2,5),(0,3,4)]),(1,[(0,1,3),(1,2,5),(0,3,4)]),(5,[(0,0,2),(1,1,4),(0,2,3)]),(1,[(0,1,4),(2,3,5),(0,3,4)]),(13,[(0,2,3),(2,1,4)]),(1,[(0,1,4),(2,3,5)]),(22,[(0,1,2),(0,0,3)]),(13,[(0,2,3),(0,1,4)]),(5,[(0,0,2),(0,3,4)]),(22,[(0,0,1)]),(2,[(0,1,4),(1,2,5)]),(6,[(1,0,1),(0,0,1)]),(6,[(1,0,1)]),(5,[(0,2,3)]),(5,[(2,2,3)]),(5,[(1,2,3)]),(5,[(0,2,3),(1,2,3)]),(6,[(2,0,1),(2,2,5)]),(5,[(3,2,3),(2,0,4)]),(1,[(2,3,4),(1,2,5)]),(5,[(2,2,3),(1,1,4)]),(1,[(3,3,4)]),(1,[(2,3,4)]),(21,[(1,0,1)]),(21,[(1,0,1),(0,0,1)]),(5,[(0,2,3),(1,2,3),(2,0,4)]),(5,[(0,2,3),(2,0,4)]),(1,[(3,3,4),(1,2,5)]),(5,[(1,2,3),(0,2,3),(3,0,5)]),(2,[(0,3,4),(1,3,4),(1,1,5)]),(5,[(1,2,3),(0,0,4)]),(1,[(1,3,4),(0,3,4),(1,1,6)]),(5,[(0,2,3),(1,0,4)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[1,2,3,4,3,2,1]],[5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,34,36,37,40,41,42,44,45,48,49,50,52,53,56,57,58,60,61],[0,1,2,3,4,12,32,33,35,38,39,43,46,47,51,54,55,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x400000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000]
def n25_QM : List Nat := [1,2,4,8,0x10,0x1000,0x100000000,0x200000000,0x800000000,0x4000000000,0x8000000000,0x80000000000,0x400000000000,0x800000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 141 141 1048575 44 20 1048576 0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[12,3,15,22,4,13,32,19,18,8,21,16,39,0,43,40],[7,26,14,20,25,1,2,37,10,5,17,73,121,42,35,95],[44,33,45,134,57,124,88,56,62,84,119,61,140,72,54,82],[36,93,49,117,153,303,50,145,155,141,154,171,31,27,70,122],[157,152,151,150,136,170,215,217,486,788,71,85,149,148,162,189],[165,160,163,181,270,60,69,123,142,156,192,187,188,250,63,419],[562,29,127,98,146,269,132,161,159,186,177,178,211,182,183,254],[190,216,219,228,268,279,334,58,137,147,144,143,158,317,191,248],[335,315,164,339,180,292,195,222,328,278,342,325,831,474,456,505],[725,64,9,225,285,286,319,174,237,229,249,235,194,272,179,168],[246,167,265,175,221,274,210,223,242,275,172,271,276,332,333,343],[547,87,853,754,723,724,826,283,344,241,233,238,207,230,293,324],[337,196,185,169,261,166,173,176,244,252,305,253,310,193,321,320],[203,457,209,214,218,231,236,327,515,204,322,323,329,266,267,326],[184,758,477,490,504,512,522,571,666,873,67,34,24,130,287,288],[257,289,294,281,260,307,258,273,298,302,306,199,212,206,239,224],[251,311,637,475,901,624,478,514,458,736,481]]
def n25_d3_0 := decStates xRoots6 wBank 10 17 [0x340d000400340d0,0x25b8000d1820b00,0x698002141e1b8003,0xd39883f00050988,0x101e000153101e00,0x23e680fc0002a6,0xc407810000c4004,0x7240001883f02000,0x40038344003101,0x20002003f812080,0x24101bcd00e009]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 2 [0x1e3]) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxHeartbeats 0 in
theorem n25_len3 : 17 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n25_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 17) (nx := n25_x3) hs n25_cfg n25_l3 n25_len3 rfl
def n25_d4_0 := decStates xRoots6 wBank 10 48 [0x20d10780011cc5,0x206800042800035,0x580d00008440020,0x4628040083e14a02,0x1516d041f80028,0x1b820000b68006e0,0x5213501e001a9314,0x118000c4628000a,0x5027009040001891,0x20804800681b0001,0x348d20e01200063,0x220b000691a40080,0xd334401000d33,0x2821180005a6282c,0x542d41002000a10b,0x800016a08010000,0x510344000b4d4008,0x34688120800016,0x540b800068c51b80,0xd1a80002a0d1,0x2255200001a35010,0x4c04800911a20024,0x234b26a867200532,0x2469649191a59060,0x2c1328c16234b200,0x6a1a8010206a198d,0x542a3500b040,0x618a008000a8c882,0x1e0000f31401001a,0x1e438fc0001e628,0x40780f3141e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := n25_g4 (decHints n25_P 33 [0xe3f1b6b5556b392f,0xfedd1fed3dd50fcd,0xffd60f11f92fcdd1,0x1fcd04ff3f3e1f50,0x11f21f9d70f2]) (by decide +kernel)
def n25_d4_1 := decStates xRoots6 wBank 10 48 [0x440380001503d04,0x7e24146008060017,0x6b44828c38120a31,0x6061465924824146,0x1549510078a328,0x6616e00032660020,0x264d400800264,0x49a8058004c9a8d7,0x100099351260009,0xa820020035e6a0,0x28204400e07800,0xc1c0001018c0080,0x2031927000203,0x692500004063360,0x5400080d22380008,0x101986b000101986,0x4f0002033017000,0x39c41b9480004082,0xd0075004e1940,0x1a00e88004008,0x40035c0744016,0xe900020002a03a2,0xc440020041f0,0x4118000622000846,0x30cc1b800030d805,0x1700006198d88000,0xc4108c0000c330,0x400006208020fe00,0x44a400031040103,0x2209506e00018820,0x31100108e0000c,0x4c3f018530086a80,0x4ac0c2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_1 : LevelN true n25_T 4 n25_d4_1 := n25_g4 (decHints n25_P 5 [0x3d1feded80f]) (by decide +kernel)
def n25_d4_2 := decStates xRoots6 wBank 10 48 [0x6030e20092c030e2,0x18011aa061c40111,0x1f83c29802001b23,0x496078712561e14c,0x70e20088e0f0e200,0xf0001a18a013661,0x3e8d4009b4298,0x31b0880047d14c02,0xc00081330010005,0x1a201002000ac809,0x10012d3441600056,0x6883c2e0006280,0x52f001010052e0,0x8083c1180062804,0xc004047f0242300,0xf2600018a1c0121,0x3143836400314,0x287033000628fe33,0x350008d07844000c,0x6296e0580062b,0x315b60009523001,0x180b0006285c0b00,0xc5010da000c52,0x27d9720018a1c83c,0x4000314044c40031,0x812db800689b63,0x4004042e00403001,0x83cdc1466e00201,0x661bc95024231bcd,0x285303c00028720,0xda]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_2 : LevelN true n25_T 4 n25_d4_2 := n25_g4 (decHints n25_P 16 [0xfd9d3e1f3ddcd70f,0x50f3f3fcd04fcdcd,3]) (by decide +kernel)
def n25_d4_3 := decStates xRoots6 wBank 10 48 [0x50003d4401e050a6,0x800800509a80081,0x6e4a600801000a14,0x64e03c003747203c,0x40015815440006e,0xa9a8378000a9a80,0x8e0001535132000,0x2a6a3780002a66,0x540c000054d44cc0,0xa9a8de8000a9,0x5351be000153503a,0x20002a6a2680002,0x3500200400055040,0x60002a6a02c0002a,0x55040e000054c43e,0x2a8806e9a8000,0x40300015440011c4,0x60029b0000aa2000,0x1e048003180047c9,0x8103c9b800630,0x1048004087f02412,0x206844002201c01,0x1100406f000d40,0x6370006c0023901a,0x4000411bf0009c19,0xb020001a8010020,0x4103804000310,0x9a2001a81b8e008,0x44009700003600,0x200022000806080,0x6024100011000409,0x2038104080008402,0x3740100c004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_3 : LevelN true n25_T 4 n25_d4_3 := n25_g4 (decHints n25_P 21 [0xfed580f1b11f11f,0xb351b60f5e1f60f5,0xd1f5ed5351]) (by decide +kernel)
def n25_d4_4 := decStates xRoots6 wBank 10 10 [0xe4020040300140,0x5e690720b0060022,0x2981e074a6024121,0x43f8120e9c43f03a,0x7880298380241d38,0x2e8067109c4014c3,0x138]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_4 : LevelN true n25_T 4 n25_d4_4 := n25_g4 (decHints n25_P 0 []) (by decide +kernel)
def n25_d4 : List (List Nat) := ((n25_d4_0 ++ n25_d4_1) ++ (n25_d4_2 ++ (n25_d4_3 ++ n25_d4_4)))
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := (LevelN_append (LevelN_append n25_l4_0 n25_l4_1) (LevelN_append n25_l4_2 (LevelN_append n25_l4_3 n25_l4_4)))
def n25_x4 := toC16 n25_d4
set_option maxHeartbeats 0 in
theorem n25_len4 : 202 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n25_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 202) (nx := n25_x4) hs n25_cfg n25_l4 n25_len4 rfl
def n25_d5_0 := decStates xRoots6 wBank 10 48 [0x4704dc1cc1223ce2,0x20008023a220001,0x11cdc0001a11cd50,0x2418002399a00018,0x47414a50004735,0x80023a0a010160,0x5050580011cd5008,0x1f88284a0100023,0x1449430020040,0x160000a24a28010,0x1018c707800018e5,0xc6383c0314e1a80,0x403019031cd380,0x340020180c81830,0x19120040015c0645,0xa80c6b002250ae0,0x100c1201912004,0x2a24530020180c89,0x1a02111004031504,0xe10106c800420,0x202141000fd020dc,0x1404222010020001,0x1f02111058000,0x8883c0001063802,0x8414010340002,0x6800042180b8160,0xb0340002114008,0x42200481a000108c,0x4f0a4cd0040d0000,0x20003e14a22011,0x30a4c70081f0a4cd,0xe010021498e0101,0xc2940c25008293,0x40083e14a2401002,0x403044000a55003,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 := n25_g5 (decHints n25_P 57 [0xf514f85f558b555,0x1c7f1b1ba2f0ded0,0xfd7fad0ad495f90f,0xfed00d1ff3f04fd1,0x24f0f3ff3f04f0a5,0xa04f5f3f0a500b5f,0x200ecd1205a]) (by decide +kernel)
def n25_d5_1 := decStates xRoots6 wBank 10 48 [0x731c0100c1c0a512,0x40085e638040585,0xbcd2094020bcc70,0x200824179a40081a,0x1911008002e84641,0x8c6a806001742,0xc70083c3f8ce70c,0x8009ca0a270047f,0x470083c710e61a00,0x6a9d14e1a8649d1,0x30683b2cc254eca7,0x761d9c6010341d9c,0xece314c3b29c012,0x6128a61d9c6010a6,0x3b4142501c3b38,0x12a781d9c60204a0,0x44e0eca74f43b29c,0x2a7c5384a0187671,0xc500e60953f29c2,0x14e01078a01cc010,0x38cbb240a7009c5,0x400120828040392,0x240e30f89029c040,0x40005a5120a01006,0x90500400288d500,0x2128253804008005,0x1571cdc09dc629d,0x3927283ce414e00,0x47000203fcdc0780,0x1b800a19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_1 : LevelN true n25_T 5 n25_d5_1 := n25_g5 (decHints n25_P 39 [0xf0df7f0df51b5454,0x66b1b1bc5f69e7f3,0xfc5f3f0dfd5f6b6b,0x4bf03bf92fac2fb2,0xf6811df46bf65bfa,0x590f9221d]) (by decide +kernel)
def n25_d5_2 := decStates xRoots6 wBank 10 48 [0x3370370000f16d05,0x20000b66c0000a8b,0x16ce20dc1d16ce20,0x1b8202d9c41b8bc,0x69358100014437,0x2000060d28a0001,0x4693500203069398,0x2820000d26a0000a,0xc728dc0000f484d,0x1b80002ae59b8000,0x145370000545a,0x1831228240c45982,0x80c188e6010000,0x46a8121180031222,0x4800189121980018,0x7a0120e8c4790120,0x432378c7000fd518,0x68c68a06a6f14e1a,0x1200063450120002,0x13c1c024319cc008,0x202400348da000d2,0x26f964008246f9e,0x2451200407244f20,0x4009c05b01c00806,0x1c922780100ce03c,0x9124790004913ca,0xe133001248b2004,0x18000ab986e05c00,0x13100e30e013100e,0x13a00a90141e4920,0xd3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_2 : LevelN true n25_T 5 n25_d5_2 := n25_g5 (decHints n25_P 99 [0xbe3f3921df5e3f35,0x21fa5a6b56ba1e06,0x1f8b5558b8b941e5,0xb6b1b337bf36b552,0xf5aa6b56ba1e56b1,0x5ff7f44f34fad580,0x1df8bf06f08ff5fe,0xa11df360f301df51,0x4f54f70f701dfa2f,0xa91dfd91df251df6,0x540050fe1fdd00dd,0xf1f5a00a7579420b,0x14f9d16f]) (by decide +kernel)
def n25_d5_3 := decStates xRoots6 wBank 10 48 [0x4104f20240034cd9,0x26008005e9a60097,0x8bd23c16000bd3,0x28a0040001e16a0a,0x202d2cc000540f0b,0x16a2800040169ac2,0xc0b4e601000030,0x6a2201078169cc01,0xb4d5024230002,0x1a833000169aa6c8,0x20002d448000542d,0x4c08000169a80482,0x742d3c8020742d3,0x26a0044005a73012,0x4c1324cb30400052,0x2000499aa351265,0x224ca709c9329c,0x1804e694e0a1265b,0x130691119013068e,0x39c0983471808000,0x604c1a38c13068b3,0x346a804098347183,0x3540f068970000f0,0x518345980807834,0x68d5038000141a45,0x638d40d166000680,0x68d506000068,0x51aa118000d1aa2e,0x440001a355300001,0x72000346a8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_3 : LevelN true n25_T 5 n25_d5_3 := n25_g5 (decHints n25_P 92 [0x1fe2f50fe1fd2ffd,0x6f28f18ff1f41f3,0x1df351f9bf8bfe7f,0x1dfa2fa11df74f60,0xf1b3ad3338f61f80,0x31df54f1b31f33ab,0x5548fa5055e31dfc,0xf58f0a30a71f051f,0x7075a0057451df84,0x6f6c11df6626f0aa,0x12f02f46f78f68f3,0xdf1b56fdc0df68f,0x8f66f88fbbfa2fff,0xa8fcbf76fa0f9]) (by decide +kernel)
def n25_d5_4 := decStates xRoots6 wBank 10 48 [0x2414040780006905,0xd222020040003,0x29dcf068a7010090,0x4718840d14e13834,0xdd0068b30080906,0xa0347a07c010347,0x1a35814068b6000,0x326e000346b02400,0x530014a25c1d068b,0xa599804800a51,0x314ce309dd129c10,0x26828ca2994e0102,0x29c5329c04008001,0x4048a6718ba2994e,0x2c8f0f80214ce300,0x698de0109647ba42,0x14d354010014c355,0x69740991a5d00200,0x9234ba2347e1208,0x1c40996651826598,0x604ca70400004cd9,0x266c0000a8266e03,0x370003509d040000,0x10be66820001a8,0x7d120100b17cd501,0x100e86b01c008062,0x40000c1d114000,0x4060e873]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_4 : LevelN true n25_T 5 n25_d5_4 := n25_g5 (decHints n25_P 59 [0x5fc7f6661b98f90f,0x51dfa31df931df9,0x57075a0aa7d7fd7f,0xadb8f690f1b6600,0xf03ff2fc8f86f0ad,0x5aa7570a00703db,0x8ff7f13f94f81f]) (by decide +kernel)
def n25_d5_5 := decStates xRoots6 wBank 10 48 [0x51d0d40083c1d0e6,0x6c080003a1a80002,0x3540238ca7030e32,0x60c8547900007854,0x500001c050a93001,0x151c607000028548,0xd50302a2d80201c,0x10001520a0006815,0x400c000a9110100,0x4e1514e41854538,0xa912008030a8e3,0x60e0547901c0180,0x338010000f191050,0x60c886000100c8,0x3000054643300400,0x3a846820000c86,0x4dc0040001c0f444,0x60180793c0001807,0x5803d140100c03cd,0x2b01e88802001,0x73546f0000f35401,0x1c0001e6aa640001,0x3cd54cc0003cd52,0x21d000079aa18000,0xf355340000f35,0x10020001e828020,0xf354160000f354,0x8700001e629f600,0xf444011c40003d1,0x20798e00806000,0x203cd30580f25c02,0x89]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_5 : LevelN true n25_T 5 n25_d5_5 := n25_g5 (decHints n25_P 103 [0xb731b3721df73d8f,0x51b1b75751b55751,0x50c5510c0c4523f1,0x1b71e1b70e1ba33f,0xa1b7a73ea7a1b33f,0xd396f0aa771ea72e,0xe2f38f22fa4f22fa,0x921df5721df57bf,0xf0adebfc21df0dbf,0xfbf09ff8fe8f031d,0x1e533abf341fa6fa,0xf0531df1be2f1b1b,0x43f19]) (by decide +kernel)
def n25_d5_6 := decStates xRoots6 wBank 10 48 [0x103d050047103cd3,0x80b01e6a8080100,0x358040047103d110,0xa81e8a0020a01e,0x50010540f3580100,0x5c1aa020020a81e8,0x54b837001000,0x60905d006001706e,0x4e120b3754482cc0,0x246241661809059a,0x7058482cc01120b3,0x4a6e01251966518e,0x4192a0f2000154,0x60caa04d00e0c9e4,0x1c193c8040040001,0x1120003832790600,0x4194882700407065,0x80e0c9e40100203,0x1929c1601c193c90,0x326e03c0c94e6d0,0x100400065141b800,0x324e152001326e07,0x37000080aa370002,0x380a980001000a,0x40001c055803000,0xb0000380a980040,0x52209c0101c05488,0xa828040080e02,0x100005414180040,0x1b80f000029ca340,0x2000054514f00005,0x82]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_6 : LevelN true n25_T 5 n25_d5_6 := n25_g5 (decHints n25_P 50 [0x53f00eada4f531df,0x6f16f29f53f831df,0x1dfb4f03ff2fc8f8,0xc3bcd0df5c0df3b2,0xdf49f39f3b6fb60,0x8c0df3ac0dfad36c,0x359f1b0cf39c0df3,0xdf69f4505d0df31b,0x3dc0]) (by decide +kernel)
def n25_d5_7 := decStates xRoots6 wBank 10 48 [0x15142f800014cc,0x20000a8a01c1800,0x80100005510a60,0x40702c0000a8a01c,0x2820370007582035,0x6b048000406e0000,0x809e54000080,0x406b0040004067,0x5654400080d61300,0x101ac05800101,0x3580100020358ab,0x22000406e06e0004,0x809e29000080dc0,0x21016c0104057204,0x2c202d80b080b654,0x3ae6b0021016c5,0x4e604400548dc004,0x70ca039d4128ca03,0xc00801194074883,0xe8a0040006803a,0xd0074600b00034,0x20006803a200480,0x10020040001d410,0x6718080b00003a22,0x83001ce3008ac01,0x39c60102c039c60,0x35c073704e008,0x200e790000a80e6e,0x10001f01d300049,0xe910040f80e760,0x31d83700200403,0x1a0186e00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_7 : LevelN true n25_T 5 n25_d5_7 := n25_g5 (decHints n25_P 48 [0xf1cf57b007b1b55c,0xb6fb0f2cf89f9d79,0xec0f0b63f63f2cf,0x573f5073f373f99f,0xfc0f73f99f5aa99f,0x40b96f3c21dfcd0d,0xe0df8a1df0ec4f10,2]) (by decide +kernel)
def n25_d5_8 := decStates xRoots6 wBank 10 48 [0x4398040010303114,0x215818790048181,0x31300582b030f20,0x50189800200014,0x39530000c3381600,0x1867030000186,0xe61fc00030e60d4,0x4800061cc1c00006,0x72410370000c4192,0x61e447000061,0x4371d90000c370d5,0x38000186e3b40001,0x311808c00030dc1,0x4000186e01211800,0x30dc11000030dc19,0x1c800061b8020000,0xc4312a0000c370,0x2000062180200400,0x44140003114410a,0x22802016000188a0,0x3114010010000c,0x6e000188a0080b00,0x2d8020900c3b0040,0x573b60616c37818,0x30ae1080c2b82703,0x7300482818730040,0x1030e60080b030,0x61cc0102c061cc01,0x250080c398370080,0x58760ea000586e0,0x60080b0b0e605c00,0x1002161c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_8 : LevelN true n25_T 5 n25_d5_8 := n25_g5 (decHints n25_P 41 [0x2fb9f3cfa9fae0df,0x61df661dfb4f03ff,0xf28f906fe5f906f7,0x908f8e0df9a9f9b9,0xdf9dae0df93cff7f,0x5f83f4cffdc6f3e0,0xdf4cf3c6f8e0df8,0x6b9f06f8e]) (by decide +kernel)
def n25_d5_9 := decStates xRoots6 wBank 10 48 [0x2b514094020b0e6,0x2018ec910720580,0x4189e1386529c020,0x4570040020c67000,0x30027703c3980241,0x1e1d802004000788,0xae09c3c2b8022b8,0x3004ee878730041e,0x10f0e60080b0f0e,0x1cc128041e1cc010,0x5175543984e0083c,0x6882860000686a84,0x3435402004000,0x8a15e000686e02c,0xfa2d801070000d,0x2a94e000ac6c1b80,0x908c0020518095,0x1028a0cc001026e,0x205881398040580,0x4ab1cc013bc538,0x5004000283d4444e,0x4aab94e0b8001e99,0x388a701000388d50,0xac13a013be53804,0x89a29c27268a700,0xa9aa008006b9aa0,0x4e30782b29c01000,0x4012159c63f81215,0x5635402000563343,0x16000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_9 : LevelN true n25_T 5 n25_d5_9 := n25_g5 (decHints n25_P 39 [0x99f06d6f5f0dfc0f,0xf622f44f9f5f373f,0xf0dff5f44f5cf3c9,0xcd0dfad66e6fa5f7,0x964051df096f19f0,0x8ff1f84f34f251df,0x9fe]) (by decide +kernel)
def n25_d5_10 := decStates xRoots6 wBank 10 48 [0x158d102400158d9,0x211000052220080,0x564a307800028e50,0x48183c002b4728e6,0x3634c02004000d,0x598040086c7182c0,0x4e50012d27409780,0x8060fa42010020f,0x55008a9000cd0080,0x152001aa05952001,0x354012a40035526,0x701100063802f080,0xc749c22000c70,0x647044001a694044,0x4e4001037880025,0x6386a00800638040,0x416000c706016000,0x7000639b40014e1a,0x270101e000c70381,0x20180081a62001,0x51a00100c0040c18,0x440019a0b8440019,0xdca4088004144f0,0x6a804008b80020a,0x352e0009d0585c00,0xe00066830068006,0x1050092f000cd0b8,0x18006a8040084600,0x100c23001110582,0x2220081211800888,0x6000cd0580908c00,0x10d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_10 : LevelN true n25_T 5 n25_d5_10 := n25_g5 (decHints n25_P 84 [0xf509f500001df09f,0xf514f2cf24f5aae8,0x2df1e53d1df4b1d9,0xdc4fc4f43f90f140,0xf5ac0df9c0df0cfc,0xdf518f05e9f50559,0xffb6513f5b6f50d0,0xfb602fcbfdc0df26,0xf563fb0f89f50e6f,0xf93f1bf9f5bf001d,0xafe4fd4f91f00f0a,0x4cfa41df14f5c6f1,0x1b2af7f6fd2f5]) (by decide +kernel)
def n25_d5_11 := decStates xRoots6 wBank 10 48 [0x6000d902c6e000d5,0x2a009b2001aa048d,0x400033401254003,0x6a85c0800066804,0x5c10000d502c1000,0x19a00820001aa3,0x401198003542e00c,0x20008282c330006a,0x1611000354020044,0x120019af18004e8,0x2748c024003342e,0x66bc80011aad80,0x3355c0008d208b90,0x25200066bca01000,0x38003355d0008d39,0x11a5b800468e01,0x404008ac00105230,0x20a020041800082,0xb00105010020e80,0x5c05800628080f0,0x31402004bf00105,0x3a008006a85c3b80,0x3540241c01001053,0x6008008297200800,0x1027004004140420,0x62872010020020a0,0x1000c50b801000,0x20a1c82c001aa6e,0x1e000c5010020580,0x20a1b9720018a020,0x6000c50104e00800,0x6d85]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_11 : LevelN true n25_T 5 n25_d5_11 := n25_g5 (decHints n25_P 153 [0x4af585f7a8f3af7,0xf5593f55e4f0d4f0,0x591f3e0df1b2af07,0xa75770f07f83f5cf,0x5a00a7570a6f5a00,0x7f5a00a757a0f0df,0x3af0001b6c0df1b1,0x93faa775a00a2af5,0x6f91f77556b6b61f,0x5a00a757b2f6b6b6,0x91f0e4f37fa6f27f,0xb2f5a3f5a50a93f5,0xfb3f50d555afb2f5,0xf12f78f1b1b56fcb,0x351b1b11f90fedbb,0x580df1ba6f551b6b,0x556b6ba6ba17fb2f,0x55aa]) (by decide +kernel)
def n25_d5_12 := decStates xRoots6 wBank 10 48 [0x1001111cd5e000c5,0x64a80088808008e,0x4440904000364010,0x6002220206001800,0x40300141004bf00,0xb00600222020040,0xe500801090e5010,0x1002571ca0102c12,0x2225c4e008ae3940,0x3853bcc1112e378,0x1390e3138a729c1e,0x605384ef394e0100,0x4a709d0029c270,0x60b14e13a02539cc,0x101e29c42058a709,0x270ba53bd01394e0,0x157ce336c7029c,0x19c601002251c601,0x20c00338c022b00,0x67188400806718,0x34200100ce339801,0x2019c617002019c,0x38c020580338cdc0,0x2001ce9209c01006,0x3002004e73980200,0x2892030000286,0x16000143d002004,0x10286b0022a0286b,0x6609c01050e60043,0x10020a1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_12 : LevelN true n25_T 5 n25_d5_12 := n25_g5 (decHints n25_P 32 [0xd4f1e51b1b5a6b5,0xf1bb3f37fa3f27f0,0x17ff4f90fc5f551d,0x22a78b7f4fa3fe4f,0x8ba]) (by decide +kernel)
def n25_d5_13 := decStates xRoots6 wBank 10 48 [0x405112004e8050f2,0x2a02889002018a,0x4300d0003d370013,0x1ea28010220007a,0x40d0f4f202c1100,0x1424e136b014c0,0x5e937002000a1330,0x5138002b04e0000a,0x5600056054dc001e,0xa9b8008000a9,0x5370030001537071,0x120002a6e26c0002,0x54dc58400054dc0,0x58000a9b8f5800,0x15270010001537,0xa9b89a8000a9b80,0x20001533082000,0x2a6a0160002a6a,0x400400055140040,0x2a5b06e0002a6a0,0x60380100c9444801,0xfa281c024581c,0xc0007d50038010,0x2018380fa6007002,0x44b2004032c4f200,0x5e01c00962790025,0xe004853c9627b0,0x1cc008060890a98,0x104800418380740,0x2240b024001ac010,0x2001120040304800,0x20482]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_13 : LevelN true n25_T 5 n25_d5_13 := n25_g5 (decHints n25_P 123 [0x1b71b71e8ba5fa5f,0x4bf1b1b770e1b3bf,0x1df3d21df6b6bc2f,0xa7375a00a7571b82,0x531dfa4f3ebf3a22,0xf8f3321df6cf19f0,0xdf31b3ad1b737333,0x1df1b1b773fbf431,0xf8f77336b6b31f03,0xf5c0df6cf6b6b46f,0xf3333f031df23ff8,0x1b6b1b431df80ffb,0x331bfbfe3f1b1b6b,0x84f57b007b0020ad,0xf951df5270df58f5,0xe1f0500a51d]) (by decide +kernel)
def n25_d5_14 := decStates xRoots6 wBank 10 48 [0x448160241200112,0x600224070600180,0x40300142298010,0x40b0060022407004,0xdc03422000dc03,0x901a001b83901a0,0x4003301003400370,0x200e0006e03006,0x5c0100100c1c0015,0x20001b81c8ce001,0x370090400037003,0x16080006e2b60800,0x9c58c10000dc0,0x660e0080006e020,0x3810000cc0081000,0x1a805820001a81,0x10400035077040,0x48004e06e080006a,0x140e40200c00430e,0x4e07205806002,0x3600904000360d1,0x12018008c1040800,0xe40100c00440390,0x49801c0080643224,0x746f2d80100c1121,0xe96c010020e9cc0,0x41d3c838074a6058,0x10020483a7900201,0x72034f205809074f,0x24401002069cc008,0x178a605c0100c0d,0x201ac87907]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_14 : LevelN true n25_T 5 n25_d5_14 := n25_g5 (decHints n25_P 202 [0x3f37f0050fa51df5,0x757070b5f24f9d0b,0x4f39f49f05a0a00a,0x550af9d351f1af0d,0xdf5a0a00a7570730,0xaa7794f77705fb41,0xa757071e6b71ff9f,0x775581f7775a0a00,0xa757071e6b88f0af,0x9f50af01af5a0a00,0xba6b5a0a500d4faf,0xfaa21fa5a51b6ba6,0x2a22a78b72755a05,0xf4e7b3f7737f78ba,0x9f1e7001e6b74f4a,0xb2e6b60fa41dffdc,0x2eab41dfa6ba6b1,0xfa37f5b3fb3f7370,0x58fa0055a0d4f053,0xbb5f03ff2f5270df,0x948b8]) (by decide +kernel)
def n25_d5_15 := decStates xRoots6 wBank 10 20 [0x43c8600040327122,0x201838910600183,0x4881600c1c3c8020,0x44015c0100201822,0x48039825200ae0f,0x814c12900530040,0x4e60dc70040e60e0,0x806081e4128ba01,0x33a870208103a80,0x1ba008067907c2e8,0x3488c105c0100d22,0x201a44b28c00080,0x5980100ce2174020,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_15 : LevelN true n25_T 5 n25_d5_15 := n25_g5 (decHints n25_P 32 [0x48f8b5b8f0e551df,0xbf4f6b05f51b3555,0xf6b6bb41dfd4f6b6,0x958b55f4f9927ff4,5]) (by decide +kernel)
def n25_d5 : List (List Nat) := ((((n25_d5_0 ++ n25_d5_1) ++ (n25_d5_2 ++ n25_d5_3)) ++ ((n25_d5_4 ++ n25_d5_5) ++ (n25_d5_6 ++ n25_d5_7))) ++ (((n25_d5_8 ++ n25_d5_9) ++ (n25_d5_10 ++ n25_d5_11)) ++ ((n25_d5_12 ++ n25_d5_13) ++ (n25_d5_14 ++ n25_d5_15))))
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n25_l5_0 n25_l5_1) (LevelN_append n25_l5_2 n25_l5_3)) (LevelN_append (LevelN_append n25_l5_4 n25_l5_5) (LevelN_append n25_l5_6 n25_l5_7))) (LevelN_append (LevelN_append (LevelN_append n25_l5_8 n25_l5_9) (LevelN_append n25_l5_10 n25_l5_11)) (LevelN_append (LevelN_append n25_l5_12 n25_l5_13) (LevelN_append n25_l5_14 n25_l5_15))))
def n25_x5 := toC16 n25_d5
set_option maxHeartbeats 0 in
theorem n25_len5 : 740 = n25_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n25_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 740) (nx := n25_x5) hs n25_cfg n25_l5 n25_len5 rfl
def n25_d6_0 := decStates xRoots6 wBank 10 48 [0x239c02004003a925,0x661091e71804009d,0x23caf0d43223ccf1,0x4479d43991e5386a,0x3c350c96733c1804,0x6e8d0f694e1aace5,0x40011cdd0004011c,0x39aa010002399a04,0x1000473540b0004,0x3dc5d802001f86a8,0x600407014b24c968,0xa249b800032249b,0x33c0003049378000,0x6000926b80400092,0x24f200412124f202,0x793deb497c008062,0x50018ce004035a8,0x316e00034031ea0c,0x100078019150680,0x22c008943c00c898,0x7018d7004141e006,0x20380a032640081,0x4480e00405019160,0x20317c008f20380c,0x18be0000c018fc3f,0x7b0001600c7e0180,0x479019160042c018,0x18307580c6700208,0x18cd00436018d,0x4008000324a0c0,0x5800018f5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_0 : LevelN true n25_T 6 n25_d6_0 := n25_g6 (decHints n25_P 357 [0x2dfac865df64f2df,0x57b1c5df9e2df65f,0xe5ed54b8b555c3f5,0x99cccc9cc98b54b4,0xb95c3fc3f5e54bcc,0x20a0008b54b5e54,0x55cc9cc9955eda50,0x3fc11df2e54b9595,0xfcd37704fa92f5e,0xb0d1ba72df0e1b58,0xa1b21f1b2b2df1b1,0xdf3331b70f1b11fa,0x1f5531b3332f3b72,0x31b1bf3f80f1b2,0xf0030a32f50007cf,0x35a50a11f580f04,0xfc030a5000e72df0,0xd0f60465a50a60f5,0xfd07b1e08cf00383,0x85cd1f57b007b9d5,0xa504000fd39d1b,0x94040005a421e04,0x454000154421e040,0x5a00022254554459,0xf447fdd10f5bf4f,0xa1df2c2f09cf42f5,0x71f9cf1b1df231fc,0xca1df42f31b1df2,0x200b6360460b071f,0xdf48ba3262322444,0xdf3457f1ac4dfac4,0x660019d4df401ac4,0x202228ba22724b2,0xe0226af4b25a5003,0x2df8ba22a78b72a1,0xb8f2dfac755df67f,0xfc855df5]) (by decide +kernel)
def n25_d6_1 := decStates xRoots6 wBank 10 48 [0x635c0100c2101913,0x300900c678022a00,0x18d70fc12018d70,0x60c0060319e00824,0x2c0623c010c80635,0x311e9c0300319eb,0x40623c2e0188f2f8,0x31ae0c07e0318e1a,0x20040639ca60040,0xc638300080c638,0x31cc18018c71a001,0x2803226009d0031e,0x3080301913004031,0x46e0300a00c67002,0x2857018de0005701,0x31ec008ae031ac2,0xdc054062780115c,0x1822032640900003,0x1e0496c018de0040,0x1d20900c6f2d8031,0x2018ce00c12018de,0x2c1f824031ac0c02,0x400627801048063,0x48480c4f1d20313c,0x14f60380100c0644,0x88f222a2c0080a2,0x445378181148f004,0x8060888a990a808,0x4527803150453780,0x242293c2a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_1 : LevelN true n25_T 6 n25_d6_1 := n25_g6 (decHints n25_P 354 [0x4f0219f2dfd2f74f,0x1f5014af2dfd2f07,0x22214f5a000222e,0x20d02225a2e04b00,0xfa7991b71b75a000,0x5a0002221b6b1be1,0xdfae2df6cf2df51f,0xa500d2f020222955,0xf55561f58b50e8b5,0xe5a14faa7baaa520,0x2df014df2df55aa1,0x4b261f51f274f1ef,0x3e0f388ba226af72,0x3c2f1b73781b1e03,0x1f0c2f371f31f31b,0xf3c13df57b500303,0xfe0f3833c2f01e5d,0x43df5c21e031b371,0x2a22a78b7272a227,0x6df0a06df4668ba,0xa28b906df244dc29,0xf906df5c8ba2a222,0x22025a0a00220274,0x4f002202025a0a00,0x2215f025a0a5007,0x6df2743df725a0a0,0xb0077078ba2a2290,0xbb06df2226257b07,0xa074f20020b0b200,0x226300b0ba2558b,0x6df460bdc5a4e020,0xa222a7222a8f0080,0x5a0a002202008ba2]) (by decide +kernel)
def n25_d6_2 := decStates xRoots6 wBank 10 48 [0x211900403114f2,0x20010898004208,0x35c021000833c010,0x43810898000d010,0x340221c0833c0100,0x422a01000420108,0x840211902c00210,0x8000c8108e00600,0x1500800014084341,0x108a8160000a042,0x14084700100005,0x3c00040041bc0e00,0x300837822080083,0x86800b68106e800,0x2808454020000a02,0x1404232058000,0x4010000a02111024,0x7810798000f8106e,0x4f20c00020cf0041,0x420e13800041,0x729400020d70084c,0x420e35800041a,0x2ac00020d70080b0,0x6b804008000420e,0x800021070580002,0x806000108984a0,0x84340d00008374,0x8000422a0102200,0x4d3b000020dd02c1,0x480419e0b800041,0x33c4f090083344f,0x16110106b8041101,0x20f32ac22020d70,0x1a8640419e0081a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_2 : LevelN true n25_T 6 n25_d6_2 := n25_g6 (decHints n25_P 186 [0x6df606df1e20e0b2,0x2a8f2002002a5570,0xf46fc83dfa2558ba,0xfb51df6bf5204f3b,0x761df2266f1b8ff3,0xd1b237f1df66f31b,0x88000dc008fd34b9,0xcd8d0f5e1df8e1df,0xf3a0f4b4bc8f1b00,0xf46f03f00f86f8f2,0xf62df1e0d52df00,0x50110036f0c5f0a5,0x10005aaa0f500f00,0x4b1b92ff6f030f6f,0xfa1f11f821f3e3f,0x4bf0f70f00f380fa,0x3dff6f030f0f,0x3203df1b103dfc5f,0x82df00e52df088f0,0xa00a4b586f0a1e0e,0xcc2e9cc94b90e4b5,0xd2df88ad2df4b4b9,0x9ccc5f30303df88a]) (by decide +kernel)
def n25_d6_3 := decStates xRoots6 wBank 10 48 [0x5020af00809020cf,0x1073804058107386,0x9402020e7008010,0x2000106e3e00414e,0x20ea0040d020f203,0x1f824041e40c0240,0x42937401048083c8,0x49baf88524f80067,0x107c293cc0007c2,0x526b80400052678,0x3004000a4d702c00,0x524f8020180014a2,0x23c0200c2933df20,0x703e149bc01052,0x24de00c110002947,0x182214a64018381,0x40e004030a512004,0x5e678020505e69,0x5702c000bcd70080,0x42179a600800179,0x723c350c82f33c01,0x5e478041791e0b85,0xbcaf0d42f23c180,0x41793c0685e4f06a,0x18f3000ba118d504,0xa2322a019742,0x4020040011907004,0x31ce008060008c89,0x271a04629c020044,0x136b71]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_3 : LevelN true n25_T 6 n25_d6_3 := n25_g6 (decHints n25_P 319 [0x6a1f6cb9cc4b4b1b,0xf594e5954b56cb4b,0x8b5554b3e54b95c3,0xa2e0333df233df0,0x6f50ac8f5f2f003f,0x853df1e05a0a003,0x5a0036f20400a50,0x200a005a00200a0,0xa00400a5004005a0,0x3fdb1120094fdb05,0xf1b81f02f23081f2,0x25af104b33f34b33,0x781fe2f112f41f30,0x8f4b5afe2f94f23f,0x1f12f2dc002f74b7,0xf22212f02053df04,0x42402f0b0b42f43d,0x110029f04029994,0xf1391b53f1b51001,0x411934f511001b53,0x99cc510012e016f0,0xf1f1b34f5a000920,0x91b991b1b5a3e01b,0x40029f40209cc99,0x549040016f400049,0xcb5c0df55cb9a3df,0x8f0ccbb4f11568f5,0x1535b4fcb60f1e56,0x8b2e54b95595568f,0xb5eb50e8b403df7d,0xdf8b555df58b8b58,0x3e8b470]) (by decide +kernel)
def n25_d6_4 := decStates xRoots6 wBank 10 48 [0x14e4e70f8023f8cf,0x4e0c000b799a3400,0x2bc024ecaf061f32,0x60100e1d9d65d876,0x3b434250003b39,0x7387c1d95e020040,0xb0ece7008ac0ec,0x59ce010021d9ce01,0x6b0943b29c250083,0x49f15e010061d9,0x20009039c024fcaf,0x2053804009207380,0x288cd000a2274022,0x5f04ea095e01000,0x7400030ff3f00c7d,0x2864f844001fe6,0x45b2e80003c5b374,0xb65d0bc2d9740e,0xf1a4d5041442f81,0x1ae00018349ec000,0x6074692d82200069,0x6e080d25b0bc3496,0x400428f5005f52,0x62d1ba00806851e6,0x8f6041452f80003,0x4856311e6000183,0xde25cec001463d4,0x19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_4 : LevelN true n25_T 6 n25_d6_4 := n25_g6 (decHints n25_P 292 [0xb0cfa4b6c0df4b1b,0xe027b77b8c0df594,0xe54b95552e7b7771,0xf89f861dfe9f6cb2,0x67fcc13f102df618,0xb1cf6b0c6b6bf0f6,0x6b1b71b8b2dfd3f6,0xcf6cbb0f6b0f61cf,0x6b6cbb0f18f3c8c2,0xb1be9ff52df79f6b,0xb4b668cb0f63c6b1,0x5d0df6b6b13f63f4,0xf6b6bb6f0d0dfb0f,0x9fc0f63f6b6bbe2d,0xcbcb66cb4cf0ccb9,0xb7c4f85fc6f2e0df,0xb700aa1b1b503df1,0xc70e1b83f1b71b71,0x2df70e1b77603dfe,0xfe5f1b1b771b1b69,0x8f6ed2df6b6b3e0d,0x6fa005df952f1db2,0x8f3f91df00b9f00,0x50f0dfa5a000d5f0,0x99e7f992244995,0x55d6fa5003cf20a0,0xb33d91df36b3f0df,0x1b1e5337f0df36b1,0xdf956f1cc1b6b1b,0xb94445aa1e5d8f5f,0x544f8b5a555948b8,0x2f510b502ab015a5,0x2df452df09f0e8f4,0x1df612dfa12dfe2,0x62df672dfff0df90,0x65dfeb5df43f9bf9,0x1591e1598f465df6,0x9601df1155114]) (by decide +kernel)
def n25_d6_5 := decStates xRoots6 wBank 10 48 [0x20b4633d832378b7,0x319b8008c65b82,0x2f801048633d8120,0x64897c6f8fc091be,0xc913cc01244b701,0x5f01c019226f0020,0x492278e01f803380,0x11245f0964917425,0x23000e1370921f81,0x2819c171c2570,0x7140e6108502b818,0x4c0c002281cc0c07,0xb4403cc73060503,0x79a9c0988079826,0x413100f30c01310,0x808a8542016e0,0x20044039c04004,0x1002141cea40505f,0x283d8ed004283cc0,0x17c25a8e4f8020a0,0x506000104cd2f041,0x6209e600800209e,0x3704d004413cc010,0x60017a4f82400082,0x5702cc09000bd36,0x169ec0001e169aa0,0x90ac2d3cc00030]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_5 : LevelN true n25_T 6 n25_d6_5 := n25_g6 (decHints n25_P 309 [0x801df2af9701df5b,0xf006e76b1e02dc00,0xb6b5c0e6b801df76,0x1f4000a2f076f046,0x7f00b07f44904009,0xb26f726f07f80b00,0xdfcbf7779ba6f722,0x442e6f4472e6b070,0xf2048baa28b24449,0xf44217f44244511d,0x70715f03499444e4,0xa1e0a3fa2e0a7570,0x2705a1e0a3f205a0,0x7b007b0007b1b570,0x951e095a1e05a005,0xb559955a7b55aec5,0xab1df8bfa4f24f98,0x5db1dfbb1dfa11df,0x5fc50cb81dffb1df,0xb04f5f92dfa2c2df,0xf1db1c7f00c7fa6c,0x2070a5fe6f9661d,0x7b007b757077b00,0x5f000b00502ab57b,0x757077b07000200a,0xdb03af57b07b007b,0x93f3bfc83df96bf1,0x191f40004bfc83df,0xf33c91df3351003e,0x21df337a1df1b342,0x1b1b1e033c21df33,0x2df1e22df1b221df,0xa62df7bf9721df71,0xa4f031df]) (by decide +kernel)
def n25_d6_6 := decStates xRoots6 wBank 10 48 [0xb4f6088000b4d7,0x6c0e800169ec0916,0x2d85e0b4b60742d2,0x45b020a496c0805a,0x2cb60610b29c1d7d,0x4996e0c9265b8248,0xb700013068f3000,0x181609834798260d,0x750641a2dc13068b,0x560d16e0000a0d1,0x2068f50000a068f5,0x2e070000d1ae002b,0x1a39c040001a3,0x479804000347383c,0x2c00069150240006,0x5b808000346a8080,0x40202c1a39c1c068,0x70040d14e020345b,0x67075f72b81052ca,0x299ce010025d9,0x329c250085339c02,0x16478002593e010a,0x12cb30604b2ac181,0x42593c008965987e,0x64962f81212cba04,0x4b17c0000a4b1f80,0x30]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_6 : LevelN true n25_T 6 n25_d6_6 := n25_g6 (decHints n25_P 312 [0xff72df382df9d2df,0xdf5153dfe13df038,0x5050aad0031df823,0xdf94440a55453dfa,0x3dfa505942244b53,0xa3000ebf205566,0x5a000a00fbf205a0,0x1e05a4e04b59000a,0x1df1bc1dfab6000a,0xf1882dfab6919f43,0xfb5f1531df96cfab,0x71dffb1df64fa31d,0xe31dff61df0af5b2,0x6dc0df451dfc31df,0xf958f4af1cc1df0b,0x62df648fc24df425,0x9251df24f4a51df8,0xfb24df1c34dfacf8,0x1d34df272df1f24d,0xf27f48f982df110f,0x862df16c139fa82d,0xf1655df6c272df6c,0x84f66637f96ce31d,0x4f984f24fb3f9b5f,0xfc53fc731bbb2df5,0x90f9c2df90f37ffc,0x5f27fa41df10f90f,0x49f90fb3f64f54f0,0xff3f1af90f90ff9f,0xfcb3c6bd2df90f90,0x6666ccbcb10f5e2d,0xa0a2cf551df051df,0x5a0a1e0d51df205,0x1df666c4f18f6cb0,0xc161df6c9f51df46,0x6666c0ecbb6f3c66,0x9061df361df261df,0xd0df561df261df9,0x61df1db017f9979f,0x228ba225a1e02997,0x119111e4f42448ba,0x18baa22449004400,0x1db9b0]) (by decide +kernel)
def n25_d6_7 := decStates xRoots6 wBank 10 48 [0x502c962dc02258af,0x5c0029a4e800a613,0x274007e09d109712,0x60001e099ba003f2,0x1c1904cfa120132e,0xe0000380a09a700,0x4133ac0e0000504d,0x7016038267980403,0xd0133740c04cb,0x2686846000266c8,0x3000134540400800,0x80180009a320201,0x4caf02cee04cf30,0x20996e1382657906,0x4cb70083004ce729,0x7380405826738d60,0x41604cb70080104c,0x18267584a0102673,0x730c00304cf30080,0x6099e605806099,0x3468120001336801,0x3a09974070060002,0x70133e80d04cba0,0x67796e011de57806,0x7caf0100017cdd02,0x2f96e058be5b8042,0x4de0040317cf3004,0x1e3a1aa070062f,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_7 : LevelN true n25_T 6 n25_d6_7 := n25_g6 (decHints n25_P 247 [0xb0033e0f3765b6cb,0x1b3961df1b7371b1,0x71b1b1e033e0f373,0xa0031b3a61df1b73,0x7000803df362df05,0xa75700fa2dfa2e0,0xa1e022903df325a0,0xa1df003a22a7372,0xb1dfbb1df0371df3,0xd1df5c1df4b61dfa,0xdf16ccf60006bcf3,0x3f42df1e01db071,0xdf0171df0a1e0700,0xf5a1e0a7571e0471,0xf373fc71b71b9b2d,0xb24f5b701d2df764,0xb624f15b6fd2df1d,0x4f63cb5f6cbabf65,0xdff51df6b6cb8c62,0xb1e0700771077ce2,0x7b7b0707b7570207,0xe05a0a1e07e23df5,0x31b0e53df5a020a1,0x4b1b771df871df07,0xb0b871df83771df,0x971df971dfd54df0,0x1df3731b3e91df73,0x1b71b1b1e533e7]) (by decide +kernel)
def n25_d6_8 := decStates xRoots6 wBank 10 48 [0x1d0d70000c1d0f6,0x465b83a3a16c1100,0x642a2dce31dc003,0x21516e0000a151ea,0x28b3000070a8f301,0x151aeb90545b80e1,0x4020002a39c0e000,0x546a8060005479,0x2a2dc1c0a8b70100,0x54738121516e018,0x23cc020a8a700801,0x1a01854598020185,0x30643b80003c643,0x57044000c867800,0x700001c0f3741d19,0xa81e6e8006c01e6,0x4d70005603cdd000,0x800079ba0080007,0xf374030000f3747,0x2c20001e6e812000,0x3cdd02c0003cdd,0x1e6e8000793a0080,0x80003ccd208000,0x79aa05800079aa,0x10010000f4540100,0x793e1b800079aa0,0x40f27c7103c9f128,0x40791e04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_8 : LevelN true n25_T 6 n25_d6_8 := n25_g6 (decHints n25_P 342 [0x1df9c71dfa12dfdb,0xb555a71df282dfb7,0xb50c181df5b56b56,0xdf0cc81df450caba,0x81df481df8b8b381,0x81df381df0c150c5,0xb50c681df864df4,0x8b8b550c550c550b,0xcb50ce81df581df5,0xf0cf81df1981df0c,0xcd81dfe81df274d,0x5580df55fc5a81df,0x55881df55a81df55,0x5281df580df981df,0x150bf81df580df1e,0x58b8b781df0cab5b,0x1dfd81df8ccb6655,0xc1e50c0c3e50b68,0x71e1b72e1b8b8b0c,0xb71ea1b1b391df1b,0xdf9cc52f1b091df1,0x2df00aea191df291,0xf37691df31a1df60,0x371b1b552df733e0,0xf37331b3a91df1b7,0x32a1df0552dfa03d,0xa1df00b03dfb91df,0xf0c03df7baa1df5b,0xf772df7d03df8a1d,0x30d62dff03df9a1d,0x13df35a1df791df3,0x3555313df3213df0,0x371b1b1e033e0f37,0xa613df31b342f1b7,0x9b736a1dfaa0b2df,0x62df71b1b77713df,0xf4a1df1b1b7771bb,0x813df9b76b6b221d,0x73376bc62df73377,0x1df6b6b49f5a1df7,0x61df913df762df2b,0xdf8a1df000a91df9,0x1c2df55e62df0b91,0x1df691df9a1df83f,0x91df4a1df281df5a,0xa13dff5f6a1df330,0x1df5fa1df0ec2df3,0x1b1bb13df1b6baea,0xe1bac2df1b6baa33,0xdfd5f1b1b6b1b6b1,0x1dfca1df0331b6a1,0x5ba1df8891df30da,0x1baa1df1b771b1b7,0x1b6b]) (by decide +kernel)
def n25_d6_9 := decStates xRoots6 wBank 10 48 [0x70040f25c0b03c97,0x83881e6e8020796,0x3ccd0100903cdd0,0x202016079aa02004,0x500f278040040f35,0x793c0002a079b80,0x9d0101503cdc054,0x58903fbf43e8005c,0x7b2d8481ec09120b,0x3fa4e83afe15c0eb,0x12a0b3064a82f800,0x66598022b9507900,0x407014194c8015,0x60ca643500e0c9f4,0x70651c0040001,0x7704e03832770080,0x407064f600807064,0x49ec1d00e0c9ec35,0x101c193d80b01c1,0x327d0ce038327d0,0x600407064f202407,0x23b0327b0180c97,0x194549a064b70,0x25b8600c96e02002,0x1c270041939d0006,0x8325b804008327,0x414064f6058192dd,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_9 : LevelN true n25_T 6 n25_d6_9 := n25_g6 (decHints n25_P 327 [0x1b39fba1df377337,0xa1df42f033b1df1b,0xbc13df57b50030d,0x1df300b1df042f01,0x71ba1b775fa1df99,0x1b71b6b1bea1df1b,0x1bf9ffa1df373537,0xb1df34b1df371b,0xdf82335a5003042f,0x7c03df72e31b31b1,0xb1b37013df3a03df,0x21df2b1df1e71b76,0x1dfe0f371e36b6b3,0x1dfe0f373331b33b,0x3e0f36b1df31b34b,0xb1df73331b1b1e03,0xb35b1df1b9b39b37,0xb5bd61df2b5a0031,0xbe61dfa4fdb1df0a,0x743feb1df78b1df9,0xb1dfcb1dfc61df9b,0x5a0a0a5a006b6b9,0xa75707a00030700,0x50302c1df85a0a0,0xdf30050305a00220,0x5a00500357b002c1,0x6c1df33b6d1df548,0x635f381dfdcf380b,0xdf3502df57f4c1df,0x52f7c1df032df4c1,0xbdb6169fdb35f3b,0x11dcf0c69f611dcf,0x67c1df3c1df69f88,0x5b9032df1db1e633,0xc3c1df0c462df5b6,0x1df662dfa3c2df5f,0xafd2df55bec1df4c,0xc1dfaecf55b5c1df,0x1dffb462df2e2df6,0xf535f3b562dfcb7c,0x93e2df0c69f92e2d,0xf3abf2df8b62fdcf,0x6a4d]) (by decide +kernel)
def n25_d6_10 := decStates xRoots6 wBank 10 48 [0x13700e0040006516,0x6c578325f0720003,0x44193d801070193,0x68617c00bfc5b802,0x30aa3f001430b730,0x191ac5e154770000,0x4054b00100007015,0xe02a680100003,0xb00007015340e80,0x270008000380a9a0,0x7015300240001c05,0x4e0380a770020000,0x14fc00807014ee0,0x2000ec02a6800018,0x53749a014b700,0x8420000a8a8440,0x53d41800005334,0x9840000a8a86000,0x7500801000054940,0x21a029ea0b000029,0x53cc01184053d401,0x2ba00a798024b80,0x14e716001014e70,0x613802029ceba802,0x40539c170040539,0x738040080a738c00,0x1014e706001014,0x2a2c00828029ec34,0x14fc038010000,0x20e00002a68578,0x5370010440001534,0x240000a6e1880000,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_10 : LevelN true n25_T 6 n25_d6_10 := n25_g6 (decHints n25_P 217 [0x77933df33ec1df08,0x371b737e0f371b73,0x331b3dc1df3ec1df,0xf4df408552ab0c1b,0xb699b50df8105df7,0xf9d003b7d1df5430,0x65d1dffd604d1d,0x644330b0b5d1df30,0x1df481df5d1df006,0x1df1b6655660064d,0x205df47d1df1b6d,0xcd1df032d1df3556,0x76b0027008d1df80,0xdf1b1b775c6b0077,0xdf226b6bb60df8d1,0x1dffd1df53bcf3d1,0x1df4d1df575df69d,0xfcf5d1df675df40e,0x6d1df5591e00b50b,0x58d1df07d1df5590,0x36030003ab9d1df,0xb5c55c05c0300303,0xb07b1e07af7b2e07,0x37776b371e02dc57,0xbdccd1df0077dc73,0xdc6b5c0e6]) (by decide +kernel)
def n25_d6_11 := decStates xRoots6 wBank 10 48 [0x54300e024000151c,0x2a28070040000,0x400015340380b0,0x70020000a8a01c,0x14f603801148054d,0x938029ec0081a0,0x53d801070053d8,0x295c3d00a5700209,0x76038be014ee2f80,0x2029ec073fe029,0x7080be0002027ca6,0x404f044000406f0a,0x80be000202f8000,0x4261865b0403f044,0x7c01800b6004c32d,0x77000bb13a002a44,0x3401cdc0086501c,0x39ec00868039e400,0x1220073d83a2200,0xe798024400e790,0x20040001d230c000,0xe8682c0000e7980,0x745404008000,0x480003a3202016,0x1c040040001d1101,0x580e738041d00e7,0x4e70080101ce7008,0x1012039d61280403,0x738c3e008073ac0,0x2e0080e718b0008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_11 : LevelN true n25_T 6 n25_d6_11 := n25_g6 (decHints n25_P 369 [0x1b1b66036fcf5c38,0x5c60e1df1b1b6667,0x676633661b666b9d,0x31e6fd5c48ffcf33,0xdf581dffcf300b0b,0x66556600663360e1,0xd1df004abab04ab6,0x7b0009b1b9b0009c,0x7af5c05c5c00095,0x5c005c5c05c57b1e,0xd1dfee1df0fd1df0,0x1df84e1df5650df2,0x1df81d1df9e3dfbe,0x71df8af882e1df9e,0x3e1df191df7e1dfa,0x1df06ffe1dfd83df,0x1dfd8fde1df38fce,0xf82b884b1f1df83f,0xf82f1dfd0f84f1d,0xb82e084b85f1df8d,0x7bff3df052e03057,0xdf0d0f57b5000305,0x2dfa3e0715f307f1,0x5a0a00a75707001b,0x9af45faf1df842df,0xdf030a2e0252df03,0xabf1df5cf1df0df1,0x115a0a00ef1df50,0x5a00ef1df201e0b5,0xb68334848413484,0xf5c1df0c4b4b880b,0xaccf517b4df3d1d,0x9f8b4df4d1df35f6,0xcf4ff1df3b681dfd,0x9d9f59b4df5d1dfd,0x1df1b71bab2dfaaf,0x37062dffcff1dfbf,0xfdf1df37aafcf1df,0x4c1df3005030aa,0xff1df5aafef1df03,0xb66a0055a0691dfa,0xf6bbaf6d9f162dfc,0xf13f9af262dfcbe9,0x2df645fd9f6402d,0x905902290050904,0x590229005]) (by decide +kernel)
def n25_d6_12 := decStates xRoots6 wBank 10 48 [0x101ce31800101ce3,0x6400828039e40100,0x438073c8010f4073,0x6039f84a00e5f002,0x480107c073c80007,0x39e4008060000e9,0x40200c073b801034,0x101857808000186e,0xc2f80040c0c3d80,0x1f804856061f4158,0x280c4e0000280c,0x7c12000061f80480,0x3800030de0000c2,0x61bc02000061bc,0x58020000c3b90400,0x187b20a000187,0xf600400030f602c,0x3800061ec0b00006,0x5c010090000c4703,0xa40617c02000061,0x20240c3b81c030be,0x80617c010185f00,0x282c3f002030ae0,0x770020505879000,0x2c000b0f6008000b,0x161e400800161ec0,0x350c82c33801084,0x28585f06a1905877,0x170b0ae54c2c2b87,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_12 : LevelN true n25_T 6 n25_d6_12 := n25_g6 (decHints n25_P 337 [0xf5958b558b91e595,0xaf1df67d1df1e6ba,0x81c6f402dfbb4df6,0xb8ba220b0b683212,0x54000b0b1e0400b0,0x4550b0b551e40b0b,0xfdb104702df2b2b5,0xb00b40b802df902d,0x702df11040412e00,0x10802df90113f3df,0xbaf511702df02045,0x1e0ce4df0802df3b,0x2110404400b040b,0x4dfbaf902df65422,0x2df422df075fcde,0xfb12df1f22df6cbc,0x4d02df9e02df812d,0xdf9132df1dbd61df,0x2df8b1dfe61dff02,0x5df8f4df1fe3df01,0x12df0f3df112df60,0xf9f4df9d22df1db2,0xf857f952f1db605d,0x22df9891df5c422d,0x432df912df522df7,0x81df4622df9c71df,0x2df1822df9332df0,0x11f02df922dfcc43,0x112df9532df781df,0x12df65f4dfa22df,0x12df9632df781df1,0x732df6f4dfb22df2,0xdfc22dfdf4df9db9,0xdfb22df022df3912,0xf822dfcd122dfff0,0x22dfd1fb02dfd02d,0x291df622dfb71df9,0xfa22df991df791df,0xdfc22dfcdf12df7b,0x69b2b22f522df5f0,0xf001df632dfd22df,0xf1db56f732df115d,0x32dfe02df332df57,0xdf73f832df721df5,0x932dfa32df18f3,0xdf0001011af3df04,0xaf11b91bcaf51204,0xe09c32df511031bc,0x51110012e091f041,0x9cc999cc991b1b99,0x991b1b1932df99cc,0x7b000a32df9b50df,5]) (by decide +kernel)
def n25_d6_13 := decStates xRoots6 wBank 10 48 [0x60602c2b8020b0ae,0x160015a8a86a1615,0x4580202cad39c040,0x569ec070160015a,0x1c01220763d80b07,0xec99004008ec7,0x4e726d7729c0100c,0x387c3295e3000300,0x25194a700801194e,0x1e1dc01078578,0x42b83e0083c3b802,0x3a12804aa1ce0107,0x3433409000343,0x6a816000686a804,0x70000d0dc004000d,0x3c1e411001011bc0,0x401044883d8010d9,0x18a6b8040018a67,0x13d802554af02c0,0x12001028e02c001,0x333802024813b804,0x5c1a9665706a1916,0x283d3743e009563,0x2678020507a79800,0x2c000f4d7008000f,0x1e93e008001e9ae0,0x10e35c170f4af5e4,0x116e012ae5780200,0x271a8af000e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_13 : LevelN true n25_T 6 n25_d6_13 := n25_g6 (decHints n25_P 291 [0xe01bd32df1bc32df,0xf999cc991b1b57b1,0xf66185be32dfe32d,0xf32df5158b54f32d,0xa8b8b991e54ca53b,0xb042df645f95999a,0x42dfaf1dfb52dfc,0xb1e6652df6b6666b,0xdf042df66b9af666,0xd71dfa42df6cb061,0xa3df642df6542df9,0xa25df9c0dfd42dfa,0xf442df942df6c0df,0xdfc42df821dfb42d,0x1df377e42df66cd0,0x1b3152dfc02df3df,0xdf1b1b771b1b770e,0x52df0e1b71b6bbf1,0x1b33773331b6b1b0,0x1b73331bcf1df337,0xf3001b1b05f152df,0x352df1b35500961d,0xf31b55ef1df03303,0x1b052df881df152d,0xb7373330331b1b33,0x31b3352df1b1b001,0xb007b05030033d0f,0x652df66cb31b4657,0x2df9a52df0c452df,0x3952df752df57f95,0x2df1b4b52f3852df,0xc991b1b994b1b6a5,0xc991b1b999ec9995,0x2df1b4b842df999e,0x2df3003df4b1b6c5,0x2df3303dfd52dfe5,0x203df1b4b103dfd5,0x5e52dfd52df00038,0x4b82dfab6f52df05,0x62df9162df071df,0x6ecf]) (by decide +kernel)
def n25_d6_14 := decStates xRoots6 wBank 10 48 [0x71ac6a2dc021a8af,0x8000f66e8163516,0xc07b2dc021ecaf0,0x6008f65b8163d96e,0x48b7268770009a2d,0xa93a001ae4e802b,0x4b7008010ace7000,0x1802018567982c15,0x90acf3004090acf,0x146e8002b13a0b0,0x504800028dd08800,0x524a0c0000519,0x5800028f5008010,0x4988020180005262,0xa4c4010240002,0x1002051ce0b0120,0xcd05c0100c0a48c,0x28640519a0b86405,0xa3b4020240a3b43,0x1660c2b255804130,0x7008000d8cf0057a,0x1b1b6058001b1a,0x3cc010003634c090,0x23906c798020006c,0x2c362dc020d8af00,0x1b176008061b1e60,0x4362cc180d8ab024,0x24a16e1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_14 : LevelN true n25_T 6 n25_d6_14 := n25_g6 (decHints n25_P 314 [0xaf65b431df65b6cb,0xb0830c04b1b0704,0xab50c50c562df55b,0x3733e0f735550cab,0xb1b003031b502df3,0x331b3662df1b7371,0x2df3d03df3739b37,0x1b00301b31b2e360,0xb3762df1b9b39b1b,0x353df98c6253df31,0xb77f94e2dffb1df4,0xf653df3bde2df0c0,0xdf753dfdb1dff02d,0x2df0c1dfeb1df012,0xf0d62df0a2e03039,0x2df50ab62df5c62d,0x1df233df5a0a00e6,0x2df0e82dfc11df3e,0xdf875df30433dff6,0xa3e0700633df0492,0x5a0a00a75707000d,0x965df67f55fd06df,0xdf1e06dfa0fd85df,0xfe85dfa65dff34,0xdf28075df12f06df,0x8b304df112df016,0xf404df212df116df,0xb6953df00f8b044d,0x2e03b1b9a53df991,0xb975aa7570090007,0xb96b999799779791,0x7b44df9b7504df9,0x22e0355172dfa53e,0x372df1b1b5a00502,0x3472df0472df33,0x2df5472df0250003,0x70df57b7b0057b37,0xdf6cb020a572df5d,0x70df0d70df15b572,0x2df05a1e05a2e0d,0xfb1e2df50b0b7]) (by decide +kernel)
def n25_d6_15 := decStates xRoots6 wBank 10 48 [0x12c0b700403250f3,0x3e988020003e7a80,0xc1f3b40100c000,0x24296e0103e56804,0x14b300403214f300,0x79804009e0738024,0x40016525004033c0,0x806000b29880400,0x5948c020045939c0,0x6bd9e630002018,0x1810e7006032dc01,0x4f9520013a3400,0x3d422090003754f0,0x4120007a80212000,0x9f54022000d705,0x6b80411000678440,0x422000d713022000,0x1ae55844001ae05,0x370880035c010880,0x40c001af028004f8,0x9f81c0027c01,0x6b8047200067c1,0x6003000cf004120,0x20019e0c0120019e,0x8f3940027c3502,0x679ca0100067ad60,0x4be0008f13418000,0x386a0011e1700047,0x84c000e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_15 : LevelN true n25_T 6 n25_d6_15 := n25_g6 (decHints n25_P 306 [0xf702df106df0b77f,0x3bee2df0c0bd13d,0x21f13df802df20b0,0xff06dff6f872df11,0x81023df802df123d,0xb902df81f972df11,0xdf9b7723f7972df1,0xdf872df779b6b902,0xb0b000b1e6b860,0x55300300330723df,0x331b3553623df31b,0xc0bc53df98c1b1b,0x4a5dfcbcb3bfe2df,0x998175df18b316df,0xab550b3b1b9d53df,0xd1dffc1df33359,0x1ba72df3b72df1e,0xb37cf1b1b3c72df0,0x14e1df08cfd0f31,0x5df3955f8b1f82df,0x65df396d2df8b296,0xad2df5e1dfe85dfb,0xb7e1df0d0f182df0,0xe1df38af058e1df1,0xf62df05ce1df85b,0xfb9f092df3de1df5,0x9a3df056f1df0d0,0x82df1b1b0d0f0d0f,0x3df0b23dfcd1df04,0x2df5cc82df070029,0x2df1b5682df07741,0x2df1b782df1b7751,0x1b57027003b2df14,0x42df57b007b0007b,0x15df5c1b3b2df7b2,0xc7af05c005c5c07e,0x7b1b55c020005,0x7021b001b57b007b,0x7b0a05051e07b75,0xb1b71b71b1b57b00,0x1b582df71b1b77b7,0x4b94bcb1b6b]) (by decide +kernel)
def n25_d6_16 := decStates xRoots6 wBank 10 48 [0xd7008ac000e7,0x4e01060001ce0706,0x2c0039c020e8003,0x63830058006383c,0x1801000d70603f00,0x1ae3a802001ae5,0x4830040039e09004,0x8007384e0080073,0x6705c01000e71080,0x2001ce84002001,0x7038020040041c60,0x63808010020020,0x1a001000c7060010,0x4001ae0702c001ae,0x1c020580039c0405,0x27004001ce0f0005,0x3cc730600031c,0x1860018007980225,0x3cc02004030012,0x22110006e82c018,0x40009d29022000dd,0x6e808578006eaf,0x85c000cd0245c0,0x1aa058b8001aa,0x5423070003740117,0x19a020020e0008,0xb3b80045418044,0x1ba08046001ba02,0x908c003740308c0,0x6680411800668,0x2c23000d50b823]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_16 : LevelN true n25_T 6 n25_d6_16 := n25_g6 (decHints n25_P 456 [0x3dfbcf8b2dfa8ccb,0xfcb9b2dfa8ccb0e2,0xdf661ab2df3b181d,0xdf71b7557775cbb2,0x6bc9f682df76b393,0x7b0007b75702706b,0xf23dffd1df57b00,0x2dffb6b81df10505,0xffb6c81df3e2df2c,0x590fb654e2df3c2d,0xba9595fb65cb00a9,0x2df033df0e1df558,0x2df8d1df0aa1df4c,0x582df5682df020c8,0xf557b507b005007b,0x5cb58b5d82df9d1d,0x1f558c0df2e57bcb,0xf7c2df133dffcf5a,0x2df48c2df98cba1d,0x25fd65dfcc1df4bd,0xf50fddeb4df982df,0x66c69271df11862d,0x83dff73dffb96f7f,0xae0df6c193dfacf1,0xd9c2dfe65dfa82df,0x6cb8f455dff73dfd,0xbbc2dfcb8c9ec3df,0xb7b6baa7bec6b7bc,0x57bdc2df7b5aa6b6,0xae2df8b1557b7b55,0xdf216df0ce53df29,0x2df0cce2df0c1e23,0x3df416df6f53df1d,0xf97f3bd81df87f03,0xc133df516df4063d,0xdf0ee1dfa7f987f0,0x3092df03b2dffe1,0x2e0a75707070015f,0x57f5a0a1e04b2dfa,0xe12df3075fc252df,0x1b71b1b5292df077,0x2df71b1b77b7b1b7,0xb75537331b6b1b19,0x1bd4f292df1b3371,0x92df0a61df03301b,0x7b005007b192df52,0xea2df733df57b50,0x352df833df592df,0x5c04b000777961df,0xf57b007b0007b1b5,0x2a2df34a2df03010,0x992df6a2df3b7f1b,0x11df0f12df3b33df,0xdf921dfdafca2dfc,0x7143df71a2df5892,0x6b70d71b1baa0d4e,0x6b0d792df777b2df,0x243df02a2df00d0e,0x7570707700a3f01b,0xd500eb2df51e0a,0x3df73a2df5a0a00a,0xd777330d7553e734,0xf892df0d0dcb2df0,0x1e0d1a]) (by decide +kernel)
def n25_d6_17 := decStates xRoots6 wBank 10 48 [0x3000d51dc23000d5,0x3a04846001b20084,0x2746e0009d43c002,0x2020e2001ba6c800,0x54003740419c0037,0x13a4a8004e8064,0x404008030010d040,0x22a02016018008a,0x66000dd0100100c0,0x6e8cc0013a048,0x513444000dd02444,0x80019a010880019,0x3540b11000354181,0x2220006a87e22000,0x10d0e409000dd00,0x48008a808010120,0x1024004540402c,0x68080b0120022a02,0x390009d010f1000d,0x6680841800669,0x501042000cd01027,0x2e0019a0202e0019,0x103e008004357d0,0x40011a1c8040019a,0xd50102e000cd0b,0x2060001aa0214a0,0x354041ac00354,0x2808448006a8081d,0xb000d501033000d,0x8010160020a1c8,0x4bf000d5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_17 : LevelN true n25_T 6 n25_d6_17 := n25_g6 (decHints n25_P 736 [0x70700443df04a2df,0xeb2dfa05000a7570,0x3df05a2df5a0a1e0,0x7a2df0992df0054,0xa792df5892df0daf,0x50005c2dfa035000,0x7b43df70d2df5a0a,0x2e700022df752df7,0x6b5bfb92df1e795f,0x7272022743df281e,0x38ba2a222a00a78b,0x30015f03dc1df,0x92df0e92df0ba2df,0xb2dfa2e0ac92df5d,0x3df79b5a0a352e06,0x92df001e7301e7a4,0xdf06b6b70e6bdbff,0xfc7933df57f07ec2,0x370fc2df0b7f075,0x732e731b0015f730,0x332e1b30a2df001b,0x50003b7f073733df,0x1df0d2dfa31b3533,0xa2df571dfea2df17,0x5a2df001b1a2df33,0x71df7843df32e1b3,0x1df7943df1b797f7,0xf3992df0037a7f87,0x122df852df00a2d,0xfbbf8a2dfda2df07,0x2df001e71e07ea2d,0xb2df6b777b21df7a,0x77222df36b6b777,0x1b07d15df35aa2df,0x1b0d7b7b1b71b71b,0x701b6b71b1b9a2df,0x57b7b2e07b1b5702,0x2df332f1b7553733,0x2700e1b3b41dfaa,0x357b7b2e07b753,0x7b9a2df5aa2df023,0x43df57b7b0055000,0xc2dfe92df422df3d,0x7622df1b0ba2df57,0x922df31b71b8c2df,0x5a22df3375fc754f,0x52df07a2df5fcdaf,0x5b92df54f5b22df9,0xb1b0757f80f8a2df,0x1c2df301b6b1b6b1,0xf1b1b001b0b2df1b,0x1b7779b70e1bac2d,0xb92f790f2c2df77a,0xb7a1b1b71b1b70e6,0xb1b6b1b71b3c2df1,0x5a2e07a1b577071,0x5a2e07a4b571b0a,0x2e27ba4b8b6b6b2a,0x2a8b8b1b5dfa8b00,0xbbc2df6ba542df1b,0xb843df71b1b7d3f1,0xbaa1b9b1b1b6b1b1,0xbc92df1b4c2df1b9,0x592df1bec1b1bec1,0xb1b501b6a2df071b,0xa2df0a1b5b2dfa51,0xd50dcb2df0d507c,0x591dfa77b2df6ba,0xd5a0a00d505c2df5,0x1b001ba0d5cc2df0,0xa50055a4e07a757,0xffc77b2f75379ba0,0x2df0eb2ffce3f710,0xb2df5fcf42df001d,0xa0055a2e00a1dfa9,0x531dffc371b75333,0xdf5fc301b31b1b37,0x55a2e01a1dfaab2,0xa05a2e07a75370a0,0x73a05a2e07a75830,0x5533e32df33943df,0xf27f7c2df39b1b9b,0xb79b1b31b1b3d92d,0x1f7b3f8c2df771e1,0xdf52d2df7ac1bac2,0xddb2df5fc5fc5fb2,0x56c2df0d50055000,0x50d5]) (by decide +kernel)
def n25_d6_18 := decStates xRoots6 wBank 10 48 [0x1000d501077000d5,0xa1c802001aa8380,0xd501002004004,0x128040020a0202c,0x4404024030011901,0x515a02002018008,0xb700403434f305e,0x18020190c7980243,0x17184ad00403184f,0x4162916ebf220568,0x705c522b60c148bd,0x12121da27802121c,0x90ad358242b4020,0x1215a010485682e,0x10e513cf2090e506,0x3f89e121ca278021,0x22b8ed05cae2b5,0x1044578045715a1f,0x2b088b702c222dc0,0x45795e008445b9,0x70041d2dc01600b3,0x2e0081a738300695,0x4722dd811c8b70,0x600ac85b80239166,0x60d2dc600049c39,0x180385bc1c0e16e0,0x20041c39c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_18 : LevelN true n25_T 6 n25_d6_18 := n25_g6 (decHints n25_P 379 [0x55a2e07a75fc30,0xc2df08b5fc3003a,0xf37b057b0500507b,0xf0300e43df03ec1d,0x5b1dfa4c2df57c2d,0xdf97fa0055a00500,0x2df052df4c2dfff1,0xdf4a1dfaa981df8c,0xf11f792df1b1bea1,0xc60fdb2df4cfbc2d,0xdffcfcaafa7fe5fa,0xf8c2df55152df7c2,0xc10ffa1df5a1dfb2,0xfcb2ffc80f892dff,0x6bec6becb2fb2ffc,0xbc2df1cf0e6b2e1b,0xac1b1b70f6b161df,0x737d43df6b1bac1b,0x31b55003833dfa7f,0x81dfa7f30e43df03,0xdf5539a1df1b97fa,0xb332d2df1b1b3fc2,0xb5a28ba2202a7b1,0xf43df053df0b00c5,0x9997995a000200b0,0x24d4df96b1e94b4b,0xbfbbe3df98ba2202,0x4b74b6d2dfd22df4,0x9796b1e94b4b9997,0xf994b79a00990299,0x7a7974b6b4b74b55,0xcc799774e9a00990,0x65df99ae3df1e96b,0x99ea3df2e9083df9,0xb99cc0e6b2e96b7d,0x90299974b4b99cc6,0x8d2dfa642df4b9a9,0xb7d2df994b74b74b,0x6cb4b1f1df64b6b4,0xf1df8ab5b83f1df6,0x5b0215f1df0bab84,0x51e031b6cb4b52f5,0x3df492df0b077f5a,0x1b551e00b00390a5,0xc53df1b1b5533223,0x3dfe53df0b0d53df,0xf5]) (by decide +kernel)
def n25_d6_19 := decStates xRoots6 wBank 10 48 [0x20041139c16070b7,0x4e57804059dc7380,0x29c02004a739c3e2,0x738047215e1294e,0x40308cf3094024f,0x109457804af95e0,0x40219caf09c672bc,0x78024a96e0141e57,0x371dc102dc2e040a,0x15e2100657802081,0x339c2e00caf39803,0x400806738040580,0x24af0940200ce70,0x6049ce210125784e,0x1c020040939c0202,0x1012738040b0127,0xe70080b098e7094,0x2804131ce0100213,0x2f8406f008f12bc2,0x2b8379ac37c22139,0x73986f84c6f8486f,0x5f0a004579ca0115,0x5746f5f86f854022,0x7c2e95f0b0de]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_19 : LevelN true n25_T 6 n25_d6_19 := n25_g6 (decHints n25_P 226 [0x63df6c163df063df,0x463dfcd2df861df2,0x63df6beccd2df8c6,0x66c6b8c6b666b6b5,0xdf6cb261dfcd2df6,0xeaf5d0df6c63cdd2,0xdf3b0f2df992df0b,0xf032df1bae2df9e2,0x842df6cb52f62e2d,0xa2df0b0a2df006cb,0xb5a2df0eaf4a2df2,0x6a2dfee2dfde2df0,0xf787fb93df70f2df,0xfc93df872dfbaf33,0xdf6b863df5afc55d,0x99f6b3f2df63fd93,0x2df4b032df678f6b,0x2df2132df9b1b63e,0xcb84f7432df6054e,0xdf6cb55f532df676,0x2df632dfa52df9b5,0x32df6ab5df684f6d,0x6cb8c6461df6b6b8,0xc32df653f7caf66b,0xf6d32df634f9b5df,0x1b1b4b52ff1f6bc0,0xe2df742df65a004b,0x2df2096b994b4b66,0x94b4b5a005a1e01b,0x6b270df1e2df96b9,0x7b6cba4b342df66b,0xf7b1b6cba4b842df,0x4b994b1b1b4b842d,0xe04b2df2096b994b,0x5a00220009b005a1,0x67e2dfb63df]) (by decide +kernel)
def n25_d6_20 := decStates xRoots6 wBank 10 48 [0x71c02e2bced0608f,0x22538310b94e5b8d,0x130a705c4c29c174,0x70c14e0c09853804,0x8a529c022b0a705,0x1060538049e94e0,0x4172d0a7160b429c,0x38043594e138d653,0x2705c3a29c580e8a,0x14e0bc32538041d1,0x129c42224a700a1a,0x66538044494e0b91,0xcca71603329cc60,0x1994e0106653884,0x1c0b29c1886ca706,0xb816538840594e1,0x4f229c3e0080b39c,0xc38738f46394e27,0x7729c02874a70080,0x2539ba0096e170,0x4a78780129cc6,0x4e0094eba802538b,0x5c0139c42004a70,0x182]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_20 : LevelN true n25_T 6 n25_d6_20 := n25_g6 (decHints n25_P 285 [0xdf5b2df5a1e02022,0xdf20220001b008e2,0x2592e04b5a1e06b2,0xbcb665a00025a000,0xa9922a7b592e04b4,0xccb66102dfbe2df5,0xccb996bec666ccb8,0xfce2df996689f6b6,0x25a00028ccb66cc,0xcb6619f2e2df5a00,0x90002590002666cf,0xcb5a99aa96fcb665,0xa00025a0066931df,0x5a00025a00021e65,0x55a1e04bcb665a00,0x58f3e2df5a99a7b5,0x6b3c251df4e2df66,0xa42df696b99778b7,0xf0f76cb551df67f7,0x9b0096b99779797,0xe6cb8c5a00022200,0x3df5a1e0eb2df201,0x85a500208fb2dfc6,0x95002095a5552555,0x2df1e6595558b595,0xf5a500de2dfa9f6e,0x9d63d]) (by decide +kernel)
def n25_d6_21 := decStates xRoots6 wBank 10 48 [0x51800139d08004a7,0x2738ba0100273ac,0x1002004e70f8020,0x63d0025389e0094e,0x1c2e004a75980129,0x338040b14e6e0025,0x2729e1f160a7078,0x700473c402114ea1,0x271383e008e70943,0x14ebf89e5389c011,0x529c9b304a78847a,0x3c539b61714e128b,0x254f305c4a2ac735,0x601012019d600806,0x7c033cc3e008033a,0x7182e00806718025,0x100ce31800100c,0x395c01000739d801,0x482d817320ae008e,0x4445b0026416c199,0x50f688c142f801,0x78108000a1b80080,0x143f009000143,0x7a004000287604c,0x400050f402c0005,0xa1e4008220a1ec0,0x125c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_21 : LevelN true n25_T 6 n25_d6_21 := n25_g6 (decHints n25_P 513 [0xe63df5cb555fe2df,0x42df67e2dff63df9,0x5df6cb85fa7d2dfb,0xdf965df1e9ac7bbb,0x900fa3df999083,0x3df5955595002290,0x5558b558b9595507,0x5c2df2000f2df59,0xf8b1e51f2df5a500,0x58b5380df1e56c2d,0xcbcb6c1ecbd9f87f,0x15e41e11e4cbcb8c,0xf50f5e2df6c1e91e,0xa55a8d1e95e1183d,0x6b1e68b8b559955a,0x1e6e51df6e2df28f,0xf68b8b55aa1e5aec,0x8c561df67f6bc42d,0x2dfc52dff0f6b6cb,0x61dfba3df8d2dfd4,0xcfcb5df685fb0f5,0xf7e2df402df3f2df,0xdfcbcb99cbcb042d,0x99cb8ccb6cb0fcd2,0x6b994d6b6b7dcbcb,0x7b4b4b1e9cc0e6b9,0xaa55aaa8daaa8d7b,0xdf6b6b8b8b559955,0x6bb50df8daa8db50,0xb9955283df7d556b,0x66863df6b68b8b5e,0xfec666b6e42df66b,0xf1e6361df7e2dfe9,0xacc2dfa7b55a8e2d,0x556b58b8b55aa55a,0x3f3e5dc2df6b556b,0xbeaf9a908b1e5c,0xb63df87f767fc2df,0xbc63df3f2df6b66b,0x1e03b1f2df2d2df0,0xf075df929d63df55,0x63df3e51b955383d,0x3df175df1b998b9e,0xaf66163df1b95548,0x6df6f63dff32df6b,0xf66e93df972df654,0xe0df3f2dfe2fd55d,0x2df4b7aa4b74b4b2,0x4b74b4b6b4b74b4f,0x4b6b4b5f2df4b4ba,0x2085a00025a0002,0x2f235a5552585a50,0xf289cf2acf2df8b6,0x2a78b7272722743d,0xf88ba2a1e26afa2e,0xf8278b8f2df7ac4d,0x7aa4b74b4b27ac4d,0x4b6b4b74b7f2df4b,0xdf874b78b8b8874b,0x84b84b4b87f4f8f2,0xa7f2df8b8f2df822,0x228b8ba228b229cf,0x8ba8b1e284a]) (by decide +kernel)
def n25_d6_22 := decStates xRoots6 wBank 10 48 [0x619c142f8e8050be,0x280a1bc018a80a1b,0x50f615014278c01,0x4009800a1ec00806,0x78ec050be0c81427,0x84c0a1ec048285,0x17050ae09c142b8,0x30300a15c0102857,0x361ac142d8c9050b,0x16c1d0285b4480a1,0x42d80b050b60cc14,0x28793040a16c1f82,0x403050f20044a0,0x1e9bc009800a1e4,0x78110003d3701c00,0x6f02eb015c0687a5,0x1c1ecbe038001ec,0x60000a9380002a4f,0x5c0547e01000054d,0x1a0526409000051,0x60c80d028dc00403,0x24581ec070064a1b,0x1f472251f8010,0x4070000f9b807006,0x341f4c8010341f3d,0x18220fa64008060,0x380107cf6004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_22 : LevelN true n25_T 6 n25_d6_22 := n25_g6 (decHints n25_P 392 [0xef2df362f3df2df2,0x9f2df84b272ff2df,0xdf29f2df0080e4b8,0x373af2df272229f2,0x83362f232b31b1b7,0x2df9d4df83362f23,0x6b4bbf2df4b4b2af,0xf4b4ba4b8ba1e24b,0xf2724b4b6b4bcf2d,0xf883a1e28ba1e26a,0xba1e24b4b831df62,0x8b88ba1e28ba1e28,0xa1e24b4b47f62f88,0xa2231e288ba1e28b,0xb5502880b0b28b8b,0xb8ef2df38b882084,0x2284b8b8b22444b4,0x4b4b8ff2df38b88,0xb103df5203df0808,0x3df057b007b0007,0x3dfa8b3e2303df0,0x7338332b0088b8b4,0x31b2e37371b73738,0xdf3331b3b03df31b,0xdfe03df703df76b1,0xcf113df31c1df811,0x1b8e0df513df1b35,0x3df3371df7f03df7,0x1be71df37813df21,0x3391df1b7713df6b,0xdf3e8f913df313df,0x31b08f613df1bc21,0x31b7f0df3b13df1b,0x13df371b73773373,0xb331b2e31b73373a,0xc13df33e0f81e381,0x15f916df1e0731b3,0x7570700a16dfa2e0,0x9a53df30b5a0a00a,0xf4997473e0700040,0x7b007b070004d13d,0x35e707023df257b0,0x6b6b760dff13df3,0xb0046b6b760df6b0,0xdf5f3df0b0040400,0xf13]) (by decide +kernel)
def n25_d6_23 := decStates xRoots6 wBank 10 48 [0x73f00e0040307d32,0x60883e980060e03,0x2c47e00cb12f8010,0x710a5f01c5897c,0x4a261f803044853f,0x1ec008064e0b29,0x1034003d801074,0x264008060e00099,0x67000de004030440,0x1bc01824001bc070,0x5048003780904800,0x67004090006709,0x2c12000d6060120,0x4001ac1f824001ac,0x10e040002780104,0x18008b01c010060,0x100c004580e02c,0x10006d2120013c07,0xe024030011a0241,0x1b80700201800890,0x6034003700407400,0x6e0ea068006e01,0x4480d000dc0100d0,0x6e0080183800238,0x70100009c0402300,0x18006e008080006,0xbc03803218de0e4,0x60060890c7e01a43,0x100c524c80d184b,0x485e01a29178070,0xd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_23 : LevelN true n25_T 6 n25_d6_23 := n25_g6 (decHints n25_P 636 [0x23df6f3df22d13df,0x4123df002fa83df0,0x4994f3df106df004,0xf50007b0223df949,0x3df757b07b00323d,0xa00723df623df042,0x653df9d53df0b5a0,0x2a253df5353df0,0xb00029953df5404,0x6f53dff81df063df,0xb163df5486833df6,0x7035c933df870003,0xf07693df70b23df0,0xdf3afdcd21dfc23d,0xc2e717fdc0705a23,0x75c493df77b7b775,0xe6b960df923df76d,0xb070007b75707021,0x555c2e757b07b007,0xdf76b75c593df777,0x5707021e6bd7fa23,0xb07b007b070007b7,0x5a23df0c23df0257,0x793df1e07b923df,0x500b23df7b00576f,0x7b757070257b07b,0x7b0a050507071e,0xdf843df7757b07b0,0x133df943df777033,0x70707000f13df227,0x7b007b070007b75,0x75c1e7005c77757b,0xdf93f5c76b693df7,0xdf771e6b301dfd23,0x13df22133df76d43,0xe81df133df971dfd,0x3df023df336033df,0x2e43df20668b8b0a,0x7076655660b23df0,0x5a000a007007a75,0x27223a9b8b9b29ba,0x78b727a28ba002a2,0xa28ba002a227200a,0xa007007a75707,0xa9b8b9b29b77a05a,0x8ba002a22272229b,0x707707833df00a2,0x443df5003000a757,0x243dfa00fbf500,0x3df05a0a00d51dfa,0xf7471df07b43dfb3,0xd33df5671df7c33d,0xf6baf71df57343df,0xb7f0491dfa7143d,0xfa0ebf50543df503,0xfe33df5a3cf0c43d,0x5a3f0df043dfa509,0x5707a44f5643df1b,0x5a70072e0a0007a7,0x770d43dfa00a5005,0xb1dfa843df5943df,0xe0a00e43df503007,0xf7a05a0015f0b7f2,0xba2a22720227f43d,0xa000200053df2a28,0xa2a22022200b65a0,0x9444029747248b,0x49]) (by decide +kernel)
def n25_d6_24 := decStates xRoots6 wBank 10 48 [0x6035132f012090bc,0x3a5f0060e97d138f,0x74be02c1d2f8090,0x42103a5703a3f450,0x5802074ae05c1d2b,0x5b0660e96c4483a5,0x4b60041d2d80b074,0x69740483a5d06e0e,0xd4c872034be2081,0x240697c00806088,0x700c0d3b810034be,0xc0695cb101a5f02,0x1080d2b858034ae3,0x43d01a570040695c,0x5911034b60600d2b,0x5b4520696c2601a5,0x4b62d00d2d8c9034,0x69cc4481a5b07406,0x3602c0d2d8170cc0,0x1cc1f81a5b18e069,0x305c0d398170040d,0x1a5d0020181a7913,0x3c8170980d3a8090,0x21301a790661301a,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_24 : LevelN true n25_T 6 n25_d6_24 := n25_g6 (decHints n25_P 419 [0x4400944407974724,0xb49b884994440249,0x1df9b2277f494499,0x3df0031df653dfd6,0x5a0a005a0a000535,0xd253df5a0a000200,0xa1e05a0a001e6ba,0x1e6ba51df353df5a,0x555a020a50077f00,0x55aa0f0dfa5a5aec,0x3dfe61df9b278b8b,0x6b6b076b6b9bf75,0xf333df22002eaec0,0x433df0000b4853d,0x9b07a53df533df0,0xa0a00025a0a00020,0x77a79b75a0a00025,0xe01e6be60df953df,0x5a0a00220009b021,0x5a020a1e0633df20,0x2005a0a000200,0x25a0a00025a0a,0x25a0a00025a020a,0x5a0a0002540400,0x778b79b75a0a0002,0xa0009b02001e6b44,0x2005a020a00025a0,0xb5a020a500a53df0,0x3dfa5a5a4caa55a7,0xb0b8b8b55aa17,0x994400883dff06df,0x4771e49424944422,0x7b007b2e0490492e,0x40057b007b2e05,0x9004af3df09f3df0,0x5429f2000]) (by decide +kernel)
def n25_d6_25 := decStates xRoots6 wBank 10 32 [0x61787e13401034f2,0x741b8bc5b0022f16,0x40360cf22085e2,0x60e17c008064e1e4,0x70f600803070ee19,0x8060e1ec058060,0x41c3c80900c1c3e8,0x5004018227700201,0x3044f21e803044e,0x244f0044015c638,0x3040be00c102f8ed,0x5c080fc380205f2c,0x2d877040b60b8102,0x23f06e0816c00820,0xcee3041700cee3a,0x5d0f40195c2e8040,0x39004033c882040]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_25 : LevelN true n25_T 6 n25_d6_25 := n25_g6 (decHints n25_P 327 [0x3df446a3df400422,0x92e4942f3df41f,0x4424222449944422,0x2e97daa96b942494,0x7daa96b98b1e4e7f,0xb000b0b924944499,0x255073df95004458,0x83df316df0b0b545,0x69b9444229904049,0x7063df777f53df77,0xf0b0b063df767700,0x655077f1a3df123d,0x76641f506df0b0b6,0xb09b09b007163df7,0xb09b09b0057b9009,0xf8f463df57b7b009,0x6b363df0e6b263df,0xa1e0206b6b563df,0xe33dfeafb7f5a22,0x763dfa63df043df3,0x20005a0a1e015f20,0x5a020a1e0243df,0x5a020a1e0443df20,0xeaf00543df2000,0x43dfa7b555a020a5,0x63dfaad6fa5a5aa6,0x2743df278b8b55a7,0x9d63df8ba272a1e,0x63dff63df6bb50df,0x21e0863df6b6bb,0xdfa7b005a9209009,0x2002eaa63dfaac43,0xa0eaf1e0e43df202,0x2a0055]) (by decide +kernel)
def n25_d6 : List (List Nat) := ((((n25_d6_0 ++ (n25_d6_1 ++ n25_d6_2)) ++ (n25_d6_3 ++ (n25_d6_4 ++ n25_d6_5))) ++ ((n25_d6_6 ++ (n25_d6_7 ++ n25_d6_8)) ++ ((n25_d6_9 ++ n25_d6_10) ++ (n25_d6_11 ++ n25_d6_12)))) ++ (((n25_d6_13 ++ (n25_d6_14 ++ n25_d6_15)) ++ (n25_d6_16 ++ (n25_d6_17 ++ n25_d6_18))) ++ ((n25_d6_19 ++ (n25_d6_20 ++ n25_d6_21)) ++ ((n25_d6_22 ++ n25_d6_23) ++ (n25_d6_24 ++ n25_d6_25)))))
theorem n25_l6 : LevelN true n25_T 6 n25_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n25_l6_0 (LevelN_append n25_l6_1 n25_l6_2)) (LevelN_append n25_l6_3 (LevelN_append n25_l6_4 n25_l6_5))) (LevelN_append (LevelN_append n25_l6_6 (LevelN_append n25_l6_7 n25_l6_8)) (LevelN_append (LevelN_append n25_l6_9 n25_l6_10) (LevelN_append n25_l6_11 n25_l6_12)))) (LevelN_append (LevelN_append (LevelN_append n25_l6_13 (LevelN_append n25_l6_14 n25_l6_15)) (LevelN_append n25_l6_16 (LevelN_append n25_l6_17 n25_l6_18))) (LevelN_append (LevelN_append n25_l6_19 (LevelN_append n25_l6_20 n25_l6_21)) (LevelN_append (LevelN_append n25_l6_22 n25_l6_23) (LevelN_append n25_l6_24 n25_l6_25)))))
def n25_x6 := toC16 n25_d6
set_option maxHeartbeats 0 in
theorem n25_len6 : 1232 = n25_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n25_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1232) (nx := n25_x6) hs n25_cfg n25_l6 n25_len6 rfl
def n25_d7_0 := decStates xRoots6 wBank 10 48 [0x23a8af008003a8ed,0x1e578301091e7580,0x11cb700047274182,0x2591fc009f85b802,0x5c01014b23dc0701,0x7980a2497c009645,0x4001249f00407124,0x70022496e1d0925b,0x3e00c492f812124b,0x13e00ad45b858b49,0x52dc17274af4509d,0x3a5f0024e96e1993,0x18d70062a2dc0d2,0x40088c031ae00810,0x20063dc211400637,0x6f8003c00c6e8021,0x478018d712878018,0x31bc008f0031ee00,0x1f03c0627c141e00,0xe0280c7f228031,0x5018de00405018f7,0xc6f4560313e0700,0x407018f31e4070,0x23c80c6b8580317c,0x18de04479018de00,0x9d6031ec109d60,0xd80627c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_0 : LevelN true n25_T 7 n25_d7_0 := n25_g7 (decHints n25_P 1290 [0xb660e4bd94df4b4b,0xbac4b4b64b058df4,0x74bed4b7aa4b74b4,0xdf4b4b674b4b6b4b,0xdf4b64b664b4be94,0x64b4b63f8df4b624,0xb4baa1b4b0e1b61b,0xc3f004b6b4bd1f4,0xa6e0e3f04b20a00,0x5e0904b05504fa52,0x9090c3f500054df5,0x5592fa520a7e04b9,0x2f30f63df1e30330,0x3e301b303503503,0xf60f01e35335033,0x1b9d1ba353fd3507,0x35a0a0350dd501ba,0xf52e00b030b3351b,0x1e0320fb0afb140d,0xb030b5a205000dd2,0xb0afb500abab0000,0x5a5000e1f200320f,0x692df614f3046046,0x2f8214f32d82df46,0x50e8df0211120627,0xe2822fb2afb55b5b,0x4007b7e03308ba31,0x7b1e061f80880004,0x9c42e00d2df40005,0x51f40403b093b,0x805400240040004,0x807b1e031e0073df,0x1f020061f0800d2f,0x7b007b0007b31f57,0x3b093b9c44e0405,0x4e040541e0241e04,0xf040040fb09fb9c4,0xe0544042e0240051,0x9c400df9df50044,0x74f5084e044090a,0x9009c42e05a420a0,0x40051f4042e0400,0x11030034a8f4942,0xa8f4443441e91441,0x500545494433444,0x444fb59fb450abab,0x544455244466f445,0x9b005a9e0a17df20,0xf3df00bc900f94df,0x154df500a28df00a,0xa0002203ca0eb500,0xdb4000a4df9b005,0xdfa003c50b28df1e,0x5a000220eb900664,0xb0b001a4df800b,0xfb240df50240df1e,0x820fbfb00674dfa0,0xb0905df005a50020,0xb25df51e05b9df9,0xc900525dfa002c40,0x50b5a0a000200204,0x50550b0b552a4df8,0x5fb55240df050eab,0x5825fbfb55774dfa,0x222011125a555255,0xa710df55e0801120,0x2200e5b25a51e080,0x55855b5b25111252,0x25a2e585a5500500,0xa4e082f080002022,0xdf10015a0a1e046f,0xf3852f381e014f91,0x3f3381b1e0333a5d,0xf1b73731b1e2331,0x2021cf932df31b30,0x3b8fe32df0c5ff6f,0x5d0df300f6f000f,0x7b500307b5078f5e,0x95df36a5dff32df5,0x38000f218f889f0f,0x833a5df3833542df,0xb3b8f31b1e233b0f,0x81e3542df3830031,0x533508932df052f3,0x233b0f377b81b7b,0x31b3c5f1b1b0080,0x22a21e0720072220,0x6f03360462b8ba2a,0x460b692df60b0b28,0x2b3c8f86f32c82df,0x332b2b302b66882b,0x3c8f30083330873,0xf800222021b831b0,0x5a0a1e068fa4e082,0xa2e2328623224442,0x8ba2a22f2f8b2282,0x820b227df0244420,0x115620b0b22fc2df,0x8003282003b2a3b5,0xba2002f2f282286f,0xdf303f44433a2558,0x913310110381f287,0xf30081f330091b1b,0xb331b1b31b00323,0x51e02288680b0b88,0xbf2f2882833f4b85,0x68334b4b3384b8b8,0xf1b3223382836686,0xb4422dc28231b333,0xa3e232273f282a28,0x72f828ba2a1e25af,0x427e7df224442262,0x28228223b2a3b8b4,0x2a228b8ba2232232,0x51e0a4e030202022,0x5a0a0078f]) (by decide +kernel)
def n25_d7_1 := decStates xRoots6 wBank 10 48 [0x18dd00400018f7,0x7a04800031fa1080,0x63b426000063,0x47a8160000c7a804,0x411018f70040001,0x31be09042031be0,0x4180840633c03084,0x80c6b87e1080c6b,0x1f00497018f30042,0x13e1180c4f988031,0x62fcf30189f43c06,0x3e018a8031be7400,0x3dc120189f150062,0x61900c4f8020180c,0x5c09018bf3b0062f,0xb80c578021300c7,0x4180188f008062bc,0x39920316e0c00c57,0x370cc062dc3a018b,0x26100c6b816031,0x7608062dc3f018b7,0x2031ae07002031a,0x3cc01128063cc040,0x20a00c6f0020180c,0x18f609814018fe08,0x5f0ae0313c008280,0x34062f857018]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_1 : LevelN true n25_T 7 n25_d7_1 := n25_g7 (decHints n25_P 1423 [0x428df7a3df64a4df,0x200f20a59f8b20f0,0xc3df2200225a4df8,0x27272263f282a000,0xa1e2e2fa2e2a78b7,0x2228df16a4df8ba2,0x12f736f8d3f548df,0x548df17a4df278b,0xb8a4df4b4b2781f8,0xe4b6028df4b660e4,0xf4b7aa4b74b4bac0,0x8874b4b6b4b74b02,0x28df85b68889a4df,0xb78b8b88ac8884b1,0x84b4b8788f12f874,0x2ab6222aa4df824b,0xac222a8b2328df1e,0xfa02f8b12f8228,0xdfa228b8ba228b22,0x33fc0f04660bba4,0x96f4b34f8f1f0800,0xf1e02022241f16f8,0x56e046f04bc4f034,0xa0160df5009c0df,0xf1f110202225a0a0,0x9c0dfa054e0c6f0,0x11120202225a0a1e,0x5e041f004cf029f0,0x25a0a5000e9fa085,0x27e7df822ca4df82,0x8b5122328df428df,0x2002822800a2a252,0x222a2558ba008b2,0xa7e080082f080002,0x2225a0a1e06c0df,0xa8e085f03020232f,0xdf72225a0a1e00cf,0x222e0df281e00c3,0x107778ba2a222a1e,0x7b5e03e0df09b071,0x14da4df57b07b0,0x11fa4df0018f2011,0xb4df8820d0df296f,0x784b887811dc8881,0x1e084b0282f78228,0xdc8828282e4b853f,0x85000896f0700888,0x4b829f1e0a84ba58,0x8df1180b2b4df82e,0x841f22338df11282,0x44334b4df374253f,0xb1b9133100011037,0x3b4f002007223391,0xf30e1b8c0df1b737,0x3f301548df35b4d,0xdf146b4df03320f2,0x20f7294f33110928,0xed8df0147b4df033,0x4df9b292b4f023f8,0xdf9205d72bc9229b,0x528b5a28df029594,0x2220027200a9a2,0xbab4df4b4b6a28ba,0xb724df4b64b664b4,0x4b6664b4b6628df4,0x1b1b4ba0e4b1b1b6,0x4b4b6b4b74b59f4b,0xf75af4b2b6f4b21b,0xa2528b50220a1fe2,0xb504b16f07004ba2,0x1e0a4b5c0dfa54b4,0x50e9f5007b0a0505,0xf160df5a0a0160df,0x4df4b29a160df52c,0x990a1f201f922bb,0xb224b00a2a9528b5,0xa202022200e2f274,0xdf324a22a8b5258b,0x5b10110323422cb4,0x22002320092a955b,0x4df820ba2553a002,0xb50110620b0b22fb,0x282003b2a3b55b5,0xb24a2558ba002220,0x20cb2db4220c4df9,0x5b5b5b28df021db1,0x222002720092a95,0x881c4df886a28ba0,0x5b6728df8db86866,0x88b88833684b665b,0x84b4b87a0f20f833,0x58b51118b50e8b4b,0xe05ac0df579f5b5b,0xf55dc0df20f2e51,0x29c4222c4df82452,0x955b5b10110b30df,0xa00222002820092a,0x223c4df822a2558b,0x55b5b50220cb2db8,0x2220028200a2a2,0x2620b220ba2558ba,0xf28c8f80b0b200b2,0xba00322002282283,0xb0202ac0222a2558,0x55a0050003003a,0xdf244224c4df824a,0x98b112240df227a3,0x22f6f2282282292a,0xf880ba228b8ba223,0x1188680b0b885c4d,0xf118538df438df81,0xc0f333b84b3bc38d,0x283f2884b8b8b228,0x4b80d0df38b83388,0x4df72824b8879f4b,0x23222e0df281e25a,0xf48ba2a1e2b6fa3e,0x22703f85b4df7a4d,0x22aa4df4a4df20b8,0xb2ca4df2224c4df2,0x22822822a2a28b28,0x228b8ba228b22b8f,0xcf0313f1e3b0f33a,0x37b81b7b5335081,0x1e01e35335033030,0x5d0df5003030505,0x33351b357b07b035,0x9df0381e30d4df38,0x7b81b7b533508d7,0x389f30013f84e30,0xb7b87b353531b708,0x35df9b22460df721,0xb404406a9df9b24e,0x27220020092a9428,0xa28ba002a2]) (by decide +kernel)
def n25_d7_2 := decStates xRoots6 wBank 10 48 [0x1018de00c11018fe,0xc5f0240313c0904,0x17c0e00c06378120,0x22297c06c5a5f458,0x14f704479114de01,0x5b8422293e008222,0x3044453f801114,0x80041be0188a5f,0x837c010a0083cc0,0x42438106d800438,0x30209f00487020f3,0x107d800420106e89,0x37d140209f00c840,0x28106f8000c810,0x20f700005020dd00,0x799860417c0080a0,0x42c020be00407020,0x14041bab68105f,0x827c01028083cc0,0x106f83e0417e650,0x307000020df08800,0x41be10800041b,0x33c090000837c030,0x4000107780400010,0x20d713000020d700,0x5800041ee058000,0x83dc010000835c,0x22000106e80200]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_2 : LevelN true n25_T 7 n25_d7_2 := n25_g7 (decHints n25_P 1222 [0x27c0f023b9df466,0xc6f50084e0220002,0xc4fa00360df500,0x6d63f75a0a0082fa,0x22e0dfcd0df20220,0xa2a2528b573f99f,0x7b0a050507071e,0x60df504cf508096f,0x60df5a82f082fa03,0x5a82f82fa5360df3,0x44072a82f582f4b,0x9c22755df4f9df24,0xf270092a9428b49c,0x22720202a2220063,0x262a22a8b5258ba7,0x72b2b202b4b9df22,0xa2283f8b23220027,0xba2082f296f20202,0x4403002444844a28,0xe403400441e91e40,0x90904041e05e401,0x4449444040440440,0x72705df7207c022,0x772292a9428b4044,0x3a28ba2a2229b3e2,0x81b0080e2b380e2b,0x5f30081e38733300,0x6681e31b831b003e,0x28f1b32233828368,0x4660b0bba4df31b3,0x2200028ff7fe5f0,0xe0b9f08001102020,0x820b5a0a1e0a9fa8,0x620e0b220b2272f,0x5b5b5f18df021112,0xf28e5f800fb2afb5,0xa00322002281e2d5,0x2b9df462ba2558b,0x2b28e0dff7f0729b,0x9df0b9df2220020e,0xb232200277002a1b,0x2ae0df002a22d5f8,0xf7a1dfa28ba2206f,0xb17b601df576f270,0x103cf08f90f0df1d,0x10110911e049a1df,0xd1df51001102e101,0x93f0df1db1200123,0x10109101110d6f2,0x447d1df12190011e,0x21141199122e66df,0x401e1912d6f0111,0x901e1db10112e04,0x3001911011100249,0xe04e5df00fc5df00,0x1e017f00ff0df0a1,0xf0df108f10056f0a,0xdbdb0c5a00ad8f55,0xf5a001e13e02056f,0x1df52af83d2f6b2d,0x330037f0df7b70,0x82df861f80803303,0xb00280084b88dc83,0x8f5f84b0085cf4b4,0xf03084b822f4b44f,0x9cb82df300b472d,0x5e0372df03022f01,0x7b07b035003b2df5,0xe0b0057b84e080,0xb0b000d2df400b0,0x1e13b093b42e0,0x405400240040004,0x901e1db10112e04,0x1911101100119,0xdf4db7f7df3300c,0x43df032e0223dfff,0x321df0cbf0a1e00,0x511dfa2e0101810,0x1df55bf011bbf0,0xdf5a0a00301df50a,0x10a54e065f000323,0xe0501100a4f0c7f1,0x2e05a00301df2022,0x703000195e142101,0x8898f9bf1101db73,0x2e8f8473df773df7,0x93f087b811df58bf,0x5cf0f73df37c4df5,0x2008007b3e07020,0xb1e07b0007b75710,0xf09bf56f10dc3057,0x1db1043f83760f26,0x3df591f08bbf995f,0xb673df811df31f42,0x1dfa1f79d1b4b1b4,0xb4b30f783dff0f80,0xdf95f4b4b44fa6f4,0x1df7b7bf0f3af0f0,0xf0fa2f4b30fd8f00,0xf4b4bb04dff0f07f,0x74b4b94b3bf6c83d,0x500081e0773df008,0x1df593f11028007b,0x57b007b005007b80,0x873df8bf71f523df,0xf93fb30df7fd3838,0xf5fe6f88f0ff0fb1,0xbff0f3af55dbdb88,0xf91ff0ff0f5f0df5,0xb88c04dff0ff0fe7,0x623df7884b3bf16c,0x5000dd1e0a73df00,0x26f22f007bb30df,0xba2f591f13cf1002,0x7b00500301df007,0xb30df22e04df57b5,0xd6f020294bf5110,0xe0ba3df0008c4df8,0x87f0df807b1e031,0x7ba6f5e6f0800,0x57b007b]) (by decide +kernel)
def n25_d7_3 := decStates xRoots6 wBank 10 48 [0x709008274240209f,0x7ebc8104f8440413,0x3ad020209f034082,0x6108107983010810,0x209f00421020f30f,0x415e190105f8640,0x82bc02020af05c,0x50105b9920416e0c,0xb020b70cc082dc3,0x7e0416f170105b8,0x7020be00403020f3,0x42041f4068105f0a,0xa4bf048082f8120,0x149be0f8525f99e,0x24b70002927c0300,0x7f00201852798021,0x30a4de00c110a4,0x605e5f0581793c07,0xa0bc9f2cc2f2782,0x421793e0005e4f8,0x70c82f2fc320bc9f,0x3e0085e5b8021792,0x118f72e8462de2f1,0x60080e231e60080a,0x10004635]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_3 : LevelN true n25_T 7 n25_d7_3 := n25_g7 (decHints n25_P 1380 [0x1db1e140041014e0,0x191109095e19e4f,0x1118111818080404,0x3e11e45e11e49090,0x9e1999a3f99111db,0x82e0573df2e01119,0xf117b1e0118109f8,0x723df57b005a11d,0x5a0011000a1e021e,0x9b0309b3409c4df0,0x8df1e08c7fcbf4db,0x7b00110007b1e0dc,0xf04b200a00c3f005,0x5b005a20a6e038,0x54e07bf08200a,0x10a50ab1100085a2,0x110054e0721df081,0xdb101e12e040405a,0x11100190901e1,0xb1199c11df1db2e1,0xdf09a5f1db10011d,0xd19df00090823,0x254df51e0af3df,0x511df2090a0a0eb5,0x1b4b64b4b65a24e0,0x4df4b4b6a1f4b71b,0x4b644df6664b4b35,0xe4b4bf4b30f1e4b6,0x30f4b6bf4b3f0df0,0x454df55e0904b07b,0xe04b90a090c3f500,0x5e040db05a2000a5,0xdb1190a03500e5b,0xb040b5a2110112e,0xb093b9c400e0b5e0,0xdb05441101100113,0xa03c500e5b5e040,0x8865a21101100119,0xe5b86b30df873386,0x8b1f1e8684b66680,0x805db4b4b8db8811,0x11190a0ab113e040,0x1dfa521105113e08,0xb5b113e040805522,0xe081190a09c505ba,0x4040b05a21105113,0x8189f3df3380b51f,0x9111000113b993b1,0x11811826f198f424,0x9df55e030379df09,0xe0807b07b03500c8,0xe1adf00057b84,0xe09b0f15df0905df,0x90a02c400c25df51,0xf5000321df200040,0x9c005a21e0a00a4,0x7bf5082e0200a0,0x44e05a200038fa0,0x9c400ef9df5009c,0x721df5082e04090a,0xf0020c05a21e0a00,0x4821df031df2006d,0x21df2abf27370320,0x1dfdc30b21dfdbf9,0xff8fdb111431df53,0x73df808ad821dfdb,0x1222e84b0030202c,0xc21df88db8d21df1,0xf4b4b224b4bfbf4b,0xf0020b040b84b8eb,0xb0b1120e0b117f3d,0x12444111fb99fb10,0x4991191e12112ebf,0xf3380b51f4240b0b,0x993b10b0b1188f3d,0x24491114419f113b,0x118ad1b21df446cf,0x2805df0991191e18,0xdf219f22431df9c0,0xf2e4abf2b2b42605,0xe49949424294446c,0x140041e95e130031,0x99e109095e11e45e,0x1e95e130031e4111,0x2e193e103031e411,0x1e95e130031e41e9,0x9095e11e45e14004,0x120022011199e10,0x1101104040af040,0xe31df9001e1db1,0x111831df11011199,0x1b00302020033190,0xdf10110223334348,0x931df91133db3a31,0x1b322991b1bb5f1b,0x1110110031b364f,0x11013e040448f04,0x990049f9001e1db1,0x1e4190111c31df11,0x1131e41e97e13003,0x1e1db1db4e102031,0xdb1112e939f924f9,0x164f0021e419f9f1,0x41e91e1c31df2e,0x31df11e41e142e14,0x40b198e109095e18,0xb5b1122e160020b4,0x122e4111fb99fb15,0x1c31df211102064f,0x30021e41e91e193e,0x1e45e140041e95e1,0x5511199e109095e1,0x111e5b54d113e52d,0x8b51154af8b1e54d,0xb272df535115505f,0xc9f555ba82df350,0x441d2df450b00b0b,0x3b593b4550050b0b,0x55455542452e41e1,0x5d73df55923df411,0x9f55cb5500e1f050,0x50e5bcb115251afc,0x55cb505f3e5cbd4f,0x5cb]) (by decide +kernel)
def n25_d7_4 := decStates xRoots6 wBank 10 48 [0x2118b700400118f7,0x5c578020188c7998,0x5bcaf05e302bc175,0x6578040007677830,0x2cbe0050a2dc020e,0x6597c089965f01a6,0x631fc1218cbf038,0x78064897e090c65f,0x612f8f38c4be2447,0xa05f0822817c119,0x3b821000503782b,0x7e108a07b030108a,0x140ae00421140f60,0x62017e1f8a05b030,0x403dc13100bb04,0x57808000806e8020,0xbb04c282ec02100,0x382e0505076ad014,0xa0dd004000a0f,0x505f92e14176020,0x20a0af05c282bced,0x281417c0c0505780,0x28283f0570a0be0,0x41417c068505f01a,0x1090a0be04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_4 : LevelN true n25_T 7 n25_d7_4 := n25_g7 (decHints n25_P 1334 [0x9a41df55b22350df,0xb5aab5b5b115258b,0x41dfa51e12e585b5,0xf4540b0b45b5b55b,0xb0b16f3df3380b66,0x1445113b993b1810,0x1181af4af1424911,0x2ac4df7d29111891,0x3df7b20eb022bc92,0x5e18df029eb9205f,0x2a2eb522554df8b2,0xb8b27fa8b3e2a7b2,0x9951b99a2e92a228,0x97b790097b929005,0x50990aa977b997b9,0xba00a7b22900577b,0x67f4b1d3e7b54f77,0xf6b6b30f1b6d83df,0xdf6b551df6ba8cd7,0xb4b658fa23df6451,0xdfcb47f63c6b71b1,0x1b1df4f668ccb654,0xb6b84fc51df74b4b,0x1dff4f6b8c951df6,0x1dfa51df8c0e6b25,0xb471df50b8c8cb5,0xb5240df051115055,0x205bfb20f5fb55b5,0x5571df555671df5b,0x2e43440074520f55,0x9007740047424949,0x42c0404499444779,0x4007091e0700740,0xadf5c40472e47449,0x99490094440077e0,0x11077005c5c70044,0xbb76bbbab5b5bab0,0xdf1e79b6b1e01221,0x40771e6b070dff71,0x24976b947db40004,0x77081df775c00772,0x1e6be71df181df00,0x1df81122b06b6b77,0x1df9f5df7781df48,0x10772b2b77072b68,0xb76bbbab5b5bab01,0x6b481df9b771201b,0x70df581df2e79b9b,0xe0adf044072e6b0,0x93b0b040b0004be,0x4e0255df0349403b,0xdb500b1e0e81df2,0xf81dfa03b0b0b0,0x5a020a0040203b3b,0xb500b3e07072b02b,0x70002043b7b03b0,0x5e4df09b57b07b00,0xb0b0b00db500b1e0,0x203b3b00191dfa03,0x26d0dcdc05a0a00,0x7b757000700403,0x91df7b2e07b2e03,0x70df05c57b07b1e0,0x1f500291df57e06,0x5a00200a00903b90,0xb46e0e50df09c,0x4001f900291dfa,0x4e50df045a00200a,0x391df903b849e0,0x5400400440403b3b,0x9ec9599509907009,0xb0a05051e04b929a,0x50046f20091df707,0x90909001f50391df,0xa01f5491df01f590,0x409c004992a8b525,0x84249494549c404,0x20707b0905051e,0x5404040400b400b4,0x9294425901f5dbdb,0xf1df54f1dfb42dfa,0xdf891df0211db1a2,0xbd42df5e1df70591,0xdf791df001e72279,0x93df6cb201e6b691,0xf991df1891df1067,0xfa91dffb5df9b91d,0xc75d3f700379b33c,0xb7a3510ffc4e3dff,0x3df771ba77bd3df6,0x1e710f7077079b2c,0x70f76b6b10fa91df,0x777679b676b10f6b,0x66ccb754dfcb761d,0xdf0c5df7773c3c76,0xb0f0df76b6b6cb91,0xb0011070070006c6,0x2e10101010157b07,0x19901e1000101010,0x9002095e0900eb00,0xdf510100201015a0,0xf0303002c5df9d91,0x7b0a05050002010,0x7b7570730098df00,0x7b057b0007b0007,0xb07b0011207b052e,0xf1c91df401010057,0x905052e09090e91d,0x90007092e0909090,0x61b1b77679b657b0,0xb6c3c4b6b6c6cbcb,0xdf3c5df1b1b774b4,0x9091e6b920dfd91,0x6e0909090905052e,0x3322879b857b0909,0x227a76ba362f62f3,0x10dff91df7723327,0xb05052e03031e6be,0x7b07b6e080707b07,0x24e04004002c005,0x4040004040049040,0x72e04040404040,0x40404041e049040,0xe049046e04040404,0x4040404040404041,0x49046e0]) (by decide +kernel)
def n25_d7_5 := decStates xRoots6 wBank 10 48 [0x12f40e610bf6107f,0x26e8142097a1588,0x2fc00104bd084001,0x25f8062097e09082,0x4af134412fc0e10,0x2096e1f8825b8302,0x1701fc12104be004,0x9e87d0223c9e87f,0x2142cb78c87f00c1,0x345b816000347b8,0x5008bb2bc1a1dc00,0x3f198fe020008a9b,0x17c2112cbb0844b2,0x45f8963d8963f896,0x587f070962fc0025,0x5f30a3fa04c297e4,0x4fd064132fc2b5c4,0x580a0997e0000a09,0x704cbb0000704cf,0x56099763d8265f8,0x204cbb0000a04cf9,0x267781c000266f81,0xc00004cf7008000,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_5 : LevelN true n25_T 7 n25_d7_5 := n25_g7 (decHints n25_P 1238 [0x5bab0110002b702b,0x1201bb7b0bbab5b,0x172b57b07b00070,0x26e02b00079b02,0x110110012b105a0a,0x20705a0a0028e0,0x6a1df05c7b0003,0xdf7b2e07b7570707,0x79b57b07b1e02a1,0xb0232076b22022b6,0xdf42f001e7077079,0x470e6b006b6bf60,0x82b05c0780702b07,0x4272b4a1df07011,0xdf9b011712079b02,0x4e07095a1df071a1,0xdf2009007b090505,0x2a1df700a000060,0x70457b007007b1e,0x7b0905b5b10111e,0x707b000705000201,0xe00bf71df00b57b0,0x5b5b5240df00111,0x4a1df1201fb7b0fb,0xdf07b50042f052e0,0x407043e057b05a1,0x82f2004007b0905,0x7b1e06a1df700700,0xdf4002b2b057b000,0xb5bab1e11e02b381,0x11006e1bb90bbab5,0x244191101119a1df,0x40402b2b009b9b,0xb0499b0900409b04,0x1002b2b02b7002b2,0xb7b0bbab5b5bab01,0xb0009b771e01201b,0x5a1510ab1157b07,0xaae0808046b1df08,0x10a1114b9005b1df,0x193df763c666c102,0x4ddcf1bb1dfdb766,0xab61666c1cb7c1df,0xcbcb1c1df6cfb1df,0xe6c4a3df6c4c1df,0xfdb1df469f4196df,0xdf2c1dfeb1df296d,0xdffb1dfa0f88fe86,0xab1df9b1df1116c1,0x1df6c5c1df9cb1df,0x5df975df996c6ccc,0x6c6c1c5df0c1dfa7,0x88f35f396df3c1df,0x7f096df6c6c975df,0x91110e5b5e16c6ce,0xe41e11e45e1884df,0xfbc1df6c1e91e15,0x1e92e191e1a75dfa,0x61d6b7666c66bec6,0xb666ccb854dfcb6b,0xdf996bec7666c3c6,0x6b251df6b6b6cfc1,0x7010f0303996c6b,0x32f000a0a050500,0xa2e0a0007a757073,0x11001102b802ba05,0x1bba0bbab5b5bab0,0x245a020a0002120,0x48d1df0401110110,0x1e1db10113e040,0x22191199004d1df9,0x9d1df2840011a211,0xd1df8b2127722824,0x9225d1dfa2981226,0x4a81df1e48ba114b,0x41e95e12000a1df,0x109095e11e45e140,0xdf4242b2b411199e,0xb122e1220072bd81,0x5e1bb99bbab5b5ba,0x3d1df21122e4114,0x1981117d1df11102,0xe92e191121112119,0x5df274b81df82841,0x22119a2918b212d6,0x8424949414418484,0x91822894b4b91881,0x24a9298b1219814b,0xdf8cf25f0c006cb2,0xc4df0a7af5bcfba6,0xc09b025f6a14df1c,0xabab00e5b0ab3e00,0x221e02040bb0abb,0xb070006cc8df15a0,0xe5b0ab3e02b00c2,0x2110bb0abbabab0,0x1e0415df09b5a200,0xa03b0b0b00db500b,0xa0a00203b3b00fcf,0xdf706662df25f645,0x622d0fa3f1df56f1,0xdf222836682df8cf,0x2b804078e1df7e1,0xeb2df160700bdb8,0x6df7e1dfd0f0c027,0x2b00a9e1df58af7b,0xa00db502b002b00e,0x5a220022e00c00,0xb0000c00c233df2b,0x6e0102df09b0a002,0x29b002a2272225a2,0x78b75e27222fc6df,0x10002b10a28ba00a,0x228e0ccf09b0a1e0,0xe83df226bc4df5a0,0x1d002aaf8e1df006,0x30f1b6f83df67f4b,0xee1df7a8c7f1df77,0x5f791df000622db7,0x2a5f1df54]) (by decide +kernel)
def n25_d7_6 := decStates xRoots6 wBank 10 48 [0x4cf702c0004cf7,0x3a01800099f60080,0x70132fc04000133,0x6048265f8060997e,0x5c3004cb7008132b,0x5d8020996e058265,0x47f000ef2fc0304c,0x18be5f8002f97e77,0x10002a3dc5f1fc0,0x21516e000545b8,0x72740003c9f0a877,0x3e02000079ba0001,0x100f2740f1fc0f1,0x60080a2a9ef1a0fe,0x552f40101c553c,0xb8aa578b02a95e0,0x43a154b72d0552dc,0x70022a96e198aa5b,0x281fe351fc0d154b,0xff1b0fe2b9505f1,0x62dc01015863dd73,0x6e0380a0c9fc00b0,0x1c193f801014193,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_6 : LevelN true n25_T 7 n25_d7_6 := n25_g7 (decHints n25_P 1463 [0x577b1f36cbfaf8db,0x1dffe1df78c7f1df,0x891df0003c22179b,0xa3df1002a9af545f,0x77aaf0d6df0cd9f8,0xf70cbf1df0cdf1df,0x3f030033df070f1d,0xa035005e3df51e0d,0xdf030002e1df00a0,0xdf0700ce1df000f1,0x4e1dfaee1df5fe1,0x4dfa05a00de1df2e,0x9f6b14df6012b6cc,0xf000bdb9b02b9b0d,0xf0c11db6710cef1d,0xf60545f07022be1d,0x771b1b4b67af133d,0xb954dfcb5f1df63c,0xb4b1b68c1d6668cc,0xaf779e1dfbf1df74,0x8caf1df776b6b8c9,0xab54e00c0233df0,0x23e0cf1df2020a0a,0x73386bcf333df65a,0x6662d0e5b45f63c7,0xafdf1df788368c8c,0xab1df45f1f1df778,0x8c8c77cb1dfbb1df,0x1e01100b0433df0b,0x1df2110fb0afb3c5,0x2b02b05a2051e0ef,0xe0cdb0ccf1df9b9b,0xc0c1e7220c0c1e01,0x2df3502df302210,0x1061122b232b20a4,0xbb2abbab5b5bab01,0x220032322112100,0xc802df80321a23a0,0x2b602df0c702df0,0xfb02dfbd6df72b0c,0x2b081122b00c2bba,0xc0cbbab5b5bab02b,0x902df3e0c3110bb0,0xcbcb5508b25b2e0c,0xcb5558b8bcbf12df,0x558c8c668b8b5bcb,0xdf212df0cc12df0c,0x2dfa12df312df8e6,0x8b8b3e6df812df51,0xdf0c5991dfe12df5,0xc8c8c022df8c912,0xf8b58c8c8b8b558c,0xf0b8c8c5558bb12d,0xab055b5b50b5733d,0xb5b0fb5cbfb550ab,0xe50ccb55122df8b5,0x2df58b58b50c5cb5,0xc55ab5ab3e50c571,0xc8b58b50c8c58c8,0x2dfd12df5412df55,0x8b2e0c612df50c22,0x58c50c1e54e6df8b,0x58b50c58c558b52d,0xc4df378c8b8b0c8b,0xb1b000330380033d,0xf37507caf0385e31,0x2df1b77b3533d32d,0x2e37371b7b1b1bc3,0x331b3b22df31b31b,0xf933df642df922df,0x822df3fd1df7ec4d,0xf7c22df2e1df7333,0xb37f22df315fa22d,0x1b261df7ad3df6b1,0x22df3d22df3739b3,0x7e22df71b31b2e37,0x532df032df34e1df,0x432df6b1bc02df37,0x32df132df357f1b7,0xdf1baa1df3771df6,0x2df1b31b961df332,0x4df3731be61df383,0x335073c3df01e3fc,0x142df05e3a1b1ba5,0x7a3533342df37507,0xdf1ba1b1b242df1b,0x31b2e31b73373732,0x301e3742df331b3,0x533507a32df052f3,0x33030037b1b1b7b,0x305051e01e35335,0x7b0350e32df5003,0x4df372b3351b357b,0x680302222b2b330d,0x1bbbab5b5bab0110,0x325e363231e0bb1b,0x52f8331b3a1e327,0x70803f32df302332,0x331b7b87b353531b,0x7042df0333842df,0x352f3a1b1ba5335,0xf503002e35335033,0x351e0a0a0350442d,0x9b0300350053351b,0xe5b0ab1e0415df,0xb00f34dfa0bbabab,0xa2df15a0a0020bbb,0xf42e043be82df343,0x2df903b340006d2d,0xe04020203b3b00bc,0xb254022400040442,0xfa2e242484460df9,0xb727722281e2658d,0xa28ba002a2200a78,0x54df53e0625df9b0,0x22020bb908d500a,0xf53e04c4c05a0a00,0x203b90eb500b54d,0xdf9b05a0a0002002,0x54dfa00ab42e0f25,0xa000220204d900a,0x3b342e0035df405a,0x203b3b00e54df90,0xe02c2c0540400022,0xb900764dfa000b42,0x5a0a0002002020e,0x74df90fb342e02c4,0x200042020fbfb008,0x2b4000540404400,0xa002c400f25df51e,0x220204c900625df,0x44e35df425a0a00,0xb99bbab5b5bab011,0x3e0304994442e20b,0xabbabab00e5b0ab,0xf5000221e02040bb,0x55e0305a0a00252d,0x7b07b03500e89df,0x152df3031e0708,0xb57b07b00352df50,0x442b2b44e35df422,0x99bbab5b5bab0110,0x944422442200bb,0x5b0ab3e02b032b49,0x110bb0abbabab00e,0x200a00452df52e02,0xbf82df44a2df5b5a,0x450abab044455543,0x5fbfb55974df95fb,0x804544458b448b52,0x1e33be72df0bdb04,0x2df485a2df2552df,0x33172df3b092df28,0x62df382becf552df,0x62dfd2ff65df25ff,0x6a52df6d52dfd0f0,0x752df852df]) (by decide +kernel)
def n25_d7_7 := decStates xRoots6 wBank 10 48 [0x71a8192fc07064be,0xc9ba008000c9e,0x64bf19c192fc040,0x40c95e1383257812,0x2c192dc6b064b700,0xa0325f0020c96e0,0x192f80e00019378,0x72183f8220c97c0e,0x7f090aa2f4bc2a8b,0x1f80000e029fc550,0x201c053d80001c05,0xa790020380a7b07,0x476014f6004070,0x63500a5f9780297c,0x64053dc01028053d,0x6e8020000a7b8022,0x400014fd08400014,0x29ea01000029da04,0x1000053d40b0000,0x480297a3080a5e8,0x7014bf00421014f7,0x300295eba00a5f92,0x5c052bc27014af1,0x60c00a578040295e,0x5cb4014b7130052d,0x3580a5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_7 : LevelN true n25_T 7 n25_d7_7 := n25_g7 (decHints n25_P 1438 [0x2df8825f111262df,0xf6b52df652df11f5,0x6c52df661e36952d,0x6162df6e52df8866,0xc23df5e23df7013e,0x6762df652df25f6a,0x6893df533dfcb80b,0xf752dfd37df6acf3,0xdf212dfb62dfd62d,0xdf03337562df6962,0x5336e3df375074c3,0xba1b1bcd3df1b7a3,0x2df33373833df371,0x3733e62df3331b85,0x31b373562df371b7,0xdf1db017445df1b3,0xf262df6f52df9824,0x34df1db0c176a62d,0xdf8262df6062df95,0x24df74b4b6736b62,0x6c54df676c23df78,0x952df6671b1bbb3e,0x6766b6862df6766b,0xd23df7924df74b4b,0xb1b3b3e6d54df676,0xdf6766ba52df6671,0xf7db7886766b6962,0xc54df676ab66e23d,0x766b52df667331e6,0x867667b1dfa62df6,0x760b66f23df7db78,0xdf667331e6c64df6,0xb1dfb62df6766d52,0xdf50110886acf66d,0x3df5462df0e5ba62,0x6a74df6862dffb63,0xf1e6172df33fbfb6,0x6362df6162dfe52d,0x4df28833e6147df6,0x8388db4df87327ea,0x4ba4b4b8b4df4b7a,0x84b127df86868333,0x86684b8c62df8883,0x833367677be4df88,0x3667c5df73367678,0x5c6d62df38e62df8,0x45df2b66881e6d2f,0x625f9b6633676774,0x74483838666acf1e,0x836639b366633676,0x1108800666172df,0xbb4b4bbbab5b5bab,0x72df8884b1e03116,0x4111e4675df84b84,0x672df91144db4db1,0xf4482281e9bc7df9,0x4944888491e4675d,0x1144db4714111e47,0x482281e9104df979,0xe488974748491e47,0x5b7ab01104447491,0x144df97bbabab40e,0x91e4743026bbbb99,0x432b63494488484,0x3bf72df0bdb0403,0x41e32b2b33772df0,0x972df6648cf892df,0xfc72df61f8080666,0x6872df6a72df7e1d,0x1e67cf6b72df00,0x1140b0b014041e6,0xe0b1e0b87dfc52df,0xe0b0972df043b3b1,0x400b0b011141e3b2,0xc87dfe52df01141,0xdf2e043b3b2e0b1e,0x40401e3b0b0b0b72,0x450e0b0144403b3b,0x162df552df1e3b54,0x400400d87df314f3,0x40540401e3b0e0b,0x86f07cf772df1e3b,0x3b45453e3b185df0,0xb4110b0b00e5b41e,0x44d7df362df55b5,0x82df543b3b4e0b40,0x111443b3b0b0b51,0x2281e914414111e4,0x48804942b2b40048,0xbdb002b700810494,0xb3a2df010b10b00,0xb5b0b43b192df30,0x292df50b4a2df55b,0xb5a2df330b20b63b,0xf4792df772dfdaf0,0xc00333b392df412d,0xcdc776b00373732d,0xc6b00dcdcc92df7d,0x7dc78877dc77733d,0xdc482df77582df6b,0xff78df3874dc0e6b,0x7d92df082df6c72d,0x764b1e67836982df,0x88df4b1b4b69e7df,0xb872df666761b4b0,0xb666766e92df7666,0x66b44f76882df1b1,0x6ae7df7681e671b6,0xf6667638188df836,0x1e6f92df7666a72d,0xf7eb1df982df3367,0xb20b60b6daf1e6f5,0x288df23668b8b220,0xdf1e60b992df0b32,0xf666182df67cfb72,0x982df661a2df0a2d,0xf66336882df312df,0x9f782df6622f482d,0xb002b02b02b0066c,0x84b0002b02b224b4,0x44784b8b82df3688,0x441411442b12b12b,0x4442b72b82281e91,0x491e43697474849,0xb6a2df010f71df3,0x403b492df8482df0,0x10c82df0bdb02b07,0x82df0bdb002b7007,0xa51b1b509909900d,0xb0009091b227991b,0x1be82df1b71b71b6,0x61b71b76661b1b6b,0x61b61b4b1b664b3e,0xf1b66766be72df66,0x990990066b6092d,0x1b227991ba51b1b5,0x1b71b71b6b000909,0x6661b1b6b1b192df,0xb1b664b3e61b71b7,0x6bf72df6661b61b4,0x66b6392df1b1e676,0x6ba57cc509909900,0x6b6b0009097227a7,0xf492df77582df1e7,0xb5011044006b6b01,0x4822894b4b955b5,0xb0b0b2e84b550004,0x45b5b50440440084,0xb000404322791b39,0x631b1b0b0b373731,0x833e65b5b6373766,0x44366766db666363,0x66]) (by decide +kernel)
def n25_d7_8 := decStates xRoots6 wBank 10 48 [0x702c052dc33014b7,0x7e0296e00984029e,0x61c052f814014be0,0x40000a6f46e0297c,0x14fc07000014fc03,0x7000029f8088000,0x53f00e00005370,0x297c4500a5f01c29,0x53f81c014be0340,0x20880a7b09a088,0x6310053f8c4014be,0x700297c0900a5f01,0x30c7e03801014f68,0x397cbb0ff1c8fe,0x28073cc8801cbe0d,0x778022c80e798020,0x1cf70080001c,0x39ee05800039ee1d,0x9000073ec010000,0xe6e8020000e798,0x72bc5801caf01000,0xe798040395e0b80,0x2f81401cbe010010,0x67f03e0397c1e80e,0x480d01cbe00c0001,0x185f8020180e7,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_8 : LevelN true n25_T 7 n25_d7_8 := n25_g7 (decHints n25_P 1550 [0x3945b5b501104400,0x31b000404322791b,0x66631b1b0b0b3737,0x63833e65b5b63737,0x64431e6766db6663,0xbba2df55471df356,0x4003b592df782df0,0x976b955b5b501104,0xc79c6b0004047227,0x832b26b6b0b0b779,0x3a1e32732332b32b,0x2b32b8333223831b,0xb3692df383081b00,0x114042b12b2b131,0x740400e2b02b037,0x7114411401490400,0x72b2b492b2b04047,0x36662b2b64994447,0x3733676738333067,0x792df3083306e637,0x33676766335e6006,0x76992df33e68cf9b,0x6736662b2b2e65cf,0x6639b006767381e3,0x2b1e6006daf08330,0xf2e367673338362b,0xbde685c788760a2d,0x38336e637372b682,0xf668e1df7d92df73,0x3666e92df2e6f92d,0xdf5c4e61a2df6633,0xb2bde65c61f88b92,0x62a2df3331e61e32,0x2b02b02b043e685c,0x9b002b2b39b00303,0x8007a2df7b3e0,0x42b402b04457b07b,0xb39433403434302b,0x3742b2b7322791,0xe1b33a2df881b1b,0x336732b62b2b6663,0xb2b66003662b2b63,0x9b073716665a2df2,0xb3172df00ab1e0b0,0x3b3b05000daf0b0,0x303043b3b0b0be5f,0x92df5c0005c5c1e0,0xb2b008a2df7b4e0b,0x5c7357b0807b002,0xa2df0baa2df05c5c,0x5c371e04404403b9,0x7227976b949c9c43,0x77c92df775c007,0xb2b2b1e6b9c6a2df,0x48834344881e49c6,0x94492b2b00443400,0xf33147df440b0b00,0xb79df30147df8e7d,0xf0a2df792df780df,0xa2df785dfc8f1a2d,0x3b000b0b6b5df002,0x30030b0b3b3b553b,0x51e05e353350330,0xdf50033033030305,0xf0807b07b03504b2,0xb35353351b35c66d,0x10002b802b1b7b87,0xb7b0bbab5b5bab01,0x55df3057b2e0116b,0xabab00e5b0ab3e02,0xbbbb00244dfa0bb,0xa0a1e07b2df20402,0xb2b020a3e0101315,0x9b2df202b2b01132,0x45a0a00ab2df5000,0xb4b8bb2df1e34848,0x2df882b2b1168884,0x180e4b88db2df8cb,0x442e00b000b00b01,0xe00b6d2df040b040,0xcc2df903b4011241,0x11540220203b3b00,0x440b40b1e40b00b0,0xc2df953b00118b45,0x1108b5253b3b55d,0x777aff04df75458b,0x631f76093df275df,0xf847df872dfa52df,0xb66c2df9e1df9c2d,0x24040fb2df1c2df3,0x972dfc52df0b0062,0x3b5c2df5404947df,0xb375df77bcfdb760,0xd52df671f7b23dfc,0xb8afdba47dfa72df,0xc2df2c2df66c2df0,0x52df0b0062240400,0x10b47df55fb72dfe,0x223b7c2df5101,0x6c72df062df47747,0xf99c2df1db0c47df,0x40655f0c2df3c2d,0x60b60b60b0066224,0x2df666162df752df,0x7df747df6667cf77,0x2df1410c2df522d4,0x6fb2df3b612df551,0xb8b003b3b66ec2df,0x5566024c2df20668,0x51e070ea3df03066,0xf00a0a035007e3df,0x852df3030007b2d,0xc2df9b2df0300030,0xdfa1c2df52c2df03,0xa004c2df500722,0xe54df55e090a05a0,0x1e0909090908d500,0x900bc2df50022909,0xf54df55e0905a0,0x91e090909090eb5,0x900cc2df50020029,0x671b1b767d2df5a0,0x1e6064df65c2df66,0xb4b76b58f744df6b,0x667d2df6f72df674,0xc2dff47df68b2df6,0x4fac2df66ec2df67,0x223e0503068c2df8,0xab2df030b00b00b,0xb10155a1e04c2df2,0x32181281202a3b03,0x8322fb4df8b1e272,0xb2b1812681e2a2a2,0xa2a22fc2df8b2222,0x43e02b42b2b08b,0xf40000e2b42b2e04,0x2b42b4904000d2d,0x104041010004002b,0x1456df2d2df2b2b1,0x111a7f11097f901e,0x12d2df0106204190,0xf097f3b7d2df0bdb,0x2b1e040003a7df55,0x35df41e02b42b04,0x211404040402c400,0x6d2df40222b42b00,0x575df0400490400,0x451f04403e3b3e0b,0x2055f1e3b5e1a7f1,0x14a7df11e3b1e0b0,0x461e3b1e13e3b1e,0x4de2df4036cb282b,0xf082df1b7df262df,0xd2df1db057df1e2d,0x8d2df99]) (by decide +kernel)
def n25_d7_9 := decStates xRoots6 wBank 10 48 [0x30be02400030fe,0x7c050585f0183f00,0x278210b0be0002c2,0x5f0641617c19058,0x34f70042c2d80e0b,0x8003b1ee058005,0x5772bc0100c763c8,0x684e8043295e0b,0x3e8e87e004342dc0,0x17c009105b86cbc1,0x3149f8ec7f04488,0x409fc0098a5b80,0x2ccbe0c8b3278090,0x20a16e00c785b864,0x3d27c0a0f4bf00,0xa1c5b8021e96e0,0x7f0006a2fe3d1fc,0x38f63f8003d97e35,0xacdd004000acf,0x565f8061597e020,0x20acaf1d42b27c09,0x41595e0b8565788,0xcc2b2dc890acb70,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_9 : LevelN true n25_T 7 n25_d7_9 := n25_g7 (decHints n25_P 1505 [0xf1dbbe1df1cd2df6,0xffd2dfed2df9ee2d,0xdfea7dfae2dfec5d,0x43ffa7df971df8e2,0x72df4cd1df4262df,0xad2df5e2df175df5,0xdf94f36fc2f547df,0x6e2df1be1df11bd2,0xe2df911d02df0edb,0x561df1f2dffe2df4,0x85df385df99422df,0x3b7dfec5dfdd2df4,0xf2b7df2e2df661df,0xe2df385df36fbe2d,0xdf43fda7dfba1df7,0x6df3e2dff61df9e2,0x15e411143e11e463,0x94f0f2dfecf1e95e,0x1e94e19de1485df,0x101400d56df04404,0xdf9001e1db101101,0xdf0af2df09900cf2,0x2df11087f0111176,0xf1e343431901113f,0xdb35f2df10110381,0xf2df1b4f2df91133,0x1b3387f00991b1bd,0x31b0036af081f330,0x381df0440401b1b,0xdf9001e1db10115e,0x17f2df1e19900ef2,0x1e14004191011011,0x3033e11e41e11e4,0x9111dbde109091e1,0x41119119998f2df9,0xb8e103030303115e,0xdf99f2df91e1db1d,0xb1e92e19111e9ff2,0x31414171e47442b2,0x1414910104403033,0x45e1414004441e94,0xf09095e13f2df15e,0x17f2df5e1023f06a,0x3df1e61e92e195e,0x3df6203df2d7df63,0x8b8b4545003df610,0x182df362df0b5566,0x3df55b157df603df,0xb4775df1e453b50,0x5e1466f1e43e3b6e,0xe0b58b5603df1e3b,0xb1e13e3b1e11e3b3,0xa50990900a4ca1e3,0x2a99eb5aa164df8d,0x3dfa8d992ea9a9a2,0x4df6b4b1e66baa70,0x4df66b6b13df6ba2,0x8b2df666b1b6e626,0xdf6a03df66b666b6,0x366b03df6b66b903,0xe37b2df33fd1df4e,0xdf5e3513df3331b9,0x13df73331b3e39b2,0x33313df33ce1df71,0x330e1b213df1b1b3,0x331b331e1b333e0f,0x5b501100b000b003,0xb220bfb1b3fb55b,0x31b55ab2df033000,0x41b1b1e3e0f8322,0x309095e15e45e140,0x32b1e94e19de1020,0xdb500b4e033002b,0x70403b07b3b0b0b0,0x713df50007b000,0x272f880b57b7007b,0x27df0811180680b8,0xbfb84bfb55b5b54,0x2df2e8813df80b20,0x84b403df8db2dfcb,0xb44668684b4b332e,0xf831b339b38332b2,0x2b702b31b3813d,0xb0bbab5b5bab0110,0xb000700700204bb7,0x32e0e73df0857b07,0x13df02088007b1e0,0x7b0007b913df5a,0xb9c44e00b040b57b,0x43e040b110bfb09f,0xf1db0c19becf5440,0x5cd13df389b9e13d,0x41e14004836c13df,0x103033e11e41e11e,0x99111dbde109091e,0x2b111911999f13df,0x3030306112e42b4,0xb0b11db15c0b7e1,0x3b3b99023df95c3b,0x50b440b1e92e1911,0xb59fb450abab0500,0x45552e40b5b5b0bf,0xdf8ba4df82245544,0x85c4df2b4df82692,0xa8b862f8bfc2df28,0x8060b0b88228a84b,0x55b5b5227df08111,0x3880b200bfb84bfb,0xb033049c4df4b4b3,0x3df223df9823df4d,0xc4df0887c4df0032,0x88f73df84b00808,0x8523df8884b00308,0xc5df223df4b423df,0xe084b8623df4b4bf,0x84249440d2df0442,0x4080e0b40472df00,0xb110bfb99fb40b0b,0x8448623df4323df0,0x441d2df2e4554944,0xb0b0272df0084249,0xbfb99fb40b0b400,0x94448923df0b5b5b,0x11002b2b0772e07,0x4bb7b0bbab5b5bab,0x2b57b07b0009b020,0x23df70006cb22601,0xb0c2b002ad23df5f,0x5b0ab00011000c02,0x110bb0abbabab00e,0xdf0ccc4df5a22e02,0x3860c12bbc4dfb99,0xc133df0c333df83,0x18220c0c3e0033df,0xab5b5bab02b2b081,0x33df3113bb0c0cbb,0xd42f167e4df0e0c4,0x33df376df6993df2,0x2ab7f5b33df0d,0xf0700303cf4df09b,0x35008e3df51e010,0xdf001ba00dd3dfa0,0xa0007a7570007052,0xc2b015dfa05a000,0x3df3bf24df0bdb0c,0xfbd2df9b4115dfc3,0x229634df1dbb42d,0xb33df0ca1dfd33df,0x200a17df29e05,0xcf09b515df09b05a,0x3c500364df54e0f,0xf09b05a0a0020bba,0x64df54e0bc09615d,0x21e0204ba0eb5004,0x715df79b65a0a000,0x64dfcb768c1e7676,0xb7f7796c7663ccb5,0x15df09b03c0e6b3c,0xfa00ab53e0db09b8,0xa0a00204da00364d,0xe0db04915df09b05,0xeb900864dfa00853,0x5a0a1e020]) (by decide +kernel)
def n25_d7_10 := decStates xRoots6 wBank 10 48 [0x30042b2dc0b0acb7,0x147bc7c3f8121597,0x8400028dd004000,0x51fa01800051fa,0x74260000a3f40900,0x146e81c000146,0xed01000028dd1d4,0x1000051da0b80005,0xa3d4330000a3d40,0x2000147a816000,0x1028bd02400028f9,0x480517a290145e8c,0x28bb0040d028f70,0x6051de090145f92e,0x28af0c80a27c1700,0x515e2c0145798c0,0xa2bc02028af108,0x60145ba220516e0c,0x34028b73240a2dc4,0x1120516e1d0145b9,0x3028b705c33028e7,0x2051ce1f8145b81,0x2ec9b05c0a39c170,0x600806051e625014,0x5c26028eb0240a2e,0x51e61984c051e60,0x1098]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_10 : LevelN true n25_T 7 n25_d7_10 := n25_g7 (decHints n25_P 1671 [0xd1e7676a15df79b6,0x3cd64df3c7616c72,0xfb1dfb33df77663c,0x15df0114df0b1e3c,0x53e0c33df00b00bb,0xbfb00b74dfa0fb2d,0x79b5a020a500020f,0x77cd2df9b77d15df,0xf24e7d42dfc42df7,0xb076b6ba71dfe33d,0x2b415df09b2b6b6,0xbab00e5b0ab2e02b,0xbbbb00344dfa0bba,0xe4df5a0a0022b2b0,0x3df6a93df3101068,0x843df5101376df59,0x1a9df0118df00029,0x1001d4df0143df00,0x8dfa4e032f001017,0x7570117011170021,0xa0a1e0243dfa2e0a,0xf8258df312cb9df5,0x2df9bdb9df27543d,0x8df358df776df1dd,0x3df9c43df1db21d9,0x443dfbbf7a60df64,0xf187f9beb9df078b,0xb0e98df858df3a6d,0x4df29b279d43df1d,0xfa3e2827227722df,0xb9b29b2281e2588d,0x28ba002a2223a9b8,0x722828ef4df29b2a,0x222a8df8b1e27282,0x4ba220a8dfa2288b,0x2a2200a78b72722,0x3ff4df030a28ba0,0xdf51e010f0803003,0xed3dfa0035009e3,0x7a75707001ba0,0xc9df29b2a05a000a,0xf722722066df29b0,0x68df8b1e2792204d,0xa8df222a25d8b223,0x8b72997276df2220,0xba28ba002a2200a7,0x779b9b777fb9df79,0x77767f774b304df7,0x8df4b774bb58df6b,0xaa1e7c43df774bf9,0xdf76b6b5d343df77,0x2c9df29b70e6b001,0x28b22212db727222,0x222a8df1e2368dfa,0x2a2200a78b72117,0x771c9df79ba28ba0,0xfaf778db7779b9b7,0xdf8777268df6b777,0xe78b8b77db7781a8,0x76b6b0c1df443df1,0xdf2158df70e6b5bf,0x57df22543df223c9,0xf8b222121273df14,0xa8df1e2f68dfa2fa,0x443df211643df223,0x2a8b200a343df8b,0xba2558ba301df202,0x2df9b44779c9df79,0x3e7876df71179bed,0xba60df743df3e722,0xf09b70e6bbbf76b6,0xa2e0102b0100905d,0x1100082000af3df,0xb05df29b5a0a0002,0xef3dfa2e21218122,0x8ba2a220221171e2,0x112111e4c05df244,0x9204df9291e1db12,0x102971721111e21e,0x2d4df0401911911,0x12e019314df330b,0xfa000b28df50002b,0x20001002000a28d,0x3004125df05a0a00,0x143df92e8df4db30,0xf3b9cc1b1b9325df,0x404dd9df040943d,0xb101707010114004,0x99004d8df9001e1d,0x9091e10207310111,0x9b01997170111010,0x4df54e0808525df0,0xbba00eba00850066,0x5a0a00021e02020,0x54e0bc09625df09b,0xeba008d500764df,0xa00021e02020bb90,0xf09b725df09b05a0,0x500864df54e0166d,0x2020bba00eba003c,0xf79b65a0a00021e0,0xb1b779b77676825d,0xc667cb964dfcb761,0x4b3c96c94bbd6b73,0x7a71b7d43df1b74b,0x4df01e6b5d843df7,0x4e001f09a25df021,0xfa00c3f500a64df5,0x2e020201ba00c50d,0x5a020a1e0243df2,0x5b4e0808b25df09b,0x154dfa00ab510e,0xa11021e020204ba,0x10804c25df0db05a,0xdfa003500e5b1e01,0x11020204b900254,0xe25df0305a0a1102,0xab5b110011030304,0x900429dfa003505b,0x511002011020201b,0x4f25df09b05a020a,0xab410e5b4e0db0,0x20204d900b54dfa,0xdf040b5a0a11021e,0xb1e01100b00b035,0xf54df903b3400e,0x1102011020203b3b,0x9b135df09b05404,0xa00ab510e5b4e0db,0xe020204da00464df,0x5df09b05a0a11021,0xeb53e0266df09b23,0xa00021e02020eba0,0x7676335df79b65a0,0xc10e5b73c33779b7,0xc6677e64df6b7616,0x11778b737db37883,0xc04535df0db01e6b,0x3500e5b1e01109,0x2020c3f900a39dfa,0xf05a020a11020110,0x66df09635df0314d,0x586df53e0943df03,0xa50021e02020fb90,0x8d735dfa7da5a020,0x1ea7baa7da466dfa,0x5aaa7b1eaebebaeb,0x55aaf55dfa5a5aa5,0x11db121211428b8b,0x191012299594df92,0x835df2d4df40b191,0x424911100040b40b,0xdf9943df3b131311,0x88c33df3b3b99a94,0x85df543df01476df,0x935df7491219111d,0x11779717171e11e4,0xf01b191191117710,0x90005a6df5e0a35d,0xdf0357b007b00070,0x16a6df00111e0b35,0x457b007b00070001,0xf2df141100c35df0,0xf000107a6df10113,0x1df211193e10576d,0x5183]) (by decide +kernel)
def n25_d7_11 := decStates xRoots6 wBank 10 48 [0x4028bd13401028f3,0x7e0517a798145e99,0xc80a2f4320289d8,0x613014768880517a,0x5c00328bd9007f05,0x1b13ebd0fe009945,0x362fc000d8bf000,0x86c5b8061b17e39,0x10d8b3004362dd8,0xfe019285fc823f8,0x30001f3f4b01fc94,0x20f96e0003e5e80,0x1087f0040307cf30,0x7b90a3f8064297f,0x5c013c0b7004003c,0xb27a802000b27,0x4e70049c164f7004,0x8062c9e6300022c,0x1890caf0057b2dc0,0x5e812120007e8,0x2000bf0880027c24,0x38001ee578005f84,0x3dc01044003dc010,0x620004f81677000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_11 : LevelN true n25_T 7 n25_d7_11 := n25_g7 (decHints n25_P 1440 [0x7df141144d35df24,0x76df12229212117c,0xe191c06df1011229,0xfa8e0e1adf031092,0xa1e020110200d19d,0xe11e0100012e05a0,0xa00112ae0191e102,0x10443d4df405a110,0x701311e41e11e41e,0xa43df90111db1170,0x3df99111dbde1990,0x22e42111911999b4,0x175e120209212221,0x128e01e92e191197,0x6df5e05a10110001,0x43df22e02090004a,0x2be35df242b5a00a,0xbab5b5bab3e142b4,0x11122112220bb99b,0x172228c9df29b199,0x17223222a22122b6,0xa222a2227a78b721,0x40bf35df240ba28b,0x15b5b1124e14140b,0x2221112200fb99fb,0x32b119121119111,0x1001222e02b02b,0xabbabab00e5b0ab,0xf43df52e02040bb,0xe0573df30035a0a0,0x253df0207b1e032,0x1e07b053df5153df,0x7b00353df507b03,0xdf706cb22118057b,0xa653df5753df0953,0x4df2b000453df202,0xdf0bdb302b77f341,0xab55e03414df0853,0x65f52e02020a0a0,0xb514df0b5a200a0,0x100103853df00,0x54e02110fb0afb35,0xdf77f05a2020a0a0,0xf53003252df03614,0xdf223a31b353d70d,0x20a0a03351e0c57,0xf453df07b0a05052,0xd70df5078f20353d,0xb525ae70df5e70df,0x442b42b742ba22a8,0xb7ab3e1484911447,0x44df97bbabab10e5,0x188113026bbbb994,0xf4a9df2b015df191,0xb0c0c2b4d4df2d2d,0xbd53df3b034df0bd,0x79b072b415df79b2,0x79b9b6b2d2df9b77,0xe5b7ab070e2b702e,0x544df6b7bbabab70,0xc53df76b77bbbb77,0xf79b2b72e6b370df,0xb007009b002b415d,0x5bab02b2b01e79b6,0x2b2b7bb76bbbab5b,0x6b370dfe53df76b7,0xf97fed4dfcb9df1e,0x63dfdb1118317d4d,0xdf79bdbf7063df1,0x6b97f9b7779b2746,0x2181778d4df79b9b,0x711177282776b221,0x3df6b777db760df7,0x760dff53df337726,0xb760df6b9bf76b6b,0xb2c9d4df40b76,0xf4911a7f14114004,0xb1130e0b1e14cd4d,0x2c53dffb99fb10b0,0xdf99113111556df2,0x98f19111e85dff53,0xb835dfad4df40b91,0xfd4dfbd4df440b40,0xdd4df4911a7f1444,0xb993b10b0b113114,0x111656df88d53df3,0x10a5df063df99113,0xf742b91b21df1911,0x49114474442be35d,0x9bbab5b5bab3e147,0x1177991e17207bb9,0xdf004e4df02b1991,0x3002b32b32b463,0x100133e4df31b003,0xbbab5b5bab02b2b0,0xf331b37117bb1b1b,0xe1b33563df3363d,0x6b93df2d571df5b3,0x5cb663df5cb546df,0x5763df50b714df0b,0xb5fb2d550abab055,0x58b5fbfb55d74dfc,0x6c93df5b55b55cb5,0x3df55b546df693df,0xaf8b468df558b9a6,0x5bcb5b757df8b8be,0x78dfcb0e8b225b2,0xb118b2eb8df20e8b,0x55cb863df8b5b5bc,0xcb8b558bcb558b8b,0x59814df0b6e4df54,0xf6e5b63df59814df,0xe58b58b5fb95b16d,0xe4df40b5eb5558b3,0x144540b40b345df6,0x310b0b11148b4911,0x99b94df9b63df3b1,0x646df88763df3b3b,0x91111a5dfeaf3111,0x5c63df50b914df0b,0xab5ab65f055b005b,0x5fb5e70dffb000ab,0x350df1e5008b5b5b,0x9907baa9ec98b55,0xc3f5aab64dfcca5,0xf82ea7b0aa0a92a0,0x9004df1db217fd2d,0x3df7d98df458df27,0x112222e848487837,0xdf4b791188db8712,0x7872287994b4b304,0x728284b4bb58df4b,0xdf4b884b878273df,0x3df613df382dfba3,0xa2dfea2dfca2dff7,0xe02df873df1e088f,0x173df522df673df,0x3df4e5df043df380,0xdf973df00761dfca,0xa73df861df9cfb46,0x6071dfb73dfda1df,0x4df8c04df120b2df,0xf47006cb88284bb0,0x67dfecf892dff62d,0x3df289f04df4db08,0x992dfacf6036cbea,0x14df0b967df9e4df,0xdf266c14dfc12dfd,0xdaf6172df0b064b3,0x4df548077dfae4df,0xfdb66c63c1e03be1,0xb3df4df14df51f1d,0x92df0dc005cdc6c6,0x302000dc006d0dcb,0xe03007b5c55c05c0,0x1e0983df7b2e07b2,0x57b07b]) (by decide +kernel)
def n25_d7_12 := decStates xRoots6 wBank 10 48 [0x7128002fc230009f,0x5e090004f8ce0017,0xc003dc0200c003,0x6f802018007b816,0x1009000df0380900,0x1ee01012001de0,0x401024003dc0b024,0x30007782c048007b,0x7702c26000f70082,0x1e20017e0084c001,0x71d40027d880009f,0x5e13800579060015,0x3bc17000af108002,0x4010006787c01000,0x8f01002000cf03,0x16e260005b8300,0x4002dc30000b7294,0x48005b8740016e35,0xb000d70cc002dc8,0x1ce02016001ae070,0x4004003dc0202c00,0x6b81c008006b80,0x801000e7010010,0x2010007382c0016e,0xf302403000fb09,0x6e8b80013a008060,0x230009d0101c000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_12 : LevelN true n25_T 7 n25_d7_12 := n25_g7 (decHints n25_P 1696 [0x702004f4df033003,0x36e030007b757070,0x3df7b3e07b0a0505,0x1102157b07b1e0a8,0x3df2229724df1db2,0xbb9df4445df3087a,0xb02b1617be4dfecf,0x4c3df2879924df1d,0xcdc7dc5cdc036cb7,0xc92df7dc0dc9df0d,0xdcdc5000dcce4df0,0x35c5c887bdc6d7b5,0xdf143df5c5cdc5c3,0x6d6d05c35c01e5,0xc6d5c0e6ddc183df,0xf4df5c9df6545dfd,0x34df7bf1df794df5,0x73b6234df702df7e,0x79a3df8c3dfcf5df,0x6c9df6645dfc21df,0x7db7df1dfdb6f4df,0xdf76234df0b802df,0xdf7aa3df9c3dfdf5,0xf7c9df0b745dfd21,0xdf11c33df7f4df55,0x1902df11c53dfef1,0x43df3b334dfd12df,0xef5dff53df0e5df5,0x8df26f518dfac3df,0x6af4dfd92dfebff2,0x5c4d3df289b1e2df,0xaf2e2df30361a3df,0x752a3df7020877c,0xd734df8c774e2df6,0x3df75d3df67f7791,0xd776e2df630f763a,0xdffaf77cc734df12,0xb1f76cb76c1df6d3,0xdf101d33df7e2df6,0xdf643df9834dfe12,0xcb618df7d3df2273,0xe2dfc13df0248df6,0xfe12df45f1e33df8,0xf373df743df9934d,0xdf6c1df8d3dfed5d,0x2df691f348df6718,0xf91bb34df402df4f,0x5f2df6931df71b67,0xfaf1bb34df1502df,0x512106af6a31df73,0x4f248df0029c34df,0x89e34df1db0cecf6,0x11028080839d3df3,0xe03007b1e077b757,0x8700223e87b057b3,0x88b27e98df2004b7,0x8023208a4b4ba8b8,0xb44b884b008593df,0x1df111e79b79b749,0x69116c6cdb6c712f,0x6d5df777bb96766c,0x93df77bd3df7776c,0x76c6c6b601df76c7,0xdf7534df74b4b5e6,0xbb8e6c64df6763f1,0xb1b4b67d5df71b1b,0x6893df1b4bcd3df4,0xb9b71b666b701df7,0x634df02279b79b79,0x53c3cd64df3c7507,0x2200bba6763c6a3c,0x93df02dd3df2073c,0x99b973c3c6b003c9,0x9902279b79b9b77,0x7aeb577e64dfcc75,0x8df2004ba4b9bd6b,0xa76ba8b75d8b2785,0xfa85df702ed3df20,0xdf670e6b005da93d,0xc91df64df6b6bd03,0x6b0e3df67f71d6b8,0x766630f71d65a3df,0x665f4dfe92df7666,0xb1b6669b4b4b766b,0xf4b1b4b62e5df9b1,0x5c6d93df1b4b1e3d,0x71b4b4e1b66ec31f,0xb7c32df1b77b7b1b,0xe1b4b1bac2e1b71,0x1b1b6b1b71be93df,0x705b3df0775c5c77,0xf505c283df0582df,0xf77b5cec7b5a1fa1,0x507383df0060dfe2,0xba1f5a1f293dfa1f,0xdf01b7b7b83df6b7,0xb05055e5df000243,0xf50054f7bfa8df07,0x57b07b0a1f50f93d,0x847ba1f56a3dfa1f,0xe5bcb10110222e84,0x54df4bc83df98580,0x8b8b22004b94b4b3,0x84b0066028204b4b,0x79b79b749b44b855,0x5b614f1df11720f7,0xb754dfcb79ab160e,0xd5df7350df799cbc,0xcb774e3df77cbcb9,0x14df0c1ecb76f76c,0x2dfe58df662df0cb,0x83dfeb2df8a3df68,0xb50dbdb022657dfe,0xf83dfa2d52d0e5bc,0x4dacbcb954dfcb,0xe3df20cbcb8b8b22,0xbcb55cbcb0066025,0x66f1df7db7885e6c,0x54df676ab660e5b6,0x8366ad5df7331e6d,0xf78b1dfcb386e3df,0x222e60b60b1e62a,0x5012df0e5bcb5011,0x4df6093df3b112df,0x8b8b22003b3b6606,0x60066027e3df2066,0x9b79b79b9b766556,0x560e5b6507db0227,0xacbcb564dfcb7aab,0xe3df20cbcb22004d,0x749b41ecb0066028,0xbcb501102279b79b,0xb964dfcb798580e5,0xcb8b8b2200eb9cbc,0xb0066029e3df20cb,0xf92df766676661ec,0x8876203df666f4df,0x663e5df9b3369b66,0xdf1a3df38ae3df83,0x383e31e671f5c2c1,0x3737d32df371b755,0x3df3331b31b383ac,0x1b31b1b373c1df2a,0x4df1e79b79b769b6,0xdf7773e67f1df773,0xf77be3df7771cbd5,0x61c3af75c1df3a3d,0xfa184df5870df71c,0xd62df0b60b02f32d,0xdf61a2df792df666,0xa67df666bf4df7f4,0x93df812df1a3df22,0xdf20668b8b22336d,0x3665566006602fe3,0xf52a3df023003300,0x32df0b22df7be93d,0x51e07b0a05051e0e,0xc14df67b00557b00,0x882dfd68df962df6,0xfd93dffb2df9a3df,0x4dfb7f59f02f857d,0xf663df9afb91df83,0x2dfcb784dfcb3a3d,0xfb66022dff12df91,0xf343dfb95dfb85df,0x1c816df863dfdd5d,0xf3dfe68dfe93dfed,0x318df66b85df02f0,0x8dff51df5a3dfa2f,0x4df4d55df1cd4f83,0x2df178dfb62df4d1,0xcbcb0c2dfaa3df98,0x20f12f957df1a3df,0x2dcb2d45f11b33df,0xbcb784dfcb3a3df9,0x3df350dfc85df99c,0x2a3df1ecbed5df44,0x5df12f1f3df278df,0xcb91f418dfcb6cc8,0x6bec6bec6b6ec63e,0x1df6ba34df1e6bec,0x1cfd5df0e6b3e6af,0x6b2f3df6b6b66b0e,0xd1df5a3df451df0e,0xf6b60e1c6607f6b0,0x7af4dfac9df4845d,0x3df79794df1db0c1,0xe4df60baa3df763f,0x4df660b60b945df9,0xdf655f666bc9dfae,0xbf4dfab9df666603,0xdfbaf11d53df8866,0xa12df111aa3df763,0xa3df3b222df122df,0xf333b3b66c94df69,0x16dfeafff5df063d,0xdf66384f3df83669,0x61af938df66ad038,0x3350330330302e36,0xfa3df030e1df2e35,0x1b7b3531b3df3507,0xa3df01b7b1b0b3df,0x1b330305053000d,0x7b07b03502b3df50,0x105df7372e351b35,0xb9b39b33513df2e3,0x33509b9d3df039b1,0xf39b03033a1b1ba5,0x33b3df34b3dffd1d,0xf0733b3df31b331b,0xdf205df7c3df7b3d,0x7b2df0e81df3305,0xa31b35335038b3df,0xf02e1df07cc3df70,0xde1df07fb3df9b3d,0x32f532fcb3df32f5,0x3300da0dab3df0da,0xdfa032f50db3df50,0xda0d02e3df0dbb3,0xda032f50eb3df50,0xa32f50d1b5a0d0]) (by decide +kernel)
def n25_d7_13 := decStates xRoots6 wBank 10 48 [0x3000dd01023000dd,0x6e8880013a0200,0x334390009d010090,0x58006a80801000,0x34b701001000d501,0x430fe0190c5f8028,0x44c184b700c612fc,0x78223097a008c25b,0x44148bf4407d4407,0x2291ee008a45bc,0x713c242be451fc0e,0x641216e2689e121d,0x624242f401090b73,0x227848568221217a,0x48242d44d13c243b,0x3ea263f8021216a7,0x44c330b70887f44c,0x78032316e009985b,0x1628b79207f91c7,0xfe008b85baf83f8,0x7228b71e88a2be49,0x7f250fe009145b98,0x1801]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_13 : LevelN true n25_T 7 n25_d7_13 := n25_g7 (decHints n25_P 1918 [0x30030303405df030,0x2e07a75707010f70,0x3dfa003500de3df5,0x32e0a1e01ba003e,0x3105dfa00a50055a,0x505df0331b000303,0x3df70f1df3f3df30,0xdf39c3df602df79d,0x3df333d22df1b8c3,0xdf1b1b334f3df3ac,0xdfa1b1ba533538b3,0x1b330306c3df35c3,0x3030303301e31b33,0x7dc3df01e353353,0x531d3df3533e1df3,0x1b7b1bfc3df1b7b3,0x3d3df50030032f0,0x330305057b07b035,0xf3f3df3351b3501b,0x9d3df3d13df33c2d,0xbe2dfae2df8d2df3,0x707113df4d3df,0xf5d3dfb80df6d3df,0x710f142dfe22dfd3,0x79b3dfb80df7d3df,0xc8d3df5760ffb3df,0xa35b80dffc1f3dff,0x3df7bc3dfad3fd3f,0xe31ed3f73060f0cc,0x33505df30e62df2,0x9b4d3df04e35335,0x3df1ba353ae3df35,0x503942df31ba1b1e,0x3df0a0a0350fe3df,0x53351b3503001c,0xb71b9b1b1b303035,0xe1b1c2df1b8c3df1,0x1e3df1b1b6b1bec2,0x75d3df7213df1b1b,0xacbe3dfac1bee1df,0xdf432df70e1bac1b,0x1bac0f3dfac1b242,0x6b551df0e3df6bac,0xc1b79d1b1bab3df7,0x1e1bacac1b2f3dfa,0xb3361df71bac1bac,0x32c2df39c3df3739,0x331b31b3003df3fc,0x3df7313df33ae3df,0xfac1b333fe1df76d,0x532df7ac1bacbe3d,0xf3dffc6b3df342df,0xcac1b35f7c1dffc1,0x1b7fd33cb3df71ba,0x1bfc33ac1b0eacfc,0xf34b3df3ac1b3ac3,0x34f3dfac3df0562d,0xa31b353fc54c2df0,0x3df0e0f30fe3df03,0x1f3dffc50a91df7d,0xf3dfacab12df5fc,0xf632df732dfacaac,0xb3df0a0a0335442d,0x5aac5acfc50dd00e,0xac0a5e1f00ce3df,0xdf5272df0b50baca,0x501105556f3dfa82,0xfbcb5fb2d555b5b5,0xb5525cb4e505b5b6,0x1605df805df2b05c,0x3df006df70c1170c,0x110222e82b02b8f,0xbb4b4bbbab5b5bab,0xf3df224b4b220116,0x170c02b04b884b87,0x8080049f3df0701,0x7b0905b5b101100,0xb00207b005000108,0x2df0472df0b00b57,0x5b50111e09f3dfb8,0x116fb7b0fb05b,0xb02b57b50207b005,0x7b1e060088000802,0x6e42b42b57b0020,0xbabab40e5b7ab011,0x26bbbb99944df97b,0x4482281e95e400,0x3df99444db0bfe49,0x4900fe48228999bf,0x87017ce2df61e94e,0x110222e60b60b832,0xb6fb66fb55b5b50,0x1e622668b8b2200b,0x5df2a2df147df0b,0x8082b02b22200b6a,0xbbab5b5bab011000,0x207b1e0406bb7b0,0x99799b9799b957b0,0x74dfcc79ee5df997,0x4b7bb99150df9770,0x97cc9ce5df99774b,0xff3df74b4b7996b7,0xf9b6b6be4f7150df,0xf99216df99cc9c7d,0x49b4749b4e4fd06d,0x6b79ab11db117117,0xdf88cb4d977074df,0x6b911db7db117350,0xb6b6bdb711788797,0xe5b5e1412e40b40,0xf9ff3dffb31d46df,0xe10026fbfb99284d,0x395df22273df1e95,0x84447474441192e1,0x4141148899b49b44,0x2b491e482281e914,0xb49b4484447472b4,0x81e9144141140699,0xe9799b9490044822,0xf9974b94b96b97d6,0xdf97504dfcc9ce5d,0x4b4bb58df7999150,0xf99604df99895df7,0xdf79065df96b150d,0x4dfcc99a3f4b9b18,0x4b94b96b150df970,0x1e9fe7df9974b4b7,0xdf4b4b999cc8c7df,0xe94b999116df9d06,0xb465df996b2e9cc1,0xb44114749b4a3f94,0xb11784849494db4d,0xcc97504df6b9111d,0x191911db11db7887,0x9cc0edb91db81db7,0x42e11e44b9897887,0x99c46df6e15e41e1,0xf22273df999604df,0x2b1e94e19ee1395d,0xb5b5bab3e12e42b4,0xe95e10226bb99bba,0x45e11e4191182281,0x9de182281e95e15e,0x2b82b82b881e94e1,0x101812b2df1b2df8,0x282573df4b4b2220,0x80e5bd04dfab0110,0x73dfbb4b4bbbabab,0x80808e04df010165,0xb2df08008048084b,0x11020007b0051e03,0x18007b0915b5b50,0xb00b3057b81e082,0x54e034b2df030b0,0x10165f0020007b0,0x160fb7b0fb05b5b5,0x57be66df0500110,0x5b2df030b00b00b3,0xf0020007b0052e03,0xfb05b5b50110165,0x5005b5b05b60fb7b,0x110121632b22b57b,0x2bba2bbab5b5bab0,0x142b42b3a2202b2b,0xbab5b5bab1e1226e,0xb191e10022bb99b,0x5b2e1021e10140b0,0x1110202fb90fb15b,0x2b02b255df032b5,0xb1e0da3df21e0101,0xfa0bbabab00e5b0a,0x4020bbbb00a44d,0x1e0330b00b305a0a,0xb5b50110002b3df8,0xb0b0fb7b0fb05,0xf09b2b0057b500b2,0x220009b002b415d,0xb00e5b0ab002b02b,0xbb00b44dfa0bbaba,0x5a0a0022b2b0bb,0x9b0bc09925df09b0,0x4df52e023e022000,0x2020bb908d50017,0x435df09b0005a0a0,0xe023e0220009b004,0xd900174dfa00ab41,0x40b005a0a0020204,0xb1240004000b2c0,0xf90fb341e02000b1,0x402020fbfb00384d,0x35df242b74540404,0x222b12b122e42be,0xb99bbab5b5bab011,0x32b490094442200b,0x5b0ab4e01010302b,0x110bb0abbabab00e,0x5a200a00014df502]) (by decide +kernel)
def n25_d7_14 := decStates xRoots6 wBank 10 48 [0x52fc75034bf0747f,0x1a5b82e0695e8901,0x1787f0040d2dc330,0x5b802c196e390fe,0x70bf0241c2fc0127,0xe16e01038579e20,0x64b1fc01070b702c,0x382257b123fc983f,0x7a044af008112bc1,0x980896e0c022578,0x702c112dc33044b7,0x5e1f8225b98e0896,0x2fc1008cbf008a72,0x65b85c1195e01846,0x3c7f004232dc7708,0x3f8064a97e370fe8,0x41700caf0407f254,0x2002019ee0100657,0x18110af134442fc0,0x22216e1f8885b8,0x7008092bc04024bf,0x2e1315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_14 : LevelN true n25_T 7 n25_d7_14 := n25_g7 (decHints n25_P 1587 [0x509b015df0007007,0x27a9beca59b370df,0xab02b2b02b72b772,0xb7bb9becbbab5b5b,0xec370df114df72b2,0x2b2427349b74241e,0x7007729b349b77,0xa54c4c509b325df0,0xb1b09077227a9b4c,0xc4c50990f85df9b1,0x314df7227994ca54,0x70074c7d1b4c4c,0xc4ca59b2c509bdb0,0xdf9b3301077227a4,0x4c915b5b50110095,0x41e4c44722794c,0x4835df440003a2df,0x4249492e46d2df04,0x8df340b10b1677df,0x4030e0b40195df15,0xe28dffb99fb40b0b,0x4c7f49444f46df22,0x249496e424749b49,0x1105c9b2b12b174,0x7bb99bbab5b5bab,0x2231b3e049944472,0x5bab02b2b0330101,0x7117bb1b1bbbab5b,0xe1b33614df3514df,0x45df4440b40b5430,0xb5b0b5b8b2e42,0xf95fb000abab058b,0x48b525fbfb55484d,0x5df44544a2df4544,0x5b0b5bb77df2e434,0xb0b0a95df468df0b,0xdffb99fb00b0b400,0xdf9444446df22d38,0xb1619b8de2df6845,0x38de2df36d14df02,0x6545df767683019b,0x34df9b64b66766b6,0xc14df1b8e67af9be,0xf66645df76766ec6,0x9bdb9b686676303d,0x14df35e65b5b6bcf,0xacf65a2df66669fd,0xdf666945df745df6,0x5b501100b20b6577,0x600b0b6fb66fb55b,0x2b02b0880008001e,0xb0bbab5b5bab0110,0xb44457b000406bb7,0x84449b42b42b42b9,0xb01108842b12b141,0x26bb99bbab5b5ba,0x84447471e4900440,0xb01108842b12b141,0x226bb99bbab5b5ba,0x1b0001b000949440,0x90a05052e09b007,0xb61b66657b000207,0xb2e6766b66a45df1,0x664b3e61b9b1b9b1,0x967d6e14df1b4b1b,0xdf01b7a2df01b000,0x9b00977df1b00b45,0x209b090a05052e0,0x770007000957b00,0x5053e05b3df5c00,0xf200ec8df7007b0a,0x8000457b000a9,0x5b5b50110080088,0x57b0b0b020807b09,0x9b007300030004,0x707b0915b5b5011,0xb36366657b0b0b02,0x9b39b32e676db66d,0x66443833e65b5b63,0x300c45df03030004,0xb5b52e09b00a77df,0xb0b0209b07b0905,0x79c0009c000457b,0x905b5b5011005c0,0xc657b0b0b020707b,0x3c6b66b6d45df6be,0x74dfcb6b68c6b676,0x7663c6c6b663ccb3,0xe6b024df3c124df,0x303c3c224df6b3c,0x4df3d24df2b7b3df,0x8b3df2bf45df1bc2,0x24df3b134df0bdb3,0x1b355df0c24df05,0xe0bb3df25e0f81df,0xa80df500474df53,0x5a020a002020bba,0xdb03455df0d24df,0xab52e0db3df25e,0x20204da00474dfa,0xf0e24df0b5a020a0,0x524df00b00b555d,0x52e0eb3df21e0101,0xfbfb00584dfa0fb3,0x282b5a020a501021,0x7010122b22b755df,0x5bab0110220c3df2,0x122010bb2abbab5b,0x32b008ba20202a22,0x220003002b255df0,0xb1e01c3df21e0101,0xfa0bbabab00e5b0a,0x1021bbbb00f44d,0x2bf45df5a020a350,0x2b2e0694df5c3df0,0x2231b002b255df73,0x2b0336c3df830101,0xbab1b1b3b24df2b0,0x221bb1b1bbbab5b5,0x3f45df0300331b1,0x18223a31b3533500,0x2b0337c3df83010,0x5bab1b1b3e24df2b,0x1221bb1b1bbbab5b,0x855df0009090031b,0xf258df09071b9929,0xb999a94df1e9295d,0xcc929791b9a59951,0xf67d2df1e6a45df9,0x6a1adf6955df7d2d,0x1b71b263df163df7,0x34df66206df106df,0xdf894df66c94df63,0x1df844df6b1e6c51,0xb238df7138df6be5,0x6434df7fbf4bf8f4,0x31524dfac3df0b00,0xfac7df3101b24df1,0x700901171207ec3d,0x55e00d3df700a1e0,0x2d8df7007b0a050,0x700457b0060df20,0x10002d3df70051e,0x7007b0915b5b5001,0xb00b0357b1200db,0xd3df568df0051e03,0xb05b5b5501010003,0x57b1200110fb7b0f,0x70df17d3f20f2df3,0xc2df794df1017058,0xdf6e34df6e13df69,0xdf71f2dfee2df9d2,0xf004df7de5df7c43,0xcde5df1b4b1b304d,0x8df6b6b1d834df76,0xfcb934df6795f7c1,0x68c1d6661dcb784d,0x95f4b3d8df70d8df,0xc09091da34df1b4b,0xf093e0cf2df0900b,0xa05059093e0858d,0x1df2004d8df7007b,0x57b0e3]) (by decide +kernel)
def n25_d7_15 := decStates xRoots6 wBank 10 48 [0x7060262bc02098af,0x63798c3786a1315,0x1086f09c6f1606f2,0x60202e579820b95e,0x3c5d008af5f4172b,0x378080115e1f0045,0xaf0b86f1e86f13c,0x196e020745b80817,0xb2dc170cca70103,0x17e5b8040594e020,0x7004b7010772dc01,0x2e0094e1c8025ba0,0x80129c60004a70,0x612804539360b94e,0x100100cf30044a2c,0x3f0146417d268fc0,0x142f80a050be320,0x8285f0000a17800,0x17050be084142f81,0x60a17c250285f1,0x6098142f8c0050be,0x20a16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_15 : LevelN true n25_T 7 n25_d7_15 := n25_g7 (decHints n25_P 2131 [0xdf2df1b1b61b61b6,0xdf1b71e1bd43df1b,0xdf1b661b1b61bc34,0x1b1b3d8df71b6d51,0x91bd34df1bb5f4b,0x59e0ef2df090001f,0x2d8df7007b0a050,0x23df9957b049f20,0x91b9991bff2df1e9,0x79911f96b5e91b1b,0xcc939ff9f99e40df,0xa588508808008999,0xa05051e08228a88,0x674df5080208807b,0x54b852020a0a0850,0xe11e4a22a8b525a8,0x17776c1e95e15e45,0x9901b002e94e19de,0xe07929a9bc959950,0x658df7090a05051,0x50874df50495df02,0x4df8d5909090908d,0x6a22a8b525a8d598,0x64b3e61b71b702fe,0x66a74df661b4b1b6,0x76b461df044df6b6,0xb7e6a84df6674b4b,0xc509bf24df070071,0xe07227a9beca53c3,0x203c07b0a05051,0x20a0a03c50b74df5,0x25a3c5b84df3c520,0x855df6b6ba22a8b5,0x9076b6baaa9a9bc,0x994cc74df595df7d,0xc4c194df7d4c9090,0x97227994c54c54,0x60df1e0ed3df201b,0x2a00a50055a3e05,0xfd3df26ba4b6b929,0xdf2090804df2722,0x69dfa8b90901e256,0x2a222a8b5258b8b4,0x66b1e6955df6b622,0x6f74df64b666b66b,0x8f844dfececc44df,0x1b8e6294dfec6ec5,0xfc44dfac2df894df,0x844df6123df6903d,0xf03dfe03dfc03df6,0x4df904df7996b6b,0xf67fd16df1b4b1ba,0xf4f6b024df1d084d,0x61dc84df0e6b6c6b,0x61d6e84dfd84dfcb,0xf79d8df99f4f8ccb,0x1b30f4b37f4bad8d,0xbac4b1ba4b1b61b6,0x71b1b71b184df1e1,0xb67b1b1b61b61b6b,0xd6e9799b91b4b761,0x5df9974b94b96b97,0x79996bbd797cc9ee,0x9895df74b4bb58df,0x96b150df99284df9,0xdfcc994b979165df,0xb94b96b150df9f84,0xdf1b00bc974b4b74,0xbc9a55dfbc907a2,0x92bc9a9bc95995bc,0xa05051e0877dfbc,0x95df020958df9b09,0x90908d50384df506,0xa8d5094df8d59090,0x1b001ba22a8b525,0xfa51b1b501b134df,0x1e04b221ba1be44d,0xfa83df707b0a0505,0xf00cf202e3dfa58d,0xdf50584df50795d,0xa80df52020a0a0a8,0xb525aa80df5394df,0x3df201b001ba22a8,0x55a3e0795df1e03e,0xb00b0cf02a00a500,0xa1014e07e3df2030,0x402a3b03b5b05b55,0x1014e09e3df20300,0x702a0095b15b55a,0xda59bcc509bcc070,0xa05051e07227a9b7,0x5df020368df707b0,0x20a0a0eb50eb5099,0x8b525aeb5ebeb520,0xe3ac83383636a22a,0xb7337bc1df870df1,0x1b6365b65b6531b1,0xdf6234df6769b638,0x6ec6103df6cb66c2,0xdf7b34df7765c66b,0x671c1c6cbcb1cfe5,0x84dfcbf14df7771c,0x4df6bcc1dfdcfcb7,0x3bfb09df76bd7ff6,0xb6cb1c6661ccb1c7,0xf0b5994df761c1cc,0x50005b05b50b574d,0x5ab0ab055ce3df8b,0x684df380df5fb005,0x70df5b525bfbfb55,0xde3df2030035258,0x2a00a5b05b55a7e,0x68df1e0530b00b03,0xb510105000ee3df6,0xfb5870df57b5b05,0x5b2005b5b0fb7b,0xf20032200c55df03,0xb55a101052e0fe3d,0xf00902afb0fb5b05,0x2df09a94df90192d,0x29a9c74df95995cc,0x90a05051e0467df9,0xdf020f68dfa93df0,0x90909090ebeb5c95,0xa95959026df5eb95,0x4df95292df559a22,0xdf95995dc2df59b9,0x7df98b9803df9e74,0xebb16df554d3e556,0x8b5078dfc93df595,0x59595ebeb5d95df5,0x959665df5eb95959,0xe16df8b8be38df95,0x4df6392df6e14df6,0x2df7c2df6c94df33,0x74df6503df6cb6ec,0xdf6ee8df6a03df6f,0x1dfc34df843df367,0xcbcba63df0f5dfd9,0xf1c6d1f1c1ca16df,0xf666b95df59f184d,0xdf951df084df124d,0x4bfc09df818dffc1,0x84dfcb274dfd66df,0x8dfcb161df061dfe,0x61c1ccba41dfcba3,0xcca6b7b7b6be55df,0xdfa8d194df7daa8d,0x6bb50df8dcc8d703,0xbeb7baa7b7ba6baa,0xdf6b7b6b7bebeba7,0xaebae95df7baa678,0xbebaebebaa265dfa,0xa469dfaa0eeb1eae,0x6b67d66baa6ba27f,0xfec68c2df6434df6,0x6cb6b03df6b6294d,0x4df6b6b6ec6013df,0xb4d1c1c1f5df6bd3,0x1e6b1c6cbcb1c666,0xfa51dfc84df224df,0x4dfcb424df6bb51d,0x6b2d1df1d1dfcbe8,0xc1c6666b6bfd09df,0xe4cb6cb1c6b664d1,0xe95e15e41e142e11,0xab1f95df227a3df1,0x1e94e19be1ab111,0x5df030b2231b551e,0x34f3df8330b00bc5,0x1b1b131694df551e,0x81b3b33b131994df,0x1e95e15e45e11e43,0xb01e94e19de18228,0xa4df54e02b082c09,0xa00f94dfa0085000,0xa0a00021e020204b,0x88a5885088080085,0x7b0a05051e08228a,0x501a4df508020880,0xa854b852020a0a08,0x5df29b2a22a8b525,0x4df8b1e2722448e3,0x229b4dfa2283220c,0x38ba2a4e231e24ba,0x276b4df222833e83,0x4b7a83881c4df873,0xf2334ba4b4bab4df,0xb4ba8b888b277a4d,0x4df3a5df832823a4,0x821e84b884b8784a,0x2828a88a8b888b28,0x4df88b276a4df288,0x4b8a4df4ba88b89a,0x4df8b283a5df84ba,0x5a4df2a2a288b2aa,0x28ba88b4b88b2822,0x6863384ba282a8b2,0x329b3238332b2b44,0xba4df322831b3a1e,0x2828755df28231b3,0x3e25a4df27273228,0xdfa2283222c4df8b,0xa2e2a1e24ba22bb4,0xe27227328228828b,0xa2a283223c4df8b3,0x222a22ca4df8b2e2,0xe2732722382828ba,0x8b3e2a224c4df8b3,0x2b8ba282e2a2a232,0x84b0221e808082b,0xf82b4df338837372,0xba38834b4b885c4d,0x21b4df8fa4dfa4b4,0x4b2228284484b828,0x83b4df1e83737228,0xa38834b4b886c4df,0x1b4df80b4dfa4b4b,0x7df3383884b88282,0xdf222323287df3d7,0x3a2e37b4df3737a4,0xb382324b4df7331b,0xf2c62df8ba4df831,0x327df286c4df3b4d,0x228a84ba8b862f8b,0xf8b2f91df7b4df28,0xdf080dfa8b62f62,0xf22aa4df4a4dfa08,0x2a2888b5a5df6a5d,0x8b080df62f8b1e2a,0xa22a8b228ba080df]) (by decide +kernel)
def n25_d7_16 := decStates xRoots6 wBank 10 48 [0x60742b2f8110f4be,0x1a000147e01a1597,0x340a3f81d028be0,0x47b02e0681477006,0x40d028f60cc0d02,0x517c1301a051f40,0xbe0980d028fc048,0x79fc091605f0bc65,0x7e0341f2f8030341,0x220f97c018220f9,0x607cbe0380307cfe,0x5f0060883e7e01,0xfe034002f81d0,0x401822001fc01838,0x3803000de0480027,0x4517c07006291fc0,0xbe00c11228fa034,0x81a7f03a3f00645,0xd2f811034be00c1,0x1a5f04c0697c018,0x4034be1d40d2f80e,0x1a0697c8901a5f00,0xcc0d2d817034ae1,0x5f0bc3f0020696c,0x44f6938112f80307,0x8060]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_16 : LevelN true n25_T 7 n25_d7_16 := n25_g7 (decHints n25_P 1731 [0x1e2b008080008,0x20007b2e08c4df8,0x2df002b9b00057b0,0x2df500815df50010,0x2dfa00515dfa00e4,0x89b0005a0a0020f4,0x400135df500ccf00,0x4c900725dfa002c,0xdf7225a0a0002002,0xdf8b1e29b2742c05,0xfa22d60df8b222c9,0xf222460dfa220c9d,0x2447676df222ef4d,0xa002a227200a78b7,0xb9b002c9b1e0a28b,0x6df500915df51e02,0x6dfa00615dfa0048,0xa0a00021e02020e9,0x4df9325df4db32b5,0x5f5df00bc9b0002d,0xca04c500235df500,0x5a0a00021e020204,0x506f5df00db9b000,0x4ca00235dfa002c,0x5a0a00021e0202,0x6df507f5df000b40,0x4c900635dfa0068,0x5002d4df021e0202,0xa6df0040005a020a,0x5df7b000b35df509,0x57b007b3e0700a3,0x5c00255df2f9df3e,0x9c40050adf5003,0x20206d900af9dfa,0x5a0a1e01d4df22e,0x4e022e08a6df1e04,0x422b2e49003d4df2,0x441e292a9428b424,0x440778ba222a1e2,0x7427976b947db400,0xd4df007776b075c0,0x6b775c0e6bea1df5,0x44ad4df044402b6b,0x976b947db4044000,0x6b7db44049b07227,0x9d4df779b6b00777,0xbd4df070441e6b7c,0x52e0772b2b40404,0xb07b00707b1e077b,0xf4856df224d4df57,0xf7dd4dfab5df7d4d,0xf5c4e72b2b4407ab,0xdf7776b7db44956d,0x5df8b5df007778d4,0xb006b6b7ccd4dfbb,0x6df4a9df001e41e6,0x4df1e49949b49b75,0x22494794449444fd,0x5df115df709b79b7,0x15df75102df077d1,0x7af02df577a15df2,0x622dfa77715df6b,0xcf4df2076b2279b0,0xbfa1df7e4df79b02,0x49b72270e6b006b6,0xccf074935df4709b,0x792c477335dfdb74,0xb7004c977825df6b,0xdf8b27eb9df29b79,0x4df20a76ba8b7d60,0x4df79b8a5df702ff,0xe6b006b6bd60df8e,0xdf77d9f845df2b70,0x5df766545df6645,0xdb4704879e4df671,0xf0700773ba45df0b,0x4df082f63f77ae4d,0xc7ff1df079f4dfde,0x71f4dfc60df55c75,0x7fe4df6d7bc60df5,0x5df0001d4df06d7b,0x81df70d9df073f,0xf006d7b6d07b0505,0x503f4df50dc0ce4d,0x57b6d06d7b0c60df,0x7b5c6d7b55cc60df,0xf4df227b6d56d6d5,0xb02df74d4df7aafa,0x223365f4df66f4df,0x6df78d4df7d4df7,0xdf6602505df20664,0x5c01e6bf4df67f4,0x1e6706d5cce4df5c,0x7a05df22702b647,0x435df51e040025e,0xc900925dfa002c40,0xa00220009b20204,0xf5031e09b09b005a,0xb45df7b000c45d,0x1e02b2b57b7b009b,0xa55df9000341e02,0x7074942040040020,0x20707b0a05052e0,0xb315df509b015df0,0xdf507227a9beca59,0x15dfa00b1df50b15,0xdf52020aa61df0e,0x25a171df5c15df27,0x2b009b2b4a22a8b5,0xe09b0025df04049b,0x41e0772b2b0409b1,0x7b00020707b09050,0xb9df04072b2b57b0,0x299000409bda5dfc,0x1e49444835df1e42,0xdf4e044942474949,0x6df007c09b400eb9,0x35df4000d56df0c5,0x9090404040400c,0x74900af200dd9df7,0x5df2722df4df29b4,0xb2b2bcb5df2020b0,0x2702415df29b2229,0x8b4248ba40402a22,0x2ef4df272744a929,0x60df2040c05df272,0x40002a227427276,0xa9298b4248ba4,0x7660df1e0ff4df2,0x950045a2e0a0070,0x22005df29b7702a0,0xcb5df2040e05df27,0x402a22272229b22,0x422a9298b4248ba4,0xdf4040c05df47222,0x4256df447c49b416,0x9444d35df44356df,0x94492e49444020,0x5df00a35df000707,0xc9df707b0a05055f,0xb325df0ea5df0200,0x27a9b4ca54c4c509,0xca04c50635df5072,0xf4c52020a365df04,0x22a8b525a4c5735d,0xdf00b35df000707a,0x9df707b0a05056f5,0x9bdb0fa5df0202c,0x7227a4c4ca59b2c5,0xa4c04ca02c502c50,0x525a4c54c4c52020,0x409d4dfa22a8b,0x4057f5df00c35df,0x3c9df8e4df07b09,0x4835df400b5df02,0xf94c4c95445475df,0x2c2c4156df225a9d,0xd35df4044c04c40,0x454544c54c454a4f,0xdb42442449b7a929,0x7228c9df7976b947,0x949bdb424423b5df,0xf35df44722799b7d,0xf9145df491b1df44,0x45df9442424b61d,0xa9298b4249271df4,0x506df7ed4df72b2b,0x5df015df9b09b09b,0x45df662b2b660741,0x7ea9df1e6945df67,0x44884744667531df,0xe4229944f05df49b,0x2e00b0b492b2b481,0x575df4e07c9df004,0xb203b3b04002c40,0x4ca9df40401e3b1e,0x3b3b]) (by decide +kernel)
def n25_d7_17 := decStates xRoots6 wBank 10 5 [0x8cbe00403044f2,0x7c020205f0203f02,0xe4032]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_17 : LevelN true n25_T 7 n25_d7_17 := n25_g7 (decHints n25_P 218 [0x40fd4dfbd4df0e0b,0xdf1e3b0405706df0,0x5df0c0f0bc9dfae4,0xf040835df025df4b,0x5df040245df5575d,0x55df0ad9df3e3b77,0x1e3b1e0b0d5ff7fc,0x453e3b419f4da9df,0x205df24e01e3b45,0x500455df5002b32e,0xa00355dfa003b1df,0xa020a002020dc1df,0x7b0a050507071e05,0x5df4c9df4f4df70,0x5df01b5df085f203,0x1df50555df5030f4,0xac61df0b55dfa02b,0x5871df055df52020,0x7227ad61df155dfa,0x5a371df5655df1b5,0x405df20a22a8b52,0x72e0a001b5df1e,0x85f02a00a50055a7,0xf5032e0505df2000,0x45df222e0a00c55d,0x2a05a00255df0f]) (by decide +kernel)
def n25_d7 : List (List Nat) := ((((n25_d7_0 ++ n25_d7_1) ++ (n25_d7_2 ++ n25_d7_3)) ++ ((n25_d7_4 ++ n25_d7_5) ++ (n25_d7_6 ++ (n25_d7_7 ++ n25_d7_8)))) ++ (((n25_d7_9 ++ n25_d7_10) ++ (n25_d7_11 ++ n25_d7_12)) ++ ((n25_d7_13 ++ n25_d7_14) ++ (n25_d7_15 ++ (n25_d7_16 ++ n25_d7_17)))))
theorem n25_l7 : LevelN true n25_T 7 n25_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n25_l7_0 n25_l7_1) (LevelN_append n25_l7_2 n25_l7_3)) (LevelN_append (LevelN_append n25_l7_4 n25_l7_5) (LevelN_append n25_l7_6 (LevelN_append n25_l7_7 n25_l7_8)))) (LevelN_append (LevelN_append (LevelN_append n25_l7_9 n25_l7_10) (LevelN_append n25_l7_11 n25_l7_12)) (LevelN_append (LevelN_append n25_l7_13 n25_l7_14) (LevelN_append n25_l7_15 (LevelN_append n25_l7_16 n25_l7_17)))))
def n25_x7 := toC16 n25_d7
set_option maxHeartbeats 0 in
theorem n25_len7 : 821 = n25_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n25_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 821) (nx := n25_x7) hs n25_cfg n25_l7 n25_len7 rfl
def n25_d8_0 := decStates xRoots6 wBank 10 48 [0x52c8bf11c7f93c7f,0x7e038925f9643f80,0x2747f0289d2fc491,0x61400c5f8100313e,0x7c84018bf21c062f,0x5f8f00317e3c00c4,0x9f01c062fc05018,0x317e7580c5f0f203,0x62f400018bf0280,0xc4f8220317e000,0x7018bf084062fc21,0x60317e2500c5f92,0x380627c26018bf0,0x40080c5b8080313e,0x7c11114bf050062f,0x413e140105f88a3,0x4082ec87020bf21c,0x28105f9080417e43,0xa020bf01c082fc0,0x417e000104f8,0x7330082fc61020bf,0x108105f8220417]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l8_0 : LevelN true n25_T 8 n25_d8_0 := n25_g8 (decHints n25_P 4026 [0x2b1e1f73df4112b1,0x5b1ab1e1bdbd112b,0xbb11191bb1ab15b1,0x95e15e45e11e4811,0x94e1900fe182281e,0x3302b330332b01e,0x5b5b35ab0140df3,0x301b3bb0abab355b,0x3503303003832bb3,0x305051e03222e353,0xf5030320cd833030,0xb352020a0a035092,0x8668a22a35253351,0x2df448668112df3,0xe33b81b3b0b330b4,0x23831b3a1e327323,0x11f383831b21f6e3,0x28268872f88831b3,0x5b8bab2166df2121,0xba824babb2ab35b2,0x3a382e323823e32b,0x831b3a1e32732822,0xa283280f8b283228,0xb223a834b831e2a2,0x732df409c00a22a8,0xb0b00db400b9c3e0,0xe050f40403b093b0,0x440040408400fd45,0xf400024041e0440,0x3030808884904006,0xb85ab09c80113df0,0xabb0abab845b05b5,0xf80081e4bb9804b,0x49492e408450f407,0x7b0905041e088428,0x840dd4008209d80,0x249844b944040404,0x83df9b00a9298b4,0xf72df003c007c400,0xc82df501382df00,0xb900782dfa002c10,0x4e080874f09b020e,0xc2fa00850031f5,0x21e061f2082004ba,0x3df8882b05a0a000,0xbf802b2b888018,0x5b5b85ab0240df8,0xf4b8abb0abab855b,0x8882bbbb8a80063d,0x8a88a58850880800,0x807b0a05051e0822,0xa085071f5080208,0xb525a854b852020a,0x12440df8820a22a8,0x1820b1f1e8288230,0x880a2a2528b58012,0xdf8080303800880,0x8a804ba085085071,0xa88a58850880800,0xa8f5007b0a05051e,0x12a854b85a0a0850,0x9b741178021bf071,0x11170774477771df,0x76b917db1271df07,0x20f33322379b3009,0x7028207a76ba320f,0x8f7007233279b2cf,0xe6b006b6bc10df8,0xda4df824591df227,0x9128b12112724422,0x322232728232292a,0x2710df222a2a28b2,0xa28ba2e2a2227228,0x2764df324ab1df22,0x12310110faf32342,0x31e23232320092a9,0x320a2a28322cd0df,0x2200223223223202,0xc1df386f3a23a002,0xf03a0f1e3c5f335,0x307b81b7b5335080,0x303303330ae0df33,0x301b30505012f000,0x1e35335033030033,0xf6f50030305051e0,0x3351b357b07b0350,0x3024df3836c1df38,0x533508404df0381e,0x306f333007b81b7b,0x1b2e32318f222833,0x3a1e327325e383a3,0x3b8f320a0f8331b,0xb7b87b353531b708,0x682b2b22b2b38321,0x2b2b33112df382b6,0xb0b330bd9f448668,0x1e327323e33b81b3,0xf2f5e32323831b3a,0x3f33383336f8331b,0x4428021b831b8730,0xdf822b905df02442,0xb0110622b2b22632,0x82003b2a3b0b28b0,0x832296f8b1e27232,0xf82820294f20a2a2,0x281f28222322f2,0x8ba002a2223f8b22,0x2b2b838882b1e3a2,0x1e35e838831e8688,0xb1e838831e894f88,0xf8388338378f3384,0xe37378834b82e381,0xb8385af8331b31b2,0xf2e834b831b4b4b1,0x85df242428268872,0xa3b20b38288b0b24,0x323823e323ba824b,0x32732882823a382e,0xb2833328831b3a1e,0x2e2f2a2a283202f8,0xa8b223a834b83282,0x2283df9b244ba282,0x12e20df228027c42,0x92df1205d723c021,0xa9128b1382df0217,0x22823b9f29b20092,0x28322c4f8b1e2727,0x2282224ba2263fa2,0x2a222001e23c8f2,0x88383df886a28ba0,0x86fd5df8ec2df866,0x24e8381e3684b668,0xa8388c6f8732789f,0x3334ba4b4bc0f4b7,0xb4ba8b888b27f1f2,0x87841fa0f83823a4,0x2483df88824b884b,0xed5df222822b62e8,0x882a824ba28b28b2,0xa8b888b28821e8ac,0xb2734f2882828a88,0xb29f4ba88b816f88,0x2b4f8b28a0f84ba4,0xb282253f2a2a288b,0x2a8b228ba88b4b88,0x2b339cf382b4ba28,0x330b04406686682b,0x5f3e3003b81b3b0b,0x3230083378f81e3d,0x2320831b3a1e329b,0x21b831b00368f330,0xdf53f7e2f82a9f8,0x1205d5dfdc0df2b3,0x7008a2a2528b5012,0x83cf08fb6f5c0df0,0x5086c0df094f046f,0xe0300300a84ba588,0xf5088007b0a05051,0xcfa0710df508c0d,0xfa060df099f060df,0xdf509c0df50060d,0xa060df0060dfa071,0x4a710df5060df4b5,0xdf29c422683df82,0x8b10110e43df22b3,0xf0df2820092a912,0x3f27273282282823,0x2832285f8b2e2005,0x22a1e24ba2273fa2,0x22a8b5258ba28202,0x85df822783df822a,0x2122ed5dffd5df24,0xa2a2528b5822280,0x27227328223820,0xa283222e0df8b2e2,0xb223202710df20a2,0xa820202a22ac0df8,0x4422883df824a28b,0xf222112822ec2df2,0x22292a9128b1240d,0xf2227327282238,0x282e2a22e5f8b1e2,0x2710df22a2a2328b,0x3df882ba28ba2822,0x5df118682b2b8898,0xe5df81121188821e,0x4b3b0b880bfe5dfe,0xb2223238d5f333b8,0x338373782e7f2884,0x4b4b8828f813f338,0xa4b4ba388386c0df,0x4b8828279f80d0df,0xb83df38e0df44b88,0xd0df01103f1f4433,0x1b1b91331356df35,0x233333f1e3833009,0x3b0f37300f1f2223,0x21cf7331b3a1e300,0x882b21b1b31b3823,0x2328b2e26882b832,0x32b2b822322b2a2a,0x3283e7f8236f3338,0x1e329b32888a382e,0x8b28332328831b3a,0x59f2a2a28323e0df,0x8b223a834b832822,0x3833328324ba282a,0x82a2a252350220ac,0x35335033030032b3,0x305051e0330302e,0xa035083f5033003,0x3351b350300e9f0a,0xf80b21b303035005,0x80f2c83df952dff7,0x1cb4f41f0b0b02f8,0x12d73df1e5f271f2,0x4e5df3e5dfac0df2,0x5df8b5b25b8b51f2,0xfba40f240fafb27f,0x203f868f8c1f83f2,0x20f8b23f2828f13f,0x23e0df28a84ba8b8,0xf8b288fb0f25af8,0x1fa40f40fa8b20f2,0xdff6fb8f83f2b4f4,0xc0df2a2a2888b1e3,0xb40f20f8b2a8f229,0xb66f224cf8ba40f8,0x2b88840fa240f2a8,0xf282483df383df88,0x8b82783df282883d,0x4ba824ba8288b828,0x8a8b888b28823e82,0x278e0df2882828a8,0x8288a4b4ba8b888b,0x288b2f7f8b28c5f8,0x4b88b2822a9f2a2a,0xba282a8b228ba88b,0x332b2b339cf382b4,0xb04406686680e2b,0x3e3003b81b3b0b33,0x35f0df81e3f5fd8f,0x3a1e329b32330083,0x356f330320831b,0x272f8882b21b831b,0x2b22b2b83822b838,0x2dd5df2121282688,0xabb2ab35b25b8bab,0xf33383332bba824b,0xa382e328322f82d8,0x1e329b3288828283,0x8b28332328831b3a,0x7f0df2a2a283244f,0x8b223a834b832822,0x40b81df104ba282a,0x901e1db10112e040,0x104e10101011190,0x1100101101110111,0xdf11911100111e8f,0x1e04040891df1001,0x9090111db11143f1,0x5e140048e191f6e1,0x1199e109095e11e4,0xa4df21e4991df121,0x1e91e1db12112728,0x9194e12101414111,0x9f21122e411401,0x198111ff0df11102,0xe92e1911143f2119,0x284a91df3a4df821,0x4ba981288b182824,0x2e121214141e1982,0x14418484843f2919,0xb4b9188184249494,0x1219814b91822894,0x8002d00300a9298b,0x300040044df0300,0x64df50100554df00,0x3af01190a031000,0x100b21df50100114,0xf4bf200820090a08,0x12e05bf2010100bb,0xf783303388805a21,0xb70f8082b2b0ce1d,0xb9c8aaf78333882,0x84b3b0b0b88baf88,0x188101104400443b,0x404822894b4b9,0x88601df898f8884b,0x80084b84488701df,0x2b9c002b2b02b2b0,0x3e02b2b00732df40,0x93b0b0b00db400b,0xc21df4013e01e13b,0x4400440040408100,0x76f42e024141000,0xa52df0494110040,0x3c0030065f008004,0xf72df000e92df000,0x2c100d82df50100,0x804abf06bf01190a,0x100d21df50100110,0x4b900821dfa008,0x200110301df20082,0x100a00a2f500093f,0xf89d0b52df805a21,0x8030806c2df3bf26,0xf50b30dfa6f00cd3,0xf030f7b0b1f50a3,0x1df089bf8cbf87b3,0x8e6f0601df98f0c1,0x8887b84b7b58850,0x1dfb1f5015cf117f,0xdf30f7bb1f5b1f81,0x93f030f7b30f511,0xb30f07b05055bf00,0x1f50a11df50030f7,0x1f530f4b57b07b0b,0x3df7c2df868867bb,0xb30df878323882e1,0x84b666888e2df886,0x10110224e8484886,0xbe4f98188ebf88bf,0x2004b94b4b921df4,0x8c7f08288204b4b2,0x58584b809f8a6f80,0x30080804b7b87b8,0x903df51e0800080,0x4807b07b0a40df50,0x9150101100080800,0x1e01100b1f8007b0,0x8057b82e0820007b,0xe00bf00030080030,0xb07b03500f13df51,0x1df080080480807,0x10110820007b2e08,0x201b1f8007b09150,0x83df802b57b83e08,0xdf00030002b2b00d,0xdf00300300800b03,0x343df500b00756,0x4403b07b3b0b0b,0xc11df80008800080,0x7b091501011000,0x7b83e08200221df8,0x3c5df5011e040805,0xf08011190a09c100,0x18e08800804531d,0xdbfa008100031df5,0x38f5001114b900,0x5a43f21821a0a085]) (by decide +kernel)
def n25_d8_1 := decStates xRoots6 wBank 10 48 [0x700c082fc21020bb,0x6e268104f84c0417,0x2fc01020b7130082,0x41793e148fe01852,0x7c2f17c260bcbf09,0x6597e0088c5b85e3,0x421140be32c7f014,0x417e200fe000805f,0x282fc790a0bf0142,0x505f8141417a050,0x10a0bf044282fc00,0x101417e798505f84,0x10282fc0e0a0bf6,0x6130505d8021416e,0x50bf1047f084412f,0x5fa2a3f9e83f8227,0x47f000132fc04454,0x38aa5f80a2a97e09,0x3f1547f028552fc0,0xfe000325f80a0c9,0x2014bf01c052f819,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l8_1 : LevelN true n25_T 8 n25_d8_1 := n25_g8 (decHints n25_P 3619 [0x8502b9c82e08080,0x8008882a804ba085,0x8a5885088431df80,0xb0a05051e08228a8,0xa4f500820a6f807,0x3f24ba0321dfa085,0x2a8b525a854b8584,0x82b50f4042b2b0a2,0x80b9c1818803df33,0x13b993b0b0b11db1,0xbf14249101114001,0x8f1e18e6f01107fb,0x21819194e189111f,0x6df1012e04040191,0x1190901e1db10185,0x11102af141181401,0x119194e101e10010,0x19182117bf721df,0x1118111811e0404,0x45e140042b181909,0x5f195f10909be11e,0x8088808e1902fe1a,0x3df080f13df08088,0x80ab8853c5df8090,0x80088824ba804ba,0x8228a88a5885088,0xa3f807b0a05051e,0x80a0a08503d50082,0x525a854b858db282,0xc52df80b0a22a8b,0x23df071f00b4dd,0xdf38f0a03df092f,0x530df530dfad553,0x4111fb93d03dafb,0x76f01f8f10701df0,0xa2f0842494944114,0xf07b0901150e8f11,0x8810a8f20a11dfc7,0xff0df1e138f01010,0xa929151513d53d15,0x3382b50f4242b2b4,0xb9c1812b2b1603df,0x1df113b993b0b110,0x24f24491411144c3,0x8831df19f116cf44,0x9193e1911164f1e1,0x882b49911193e181,0x3df83238822b482,0xbab19c22b12b1827,0x24babb9ab15b25b8,0x141148484111bb98,0x1128848249494144,0x31df894b4b918812,0x9811a31df1188229,0x9814b91112112191,0xe44ba982988b1821,0x40df148f2e130031,0x142e140041e91e1e,0x1e1e31df142e149f,0x9092e133e1311e4,0x1191e19111904fe1,0xf105f1e130031e41,0x1814111e91e1e40d,0x31211131e4b5f141,0x8f05f119199e1030,0x848841e92e193e14,0x918810af118f9f33,0x144141143434984b,0x39133131139f9494,0x9440df114af1191b,0x440df1d40df91191,0x233822b482882b49,0x8bab19c21e182683,0x824babb9ab15b25b,0x4141143434111bb9,0x1288448244949414,0x2f9f891b39133121,0x919811c9f1133823,0x14b911182110af21,0x9829988b11821198,0x2f5d52df80b44ba9,0xf5123df551f50b4d,0xb1ab13d5503df5e3,0xb55bb3f5b530df5a,0x540e5bfb93d53daf,0x1df4154f14a41df4,0x15842494941e5bb4,0x7f53d591af2e5b51,0x55b85b566f2527f3,0xb3d1e5b115115151,0x34a9292e5bb3f5b5,0xb447c34212df447c,0x374843b493b0b440,0x1441343111e447f4,0x47491e43437371e9,0x17c1141149944437,0xbb1ab15b15b1ab1e,0xdf1118111bb11191,0x447e144447f44de5,0x1e95e1444d7f2e49,0x94e194e197e13737,0xdfe50df0e9c0041e,0x4249492e40440e50,0x61df030161df08,0xdf707b0905041e03,0x50b0880046f20261,0x49c0761df9c461df,0xf361dfa3b00b0b9c,0xb01f901f0661df01,0xc40561df404443b3,0x80844401f001f409,0x8b42499c401f9444,0x773c3c7679b6a929,0xe2dfcb761d76a2df,0x6cecf6c76666ccb9,0x749b4bd5df77666c,0x861df7112e79b79b,0x16c6cdb6c71961df,0x996c6cc61df6c791,0xdf776c6c034df777,0xf70e6ca61df77b61,0x2b111412b11e6c5c,0x5b11ab1e1e20df11,0x11bb1abab115b15b,0xf11bbbb1e1163df9,0x7e15e45e11e4430d,0x96e197e17776c1e9,0xb12b2b01411e94e1,0x212df402b7c302b2,0xb440b44342b2b04,0x40440074843b493b,0x7371e91441303111,0x7434447490004043,0x1418801414994443,0x845df442b805df70,0xb440b44742b2b44,0x70074774843b493b,0x447441e914410110,0x944477431e474494,0x10102e1311010149,0x40404a71df040010,0x1e1db101310400,0x1170709900471df9,0x709091e1334df101,0x12b2c4e190111020,0x44971df40f92dfde,0x111334df15e45e10,0x990f61df90111db,0xe94e194e197e1202,0x10bf7016c1679b61,0xcb6335d773c3c018,0xd2df806c676b66cb,0x9b749b4bd5df708e,0x1df07111707779b7,0x6b791177dbdb71d6,0xdf337009977571df,0xf07171df7076b234,0xb006b6b620df071d,0xb47f4002b2b070e6,0x3b0b400b007c1e02,0x4000404043b40,0x1401011009b3e074,0x149040009b070909,0x4e1856df0101010,0x1df0400111011101,0x100010112e0404b7,0x671df9001e1db101,0x119101102e19900,0xe180111f92df0101,0xdf04011101110102,0xe13e010110404c71,0x101191190903e104,0xf0103e10104e1010,0x13e010114004430d,0x1190092e193e1011,0x4242bd7f4442b2b4,0x4243b493b0b440b4,0xdf5c01418201415c,0xb43447472e474066,0x91010944407079b9,0x2e0303441e941414,0xf00020707b0a0505,0x71df72e03004386d,0x157b101007b3e01,0x11410b1077b00951,0x15b1ab1e1eb110b1,0x1fb11191fb1ab15b,0x4cd5df111956df11,0x2e15e41e142e1400,0x71df09094e1434df,0xe8f2e194e1088f00,0x1133e11e92e192e1,0x5e47e140049e12b1,0x5e1030309092e131,0xe07041e94e196e19,0x7b091501011032,0x81df00710df20011,0x61df09ba81df03,0x5d3df000f71df00,0x81df53e0181df700,0x1df7b00170df5008,0x7b00701bf7b0078,0xe52df02b757b0070,0xcf71df02b0a51df7,0xab5240df01010803,0xbf0bb7bab05b55b0,0x873017bb01bf7b1,0xb481df07007430df,0xb7d7b59b070df509,0x1df079b581df77b9,0x7b0505834df00008,0x3df070281df707b0,0x170df50981df505e,0x1df07b1bf01bf7b0,0xb1bf51bf1bf57068,0x77b6b7b75170df57,0x2b02b47f4002b2b0,0xb0b400b007c0002b,0x404000404043b403,0xe0c81df400d81df0,0x91401300110009b1,0x149040009b09b090,0xb12b1112b111412b,0x15b15b1ab1e12c12,0x8111bb11191bb1ab,0x42e14004ad5df111,0x9091e132e15e41e1,0x194e197e109b09b0,0x12b111412b11e94e,0x5b1ab1e12c111311,0xbb11191bb1ab15b1,0x5e140049c1118111,0x709091e132e15e4,0xe1911182e197e102,0xa05054e03031e94,0x4140df0002020a,0x20a3e0491df20003,0x951015a30010100,0x6b91df162df602a0,0xaf32388211d3b1df,0x2df2dca1df63c77f,0x3068c8c6662d2dae,0xc1b1df0c7b1f8083,0x2a1dffd4df1a1df0,0xfaa1df4a1dffa1df,0x1df7a1df07227d4d,0xdf5961df861df73b,0xd52d2d6b1df2dda1,0x8c4b1df8cba1dfa2,0x278a1df27008ca8c,0x1df020b1df208c8c,0xd8c70dd4df702dea,0x2df6a1df2b08c8c2,0x10802b0cd91df026,0xb03c7a1df00bf030,0xd55b05b5b5b1df5a,0xba8c08cabb0abab2,0xc330df2801230b,0xc8b1df2b1df042f0,0xca50c0c55a1df00,0x1df08d4df220ca0c,0xa05050d61df009a,0x7b1df500202d07b,0x202ed4df0a0a02d5,0x25a2d58c0c52a4df,0x12df37144a22a8b5,0x3b02df370b33444b,0xb502df1b73b0b0b3,0x3440078873b3b1b1,0x791b394334303434,0x373731b000404322,0xdf4030030e1b369f,0xb00db400b31e0a32,0x3b3b0052f903b0b0,0x1e04000400402020,0x40407c400fc1df4,0xcf400224041e0404,0x2b002c2c0490400d,0xf82df501300400,0xeb900882dfa002c1,0xc042d1df09b02020,0x7c4000d1df53e07,0x2020bc900dc1dfa0,0x1df9b5a0a00021e0,0x5ab03304402c2c2d,0xb7c45b05b5bec1df,0xdfbccc1dfabb0aba,0x5f0bbbbbc9bc0263,0x3004785df280823,0x1e074249492e4044,0xbc1df707b090504,0x401d1df409e3df02,0x9440404bc0bc407c,0x8a9298b42497c4bc,0xf447838c12df6783,0xb66c02df670b7f1d,0x3b66602df673b0b0,0x73766be1df63333b,0x6663633383335e63,0x76668cf36676625f,0xf7fc2df78882b666,0x72e6be2df676f52d,0xf7663331e61e2df6,0xdf666e15df71e68a,0x88669e1df7666cd1,0xf6761a1df72e1df7,0x31e64e1df672e6d0,0xe1df8366934df73,0xf2e69bf76fd1df38,0x171fcf35f788868a,0xe1df6ab6062dfbcf,0xb6abab665b65b5b5,0x1e6363df63e1df6b,0xe6be1df66333bbbb,0x7666025df9e67af5,0x7e1df663836e6373,0xdf4340be678874e6,0x413400e2b3014a50,0xaf25f1e3b1e0b301,0x3400d55df321f37,0x2f1df0b0b0e2b403,0x222df403e3b0e0b,0xf1e3b1e0b1e0470f,0xdf0f2f01f1df0f1d,0xdf0b3f1df0b0bae3,0xb40403e3b1e0b4f1,0x3001e3b4e0b3b0b0,0x2b02b1142b32b7c0,0x3913313031313044,0xb12df732b322791b,0x731b00040432b32b,0x33d02df370b33443,0x1b702df1b73b0b0b,0x37344378873b3b1b,0x30e1b39af]) (by decide +kernel)
def n25_d8_2 := decStates xRoots6 wBank 10 48 [0x7000052f400014bf,0x6e2680a5f8420297,0x2f811014be004052,0x65f8140397e0700a,0x1cb7010072fc0001,0x39660080e5b8740,0x2c1fc0301cbe004,0x316e160fc130585f,0x7f2207f0d07f0047,0x4c5997c628ff280,0x761c7f0f47f0507f,0x7e000565f8141597,0x28bd0000a2fc2b1,0x20517e068145f800,0xc0a2fc21028bf04,0x70145f84c0517e0,0x404028bf1d40a2fc,0x382e0515e268145f,0x3b0040a2dc33028b,0xfe130145e84c051,0xc1f2fc361fcca]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l8_2 : LevelN true n25_T 8 n25_d8_2 := n25_g8 (decHints n25_P 4145 [0xb62b8832b62b1e63,0x3383336e63737662,0x62b62bc12df762b3,0xf1df666612df366,0x4473866412df7666,0xb66e02df670b42f,0xb3b66802df673b0b,0x3383335e63737333,0xdf2e698f76af1df3,0x2b6882b62b666612,0xe6885df373bc1df7,0x2b63388f26df8338,0xf1df4e62b6512df6,0xe6812df712dfae61,0xf662a1df7cf1df71,0x3666df1df2e6ef1d,0x1df74e6ff1df6633,0x400de67601df88bf,0xa51df7737335f074,0x6b919c9c10110303,0xf79c2b0404722797,0x6b009c2b9c2b122d,0xbf1df7737379c79c,0x9c012df9c70b8877,0x902df6b73b0b0b9c,0xb6b9cccf443b3b77,0xe4d12df9c6b48846,0x782281e914414111,0x4343114114fe1df4,0xb42b48491e4d12df,0xf47886f1df442b42,0x1e4844434344102d,0x4893b43b40b40b49,0xdf69f1e0be12df0b,0x1df985df314141d1,0xdf35b45b49d1df8d,0x8cffb2e3bfb3bd85,0xf11fb56df37e1df,0xe12df0e0b585df38,0xb4f1df3f1df7e0b,0xe0b3b0b0b5f1df2e,0x5f3449af0e0b57f2,0x1dfaf1df1e3b3444,0xe0bde3df303f3ff,0x3b4701df4ccf1e3b,0x3b4a41df4f02df3e,0xb047f33304e2b1e,0xb1e3be1df31e3b1e,0xf31e3b1e0b1e00e2,0xa12df03030612d,0x8f33033e3b1e0b30,0xb0e0be12df0b0b0d,0xb0b0b70d12df01e3,0xf370e2b1e3b4e0b3,0xe3b1e0b3d7f70f6d,0x85df33833025df71,0xb6df33833025df76,0x3b1e0b3737780dfa,0x2df712df412df71e,0xdf7ee3df336f8381,0xb0ba24df33833912,0x78871e3b0e0b57f0,0xf70f88f12df022df,0x3b8e0b3b0b0b1c4d,0xb02b7c00110e2b7e,0x40002b02b3002,0x2c100092df401004,0x32df042b40404040,0x11241411e02b02ba,0x3b0b0b00db400b00,0x203b3b00332df90,0x922df400201102,0x435f706932df4904,0x91dfb91df048c2df,0xdf323bc1df72474d,0x2df6c22df6667ec3,0xd808005df705e6ce,0xcd1df62b62b62b79,0x1f1df0f1df6667af,0xdf525df2e6932df6,0xdf141f22df022625,0xd22df0b5a1df04a1,0xb22df3b0b0b66db6,0x22003b3b66432df6,0xe22df02132df2066,0x301e6001e6032df6,0xa03500f63df55e0,0x400622df002020a,0xb02b22031e040030,0x2df20722df032b02,0xa00532df52e013,0x3b03b50b00b5a101,0x40fc1df00b40b02a,0x3bab3e0b40fc3df0,0xb44fd044405df05e,0xe0b40e0b2f1df2e0,0xe3b04041e0725dfd,0xe3b6e0b020c22df1,0x1e3b1e43e3b40403,0xdf0401d1df00b10b,0xe3bfb3b4e0b400d3,0x44dd044605df0fb2,0xaf11e0b3f1df2e0b,0x922df0825dfde0bc,0x3b0114e34df04141,0x3b0e0b020e22df1e,0x4176f041e55df05e,0xaf0b1e3b14143e3b,0xe0b4dc3df4dcf0bc,0xb460f4ff4df1e3b0,0x25dfae0b4f1df2e0,0xe3b084df44a22df9,0xdf23f532df032df1,0x1df4f55df3e3bbe3,0x2d3df04001e3b4b4,0x3b0e0b40b0b4e2b0,0x2df2e1450f04403e,0x2df1e3b1e0b1e183,0xb10b0b0e2b02093,0xb1e13e3b1e0bcaf,0xb1e1d65df11e3b1e,0x1111e3b4e0b3b0b0,0x1e12b42b434442b4,0x4ab15b45b4ab12b4,0x4425df4bb49444bb,0x1e144344432e4844,0x4449444111e41144,0x25df444542df4449,0x11e31e914414114b,0x9411414141441141,0xe140041e94141441,0x3e1315e41e12b142,0x8fe1030309092e13,0xdf442df1e1911190,0xe1e31dfb5f1e1342,0x411443431e94e191,0x4f4225df49491441,0x391331311042df41,0xf11333f3142df91b,0xf1919950df11642d,0xa50df9112af1242d,0xdf9db1db19a50df1,0x40b5b0ba50df9a50,0xb444d3df4449d1df,0xe0babab0b0bab2e0,0x5df4fb2e3bfb3b2,0x1df2e0b44d2f444e,0x4e0b942df10e0b5f,0xb4114a25df9e0b5b,0x58b5842df1e3b1e5,0x1e5b14141e3b0e0b,0x32b1e31e3b2e5b3b,0x331313622df32b2e,0x3bb3ab35b35b3ab3,0xb383332b3bb31b33,0xe31b3e3722df8e32,0xdf4e3c42df8ee382,0xb331e81e1b333d42,0x72f8882b31e84e31,0x81818886882b8388,0xb35b85b8ab3c05df,0x32b3bb8884b8bb8a,0x83152df8332b8883,0x82e3822df8388383,0xe37378838838834b,0xf8383838831b31b2,0x81b4b4b1b838052d,0x42e83838834b831e,0x2b07c402b014402b,0x5b45b0ab42b01010,0x44bb04490bb4ab0,0x440404b05df0448,0x4044000409e4044,0x4044044007070909,0xe94e494440404904,0x30802b480882b01,0x85ab09c80522df03,0xbb0abab845b05b5b,0x280142b0bb9804ba,0x92e480484080042b,0xb0905041e0842494,0xdf400820352df807,0x8404804040840452,0xa9298b4249844b94,0xe1a50df142e14004,0x9092e133e1315e41,0xb2e10b00fe103030,0x2df113b191113b10,0xe149f81e1652df75,0xcf3838881e94e191,0x83df883112df3839,0x3838383632df8839,0x388834b8834b8838,0x81888682b32b32e8,0x5b85b8ab3905df81,0xb3bb8884b8bb8ab3,0x2e39b39b2b888332,0xdf8383838831b31b,0xe81b4b4b1b838952,0x845e83838834b831,0x2df44484884d83df,0x848849844b92e473,0x2b488ce1df83832e,0x45b85b8ab49c82b4,0x2b4bb9884b8bb9ab,0xdf44a52df2b88814,0xdf894b4b94884044,0x844c52df441e8b52,0x49844b9448484949,0xf400441118989848,0x6e4144101e10212d,0x7c02b02b040845df,0x45b0ab12b01e12b0,0x4bb04490bb4ab15b,0x10110805df044804,0x41109b09b0909140,0x9411010190410411,0xdf09b01e94141441,0x83df09b007c04193,0xf008000694df09bf,0xdf5019a1df00081d,0x982dfa002c100192,0xc62df53e020eb900,0xa00962dfa003c500,0xb4df200762df203c,0x79b65a0a00021e04,0xb79b9b776762a3df,0x281df7716c779b79,0x3ccbde2dfcb762d7,0x63c3c2e2df3c7666,0x662df7227b4df776,0xc757a1df077f62df,0xc7a3c53c3cd62df3,0x2003ca3c3ca62df3,0xdf02462df203c3c2,0x2b01e3c000e3c362,0xa3dfe83dfd23df9b,0x35f02b0a1df2b9bc,0x3c509b562df07007,0xdf07227a3c3ca53c,0xb02d7a1df01bff71,0xc55b05b5bb62df5a,0x3c862dfabb0abab3,0x2bbbb3ca3c0463df,0x5051e0f20df4b4df,0x2df500203c07b0a0,0x20a3c03ca03c50e6,0x8b525a3c53c3c520,0x6763a3df79b6a22a,0x79b79b9b7749b47,0x716c1880bd773c3c,0x67cbee2dfcb76337,0x3c66773e2df6b766,0x27b4df778fd2df87,0xa1df071992df1702,0x92c177392dfdb719,0x300eb977a82df6b7,0xd8b744df237572df,0x872df20a76ba8b75,0xb5d172df3f3df702,0x6df9b270e6b006b6,0xdf9bbd6df093df50,0x279b9b7bc1df2794,0xb760df8b29b372df,0x672df27a9b7da8b9,0xdf182df72035df72,0xf744df21782bd5c2,0x25d8b2b72df8b2fa,0x5d2c16df5d972dfa,0x436df8772df225da,0xdf472df26b4df282,0x5d8b8a1df2171e72,0x2df6ba5d8b7c72df,0x60df3f3df75da7a7,0x5da25d8b27cf8b25,0x293f22272df2a5d2,0x8ba5d8b5d860df8b,0x7c045da25d2a8b22,0x72d1df09b7c9b4,0xc2c509b293df0007,0xb1e47227a4c4ca52,0xc2c133df2c9b4332,0x4c033df4c9b92c42,0xdf9be23df9b4c94c,0x3df9b344301078b4,0xc4c912c2c10110af,0xe4c2c282df722794,0xb02bea3df032b2c0,0x41e0730003000402,0xb0b00443df500b00,0x3b3b0015f7b03b0,0x11009b3e0ab4df08,0x20707b0915010,0x6df09b5df057b07b,0xdf0482df009c04cc,0x3c001107c04793,0x50100300800140df,0x5dfa009c1009c5df,0x8d5df200c3f9000c,0x3a2df0005b4df200,0xdf2001100081df00,0x492df5011e0272,0xeb900b82dfa002c1,0xf42b5a10210a0011,0x42b42bfa3df293d,0x3131142491011140,0xb0b0b11db1db0b31,0x3b99353df9582df3,0x119b4df88562df3b,0xbf3df372df011731,0x91e19111892df1e1,0xb3df040191217191,0xc140110400404040,0x101011042df14117,0x9001e1db101ec4df,0xb86df09900c53df,0x92e10310111bb4df,0xdf2e1020572df090,0xe101010103111c92,0xf211682df7119192,0xb1b3df27c2b19139,0x4272424227722b22,0xb22c76df8b20b224,0x3b22776dfa23b0b0,0x820822acf201e23b,0xdf29b24433c4df22,0x2020082df2722672,0x8ba10102a22c24df,0x23df244a9298b121,0x2742428282b3df2e,0x88b22d86df8b1e27,0xf204ba22c86dfa22,0x7f20df222820762d,0xdf2722772df27222,0x2a22560df2010182,0x298b1218ba101000,0x3033b3df03000a9,0x500073df53e03004,0x201ba00663dfa003,0x2df22e0ac4df0020,0x100a00560df1e087,0x4402a00951015a10,0x14117c12e45b3df2,0xe1db1211211775df,0x12e21e9396df9291,0x2df172221110c4df,0x2df11874df101118,0x92e191e1219111d9,0xf033df9bbc010911,0x4dfbc9b6b3df393d,0x7dc1df0b94df89,0x5ebeb509b582df07,0xf61df07227a9b7da,0xf54df854df0471df,0x173dfeb292df5eb0,0xbbebeba0eeb5eb0,0x2c2f0c86df2962df,0xf04a2dfdaf0cb4df,0xa0505854df0f61d,0xf3df020972df707b,0xeba0eb50592df50c,0xdfeb52020a4c3df0,0xa22a8b525aeb5692,0xf493df133df9bdb0,0x4df994dfdb9b7b3d,0xbdb070070d1df0c9,0x27aebeba59bdb509,0x4df954df0dbdb072,0x2dfaeb0ab2c2c556,0xeebaeb0173dfeb29,0x1f0d86df2c62df00,0xdbb92df0db4df23,0x7b0a0505954df0db,0xdf3df020b72df70,0xaeb0eba02c50eb5,0xb525aeb5ebeb5202,0x3df282df0b0a22a8,0xf0b48b3df593df23,0xf0041d1df00ba94d,0x922df01892df109a,0x735df42494944114,0xf5b40dfa54df0111,0xb0b40dfb40df4c4d,0xb0873dfeb592dfaf,0xf2e62df0fbfbeb9e,0xf1eb4df271f0e86d,0x115a54df0111c92d,0x207cf172df07b090,0xeb102c2c1ef3df0,0x51a2f0d92df101eb,0xa92915151eb5eb1,0x1343004034693df3,0x1343494941441341,0x51fc4df3cc4df011,0x90daf7b0310b92df,0x309150133070701b,0x311b93191e103030,0x31319311b9113313,0x44893df401b91b9,0x1bc4df11315e4be1,0xdf90111db11dc4df,0xf09fe120209904a2,0x4e194e11a2df2a2d,0x3df333df9b2b41e9,0xb394df2b49b3df99,0x4114749b43d1df22,0x2111742494941441,0xb25b8bab1321e12c,0xdf2e20dfabb9ab15,0xdf282323c2bb9e20,0x6b917db121e12f20,0x304df7226a2df797,0x19030df117a2df11,0x5df21e20df9e20df,0x1e20df91191f214d,0xa9298b1219e20df,0x2b3433dfba2df2b,0x3ca2df030034d1df,0x5df223a31b353350,0xb03301030302c083,0xf55b05b5bda2df5a,0xe70dfabb0abab65,0x280123c0bbae70df,0xa0505300300f20df,0x209a2dfaa2df07b0,0xdf65fea2df50012f,0xdfa065f565f0fa2,0x28b5df0ae70df0e7,0x5e70df1b57a4df20,0x42ba22a8b525a65f,0x42b42bfa3dfb93df,0x114441a3dfd93df4,0x4f93df49832df141,0xb110b31312b2b111,0xdf881b2df3b993b0,0x4b2df991135e1194,0x1117b2df1e1504df,0x1916cf1719191e19]) (by decide +kernel)
def n25_d8_3 := decStates xRoots6 wBank 10 48 [0x2fc01164b707c7f,0x5f8220017e0e00,0xbf024002fc030,0x40013e020005f84c,0x8002bc040009f03,0x8005b8160016e0,0x7f1847f01000274,0x78483f81c2917e29,0x242f4241f44d090b,0xfec50fe660fe268,0x70448a2fc5c1fe51,0x7e0e0fe068fe450f,0x1fc01044b7134112,0x6250fe020465f846,0xcb7010032fe521f,0x5b8123f8883f8020,0x4391fe531fc01098,0x38043782e37ca83f,0xcc770e8771307]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l8_3 : LevelN true n25_T 8 n25_d8_3 := n25_g8 (decHints n25_P 4089 [0xb42cc93df2c9b2b4,0x4e93df7c347c77c2,0x832df4117c47c37c,0xf7c497c4bc941441,0xb12c711177c40a3d,0x5b75bdbab1332b12,0xbb9bc7bc6bbb9ab1,0x294df787872b2df7,0xc391db3db3131e17,0xf3735b2df79bc1bb,0x97c116b2df11604d,0xc91107f171bc9bc1,0x4796b971db197c1b,0x50b4633dffb2df0b,0x2df1445f4549d1df,0x4941e5ba22df411c,0xb50e5b445df48b49,0xf5bb40df5ab1ab1e,0xc2dfebfb55b384d,0xbfbeb9eb5973dfeb,0xf5ba6df8bcb2df5f,0x5b51e15a84df8b51,0xb2df5eb59384df3e,0xb514df58b5eb2dfd,0xe5b151515155b2c5,0x2e6eb98b92e5beb1,0xf76512df76668af7,0x688a45df71e64a3d,0xb1df9b733df9b2b6,0xdf69b2e6b7f69b61,0xb68881e6331e6933,0x8bf2df8366644df9,0x6b91df9bdd2df9b3,0xcbf5c69c2df333ae,0x1df762b62b62b1e6,0x3df36612df32e6be,0x83838c45df71e65a,0x66543df69b0b0440,0x66043df69b3b0b0b,0xe639b39b66003b3b,0xe639b39b33083305,0x6ac2df33083306,0xab3df4a3df62b1e6,0xd6df5a3df662b62b,0x6932df6932df2e6c,0x88667a3dfad6df66,0x1df1118f2df562df,0x2df78b1df2b1dffa,0x1711dd2df2b2df1b,0xdb1dfcb1dfbb1df1,0xb0b66db62d2df0b,0xb66453df61d2df3b,0x7844df372df333b3,0x4df3735b2df4b2df,0xef2df8366e64dfd6,0x1e69f2df697f6638,0x9e5df5e6e6f8a5df,0x1df8831df8ae5df7,0x1df4733df41e6793,0xf2dfcf1df906df2e,0x2df6552df6f22df8,0x2dfd32dfc32df6dd,0x89f34f135dfa7fe3,0xdf117f62df662df7,0x2df12d3b1df2d3b1,0x6d2df9111d0edb7d,0x3df991d1db53df1d,0x2df472df7b04df4f,0xdf4c2df7944df7e7,0x1dfaf944df3835c2,0xf003dfa06df55f1d,0xd8d2df76c4f3df34,0x717f3b5df79a5df1,0x61dcb6afcb9d2df6,0x5df79f5df61d1d66,0x41e1d3b1f817f8af,0x42df336363633343,0x9b1df01103f1f331,0x3db3bd2df1ab1df3,0xd53df1bad2df9113,0xe3572df300991b1b,0x370f1f3301b3faf1,0x1b366336003cd2df,0xb3f9f833af5df736,0x2236369e31b1b31,0x3273df37507a53df,0x1b1ba63df1b7a353,0x27326c1df37001ba,0xf1e3082331b3a1e3,0x3531b73377080387,0x6361b7b87b363635,0x1df62b6662b6381b,0x6812df412df4e69e,0x88b45dfae67a3df6,0xf66aa1df9ba7f9b8,0x36665e2df2e6fe2d,0x4df39b3672df9b33,0x388103df8338e615,0x2df5c4e63f2df663,0x303e3de65c9d88cc,0x2e3533503303330,0xf350755f03833303,0x6e2df1b7b3530f2d,0x1df32c1df31b7b1b,0x171df030872df05c,0x3301b33035303530,0x504f2df50330301b,0x300dc2df07b07b03,0x30350053351b350,0xf766933df9b661b3,0xdf76a16df9b64e1d,0x6b22df61d2df6df1,0x65e2df5c66b6ec2e,0xdf7c0f29f7235df7,0xdf7b53df6d2dfa62,0xc664b1dfba1dfc61,0xc1c373df1c1f2df1,0x3df7bb6661c61c61,0x2dfa72df7e04df6f,0x1c6a44dfb44df7ad,0xe2df76ed70e1c61c,0x729f7203dfb16df6,0x61c5f2df1c66f3df,0xf76b84f4e2df6b1c,0x11dfe4ff06dffa5d,0x61c1c67f2df1c675,0x662c3df761e1c61c,0xdf9b6d0f766b7f9b,0x2d2df6ef1df76426,0x6742df6cb6d22df6,0x335df76fe2df5c2e,0x2dfd62df7c6f16f7,0xb1dfda1dfdb7db7d,0xc1f2df1c66ab6666,0x4d61c61c1c373df1,0x72df7414df7f3df7,0x44dfe44df7bd2dfc,0xf761e1c66cbcb1cd,0xf7303df526df0f2d,0xfcbbc2df7f3df716,0xc6191df091dfcb6a,0xf016df1b5df761c1,0xccb1ccb67811df8b,0xc61c1c6cb6cb1c61,0xb33df9c2df0b61c1,0xdf67e1dffd1df0b6,0xdfaf1df6826dfac2,0x2df69f2df97f6ff1,0x842df6cb6032dfe2,0xdf63f2dfff5df2e6,0xbfb4f41f435dff25,0x8d2dfe62df362df2,0xb1dfea1df1a61df1,0x6afcbcb2dfbb2df7,0x1dfeb1df5bcb5b5b,0xcfb61c1df0c1dffb,0xc1ca73df1c5f2df1,0x3df2f3dffbfb1c61,0xf7cf172df180df8f,0xdf054df071dfcd2d,0xbcbeb2dfdb2dff44,0x1e1c6184df284dfc,0xdf926df4f2df87f6,0xdf2f3dfb4f41f403,0x6a5df61c1c1e68f3,0x1dfc7f116df2b5df,0x1ccb1ccb65a4dfa1,0x37fcb3f5df2f5df6,0x31c1c61c1c6cb27f,0xf2df30e1df3bf2df,0x31b31b2e3132df3e,0x2dfc42df33103df3,0xb1dfb61df003df46,0x1bac3ac303dfac30,0x1dfac1bac203dfac,0xfac37c1df3c1df4c,0xbacac1bac3ac403d,0xfcd33cf2dfdf2df1,0xe31bac3ac1b3491d,0xf02b8ac1b3ac31b1,0xf08ce1df72b0c33d,0x8803df0aaf70b03d,0x1e87b84b7b58850,0xab52d010103c088,0xbf0bb7bab05b55b,0x30188067bb00bf7b,0x5554df000f72df0,0x700bf7b0bf07b05,0xdf50a03df500888,0xf4b570807b07b0a4,0xb87b85857b0bf50b,0x6fe62b6662b64b7,0xf171e03dfacf7888,0x65b6ab64d4df3d4d,0x666bb2e6bb6ab65b,0x373082df7332b62b,0xf66388838e6754df,0x2bbe678874e6f03d,0x666025df762b62b6,0x681e68a3df912df7,0x63b0b660b2442228,0x1e32b2b62b6663b6,0x3828823828266622,0x49e65c885c6013df,0x1df72b4e33df9b2b,0xdf744713df9b44fe,0x4949414414114102,0x54df1e12c7111848,0xb75b5be0fdbab13c,0x6bbb9abab050df15,0x9bd7b63dfbd213df,0xdf7371e867bbbbbd,0xb54dfc54df1e1182,0xd6b9911db7dbdb11,0x71e85c2df799bd7b,0xdf11513df11904df,0xf817d5df71919050,0x981819bd1bd91195,0x411c85df16e44b98,0xe1db1db4e1975df1,0x1e9496df9313df91,0xe95e131a74df8228,0xdf1a74df3e182281,0x192e191e18111974,0xdf4613df495f1891,0x4949414414114ee1,0x1b54df11182df848,0x9050df1dba13dfdb,0xc2dfbd9bd813dfbd,0x1b13df11904df885,0xfbb5df1919050df1,0xd1bd911a5f816d5d,0xe11e44b98981819b,0x42e1b85df1415e45,0x99111db3e1875df1,0x4df18228999913df,0x96e189e1f40df197,0xf18192e1911e9ce1,0x302b32b3330303a5,0x50330422df3332b0,0xe92df03305e3533,0x3301b33030505300,0x30101065f0083330,0xbb3ab05b55b0ab5,0xf83310633bb01b33,0x350023df5030440d,0x358a4df0807b07b0,0x1b7b87b35353351b,0x10332b0302b43004,0x1134249494144101,0xf30309150101e101,0x301e12c03020316d,0xbb9ab15b55b0ab1,0x230330df2bb01b33,0x10311423df11308,0x31219311b9110101,0x42b434404044a929,0xe40a50df4442b010,0x40430755dfae401,0x30309090404400,0x45b0ab42b010102b,0x4bb09440bb4ab05b,0x84440246df146df4,0x404044044040d6f,0x3031e94e4944404,0x330332b0302b333,0x5051e03305e35335,0x330af2df83303030,0xb5301010523df030,0x330bb3ab05b55b0a,0x833302b2b33bb01b,0x7b0350623df502b0,0x353351b3580807b0,0x32b000487b87b35,0x2df0302b02bea3df,0x55df300aa3df03a1,0x10009b1e02b02b05,0xb0b00643df500b00,0xb3b00143df7b03b0,0x30003003b4df0803,0x209b07b090504,0x12df3007c457b07b,0x42c9a3df2c9b2b0a,0xba3df7c407c07c2b,0x27c49492e47c07c4,0x102b02c0455df7c4,0xb0905043003002b0,0x4df020106df9b07,0xb5b923df5ab03300,0xfabb0abab7c45b05,0xc9bc0c63dfbc823d,0x280825a5df0bbbbb,0x7c40a23df402b4df,0xbc9440404bc0bc40,0x7c4a9298b42497c4,0xbb12df37c4ea3df3,0xa3df47c42d1df7c9,0x2c42c4a32df47c4f,0x94c44c94c42c42c4,0xc7c41b3df7c7c44c,0x4142b37c9b655df7,0x91b3943343442c2b,0x704df39b3506df9b,0xcab4332b42b47c9b,0xe4cbb9ab45b2c5b2,0xf23df8e5df9bbb91,0x44f84dfe84df89b8,0x4c94c492c44233df,0x44c9446bf49b5df4,0x64c94c92c42c492c,0xdf668af66c12df2e,0x2b666155dfde6ab3,0x836e639b39b2b688,0x9b1833df723df9b3,0xb6ab6d91dfc91df1,0x6bb2e6bb6ab65b65,0xb33df66332b62b66,0xf444be65c885c4e6,0x2b8444d12df4d12d,0x844a75df442b42b4,0x1434040713df49b8,0x49b82281e9144141,0x44340114110d33df,0x3b40b40b49444080,0xbe12df3e0b0093b4,0xb3df0e0be12df0b0,0xb855dfee0bdb3dfc,0xdf1e3b04051e00e0,0x4df068f0826dfac2,0x3df01010a23df081,0xf05b45b0533df50d,0xdffb2e3bfb3b4d3d,0x6f773df0446df546,0x3b0e0bbc3df044f5,0x3b45453e3b40401e,0xdf943df2b030031e,0x2b3fb3dfeb3df253,0xdf0622df02bf51df,0x23a31b3533503a43,0x3003010302c082,0xdc2df707b0a05053,0xe9f20cf2df206df,0x43df5ab0330104df,0xab140df55b05b5bc,0xc50dfb43dfabb0ab,0x50dfac50df0d63df,0x501280829c0bbbbc,0xdfa0140df50d43df,0x280820ac50df0c50,0x5a140df5c50df1b5,0xc3df030a22a8b52,0xf2df24e030030303,0x3df51e0104df1e0d,0xe63dfa00350057,0x20a0010020201ba,0xa50055a0300300,0x112b2e11e4e9f02a,0x92df15e41e1412b1,0x1e132e1e20df2e17,0x1404df22ec2df1e9,0x184e195e1d73df4e,0x1bb1ab15b15b1ab1,0xdf81e19c11bb1911,0x3441e94e191e1440,0x2b1e12b1143e1444,0xe49441e1a50df141,0x2b2e1314440f6df2,0x1e31e91e1312b111,0xab15b15b1ab00fe1,0x5e5df1bb19111bb1,0x1e94e191e18111,0xf032b2231b000303,0x83030332b02b1c3d,0x73df377f3e3ef2df,0x5131a43df1b1b33e,0x3df8228a1b1ba533,0x31303101153df305,0xb3b33b30b30b31b1,0x7e0bcb3df0b0b381,0xb12e0b10b0bcaf1,0xe0b1f6df2e0b3b0b,0x1664df2e1892df10,0x1e1f64df2e16b2df,0x4df13f77f97f1e3b,0xdc5df15e3b3e0b80,0x2e0bab0b11f8f111,0x5df1fb2e3bfb3bab,0x3e3b11a31df111be,0x3033030031e3b1e1,0x5e35335332b0302b,0x50533030003a2df0,0xf2df416df3303030,0x3010140df030330f,0x7b0350953df5010,0x5b0ab570653df07b,0xb01b330bb3ab05b5,0x330e40dfe40df33b,0xb35353351b351083,0xb142e11e41b7b1b7,0x32df1412b1112b12,0x4e1992df15e41e1f,0xd1e92e132e1bd1bd,0xe1b04df89fa53df1,0xb5b11ab3e1ec5dfc,0x111bb1abab115b15,0xe40dfe40df11bb19,0x41e94e191e181e1,0xb1110b10b142e140,0x15e41e1642df1410,0x4e1b40df3e1c92df,0xe10b0f0cd2df0909,0xb15b1ab2e12d5df8,0x11fb19111fb1ab15,0xc9f1e1056dfa46df,0x41e92e193e14af,0xe41e1a50df142e14,0x30309092e132e15,0xab15b15b1ab00fe1,0x56df11bb19111bb1,0x1e1d4f81e1256df1,0xf303300331e94e19,0x223e353350331c3d,0x30305051e033383,0x33030320103df833,0x20a0a0350773df50,0x35103010f43df020,0x5b0ab535253351b,0xb030bb3a22a5b5ab,0xe45e140043821b3b,0xf1412b1112b12b15,0x1020309095e1e42d,0x5e1901fe1f40df13,0xb11e95b1ab15b1ab,0x440df18191bb111b,0xdfbc702dfbc15fbc,0xbc1eeb332dfbc353,0xdfbca42dfbc563df,0x53dfebe35dfbc776,0xf3eebf54df471dfc,0xdfc16df3e2dfeb58,0xf04df014df63f663,0x3df2eeb873dfebeb,0xdf396df0c5dfeb5c,0x73dfebebba4df821,0xf763df8f5df4eebb,0x6043df6784df051d,0x32df6453df6802df,0x6b42df6863df2e64,0xa82dfd35df6576df,0x6e54df571dfd53df,0xf1c6d1f1c1c61c1c,0xf1c6e04dfc0fa63d,0xaf843df1c61ca73d,0xfb5df391df451dfe,0x6aa4df921df296df,0x61c61c1c6c73df1c,0x343df83c3df60e1c,0xb81e5bdb8db8baf8,0xdbdbd82df1e84b84,0xb3d3d4b1e5b064df,0xb5b114df888e2df4,0xb3d3d4bab5b5bab5,0x3d1e5bdb883c5df4,0x2fe0b4b884b2e5b,0x1e5b164df44092df,0x6ff63dfce2df1e3b,0xb0bab0b0b214df9,0x21df45c5df1e3bab,0x1e3b2e5b3b1e5b4c,0xdbd02dfdb443dfdb,0x76dfdb1eeb1e5b1e,0xdfdbdbeb545dfdbc,0xee2df1eeb1e5b564,0xb5b614dfc4f073df,0x5df1eebab5b5bab5,0xb1e5bdbd21dfdb9c,0x1eeb2e5be]) (by decide +kernel)
def n25_d8_4 := decStates xRoots6 wBank 10 7 [0x32cc04004b702c77,0x1a0517c0a0fc0080,0x3044be0347e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l8_4 : LevelN true n25_T 8 n25_d8_4 := n25_g8 (decHints n25_P 501 [0x6db6e02df6543df6,0xf6a76df2e61e5bdb,0x4dfdbdb392df345d,0xdf1c64d4d61e5b36,0xf2e5b414dfc6f273,0xb8c5df64d4d6291d,0x2e5b4d1e5bdbebfd,0xdf77f030034d64d6,0x870df5532df03e73,0xf00b38223a31b353,0x1e0d42df30b0773d,0xf2df87f07b0a0505,0x83f2403df926df4,0x914df180df0914df,0x43df02020a0a0335,0xf870df51092f010d,0x3df58b525ac1f5c1,0xa22a5b5e3f05b047,0xf2c1fafb0c1f0fba,0xbdb3df0b0b83f2b,0xb942df2e0bcaf2e,0xe0b2f6df2e0b3b0b,0x2df074df117b2df0,0x2df1e3b484df111c,0xbb14df28fe73df9f,0x5df1e3bab0e0bab0,0x6f5df3e3b164f1ce,0xdf89cf81e3b154f1,0x8a05df8a83df88e1,0xf283df1e84b84b2e,0xf8764df771dfb83d,0xdf080df4b872f72,0x88483df383df4b08,0xdf72f8f14df024df,0x80df4b72f872fc83,0xf88683df4b080df0,0x72f8080df4b8da4d,0x71df04b884b1e84b,0xf02b7c7c9ba71df9,0x3df52c0a64df964d,0xe2c52c07b3df2c49,0xb3df4c393dfa4c00,0x2f83df00e4ca4c06,0x7fb4df274f02b3df,0xf0893df693df0070,0xa0505964df0971d,0x24df020093df707b,0x52c2c509b293df03,0x93df507227a4c4ca,0x20a4c04ca02c505,0xa8b525a2c54c2c52,0xf4fea3dfc93dfa22,0xdfa71df0b3df2c7c,0x3a3df1e4c1e2ca64,0x4dfb9f3b3dfbd6df,0xa3df9a3df424df52,0x1e4c1e2c1d3df7cf,0xf3f0df4b3dffc6df,0xe2c8b3df2c2c094d,0xf5b3dfcc6df3e4c0,0xe2c4c2c2c0b4dfab,0x93df1e00e2b1e4c4,0x47f401a3dfe93dfd,0xdf1e3b1e0b274df0,0x4df0d5f0cd6df5a3,0xf00ba3dfaa3df062,0xfda3df2d3df0d81d,0x47f402cfa3dfea3d,0xdf3e3b1e0b2d3df0,0x22ff5f1c3df0dd6,0xf0bcb3df0b0b0e2b,0x40403e3b1e0bdb3d,0x6df4d6df1e3b1e0b,0xbd84df4c31df45d,0x1e3b4e0b3b0b]) (by decide +kernel)
def n25_d8 : List (List Nat) := ((n25_d8_0 ++ n25_d8_1) ++ (n25_d8_2 ++ (n25_d8_3 ++ n25_d8_4)))
theorem n25_l8 : LevelN true n25_T 8 n25_d8 := (LevelN_append (LevelN_append n25_l8_0 n25_l8_1) (LevelN_append n25_l8_2 (LevelN_append n25_l8_3 n25_l8_4)))
def n25_x8 := toC16 n25_d8
set_option maxHeartbeats 0 in
theorem n25_len8 : 199 = n25_d8.length := by decide +kernel
def n25_d9_0 := decStates xRoots6 wBank 10 12 [0x70a07f0207f0187f,0x7e050fe038fe028f,0x1fc031fc111fc001,0x23b8083f84c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l9_0 : LevelN true n25_T 9 n25_d9_0 := levelStep_fast (nl := 199) (nx := n25_x8) (decHints n25_P 1112 [0x8051df9bff6f82b8,0x2f61f2b2b14f8f3f,0x8e31dfa8f21f81cc,0x5b8ab82e1df51fed,0xf840f4bbb8ab85b8,0x1f8c1fa0f8bb4b40,0xb2e8e1f866f8dd83,0x2f50f8888f884b84,0xbf2bf860f80f46fd,0xf61f4b40f40f4b82,0x8061df9dfda0f8c2,0xf4b2bf82bf00f2bf,0xf8871f74f4b40f40,0xb2bf840f4b870f11,0x40f4b840f84b1e84,0xf82b892f898f82b8,0xf78fd1f8fbfe2f21,0x8530df41f12fb21d,0x5b8a41df5b29f8ab,0xd83d4bbb8abab3d8,0xf8730dff1f8bb4b3,0xe881f853f894f802,0xf34f23f1e84b84b2,0xd3d4b83d3d836f86,0xdf11f8833f5af4b3,0x4b3d83d16f3d8f51,0xf1f841f12f4b3d3d,0xd83d4b803fc8ff2f,0x42b14b884b1e84b3,0xf79f2b459f1601df,0xab1600df73f1ebb6,0x75f9bb1ab15b15b1,0xdfb0f2cf1bb975f1,0x1cf4fcf89fed1af1,0x94941441411418f4,0xb6f79f0d0df463f4,0xdf971df871df73f1,0x75f75f91dbdb1771,0x1e51df80fc0f13f9,0x75f19b00df1199f1,0x1186f15d0df175f9,0x9db1db1975f175f9,0x1e2bd6f2b75f975f,0xfac0dfb5f3a9f83f,0xab2e0bab0b69f359,0xf8e0dfbb2e3bbb3b,0xf3f04fcf1df3ae0d,0xe2bd6f0e2b7c1df3,0xdf2e2b3b3e2b06f5,0xb318f3b9f0e2b3f0,0xdd308fd5f1e3b1e0,0xe0be7f0b0b461df3,0x94f0f0df3cf1e3b0,0xb4e0b3b0b0b791df,0xa9fe5f2b22f2b1e3,0xf4951dfd7f431df4,0xf0df0bab0b0e2b5b,0xabab1e0bb41df0b7,0xfca1dfbb2e3bbb3b,0x492fcdbf1df4ea1d,0x2f0e2b06f2e2b35f,0xf44d8f2b1dfde2b2,0xf0df1e3b1e0bc71d,0xb0b361dfe1f56f5,0x3e3b1e0bf5f0b44f,0x3b0b0b481f4bb1df,0xf93f2b7c1e3b4e0b,0x2b7c251df58f831d,0xf7ca9f28f2b391df,0x8f7c07f7cb9f7ca2,0xf7c1eeb2cebeb2cd,0xfb6f79f6b1df7ccb,0x40df481df381df75,0xb27f5be4febab2cb,0xbbbebababeb2c5be,0xb1eebd4feb511dfe,0xdfa6f76f701dfbbb,0xa1df42f21fe3f902,0xf79f8bf811df26f4,0xeb2c481df381dfb6,0x6f3af2af1eeb2ceb,0x2ca61dfb61dfd2fe,0x91f4eeb2ceba3feb,0xbeb2cc91df23f17f,0xeeb2ceb2cebeb2ce,0xf2b6931df3bf2b62,0xce1df4bf6ae0dff7,0xf0df66bf608fd5f6,0x1df638f7e1df6e65,0x2bfc2f61f5b1df4b,0xaf221df76f801df,0xdf2e0df2cfdc0df,0x7f5b821df1cab63e,0xcbb6abab1c65b1c3,0x61c1c1af1c721df1,0x861df761dfbbbb1c,0x321df3af2af180df,0x1c6e71dff71df13f,0xf7bfa4f61e1c661c,0x1dfc2f61fdbfde1d,0xc921df1c6861df76,0xf1d1df61c1c61c61,0x1df33f5af8af2d1d,0x1c61c661c61c66a9,0x6f3e2b1c1c61c1c6,0xb84f2b2bd6f2b2bd,0x3a2f0e2bab1dfde2,0xf4bf1e3b1e0b31cf,0x9f071df331f3ce1d,0xf3c6fc4f05f36cf1,0x3bab2e0bab0b951d,0x1df4f1dfbb2e3bbb,0x47f3c5fb8f4af33f,0xf1e3b0e0b64f0b0b,0x91df02fa31df8d1d,0xb1e3b4e0b3b0b0bf,0xb2b22f6e2b84f2b2,0xdf2e2b3b3e2b22f2,0x81df1107f0e2ba12,0x9f105f195fc11df5,0xb1e0bb81dfa81df5,0x61df66f49f6bf1e3,0x4f0b39f0b0b0e2be,0xf16d1df3e3b1e0b5,0xb3bab2e0bab0b153,0xe1df3e1dfbb2e3bb,0xdf168fb4fc02df14,0xe3b4e0b3b0b0b291,0x1df2b4411434341,0x8f5cf42b105f12b3,0x2df49494144109fe,0x811df26f7b1df410,0xdf3781df373f18bf,0x1b391331781dfb40,0xf75f1346f3321df9,0x19600df1148f1173,0x5b1ab1134f18cf19,0x9c40df1bb9ab15b1,0x9af6f1dfbb1c40df,0xdfc9f17f1df5f1df,0xcf8c0df5c0df6c0,0xdf1c40df91451df1,0xc40df9db1db19600,0x56f349f2e3c40df9,0x32b383831b31b2e3,0x3e6fff0df32b34af,0xfa4f31b31b2e3c0f,0xf3a0f8dbfde1df7b,0x3171df180df3171d,0xf1bc1f3c1fb3fc1f,0xa1df8825f1bc1fc1,0x1f3c9f3c31df24f0,0x1f3c1f1b34cf85fd,0xab35b3ab383831bc,0x1f3bb1b4b881b5b3,0xa0f2bf8c1f1bbb3c,0xf39f0be7f0b64f0b,0xb5b0bf5f44f0b54,0xccf0bfb0bfb0b43f,0x99f48fa3f8b1df0b,0x91df5b5ba5f981df,0xfb3f921df1efb0,0xbcf1efb0eab271df,0xbfb1a1df16fb02df,0xdf5b5e1df5b0efb5,0x1efb5b9c0]) n25_cfg n25_l8 n25_len8 rfl (by decide +kernel)
def n25_d9 : List (List Nat) := n25_d9_0
theorem n25_l9 : LevelN true n25_T 9 n25_d9 := n25_l9_0
def n25_x9 := toC16 n25_d9
set_option maxHeartbeats 0 in
theorem n25_len9 : 12 = n25_d9.length := by decide +kernel
def n25_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l10_0 : LevelN true n25_T 10 n25_d10_0 := levelStep_fast (nl := 12) (nx := n25_x9) (decHints n25_P 50 [0xb11f2bf3f2b21f2b,0xbbb2bab2bab2bcd2,0x92fe1f2b61f2bbb2,0x1ebb1eabfd04f80f,0xfabab9ded70fe3f,0xf31f14f1ebb0eab6,0xbb4eabbbababddd1,0x1e]) n25_cfg n25_l9 n25_len9 rfl (by decide +kernel)
def n25_d10 : List (List Nat) := n25_d10_0
theorem n25_l10 : LevelN true n25_T 10 n25_d10 := n25_l10_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 11 := lowSearch n25_B n25_l10 (by decide +kernel)

def raw : Nat := 3978709496577912800
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n25_T) (V := 13) (p0 := 8) (p1 := 12) (p2 := 13) (p3 := 47)
    (by decide +kernel) (by decide +kernel) n25_B n25_L h hlt

end PEqualNP.Outside.V_meta_130074__k13

theorem PEqualNP.Outside.V_meta_130074__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978709496577912800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978709496577912800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130074__k13.upper, PEqualNP.Outside.V_meta_130074__k13.lower⟩
