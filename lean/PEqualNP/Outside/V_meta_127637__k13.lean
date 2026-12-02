import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127637__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 1012762419733073422
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17216961135462248174
def w3 : Nat := 17361641481138401520
def w4 : Nat := 723401728380766730
def w5 : Nat := 12297829382473034410
def w6 : Nat := 5497853135693827148
def w7 : Nat := 9838263505978427528
def w8 : Nat := 4919131752989213764
def w9 : Nat := 12252792698994076170
def w10 : Nat := 18377781652132396810
def w11 : Nat := 18386788988828188458
def w12 : Nat := 18229723555195321596
def w13 : Nat := 18374966859414961920
def w14 : Nat := 18429010879589711808
def w15 : Nat := 12153149036796881064
def w16 : Nat := 13889313184910721216
def w17 : Nat := 12250540864820128258
def w18 : Nat := 18413248040372076424
def w19 : Nat := 868082074056920076
def w20 : Nat := 11574427654092267680
def w21 : Nat := 18432388630850633676
def w22 : Nat := 57421771435671756
def w23 : Nat := 2459565876494606882
def w24 : Nat := 3038287259199220266
def w25 : Nat := 70932776479359228
def w26 : Nat := 9982943851654580874
def w27 : Nat := 18378344610675883788
def w28 : Nat := 12288259087233755784
def w29 : Nat := 47851476196393130
def w30 : Nat := 18446462603027742720
def w31 : Nat := 18442521884633399280
def w32 : Nat := 17506321826814554866
def w33 : Nat := 15914838024376868060
def w34 : Nat := 18085043209519168250
def w35 : Nat := 3472328296227680304
def w36 : Nat := 5787213827046133840
def w37 : Nat := 17940362863843014904
def w38 : Nat := 14178673876263027908
def w39 : Nat := 10127624197330734220
def w40 : Nat := 67555025218437360
def w41 : Nat := 5835065303242526970
def w42 : Nat := 15875430926332779600
def w43 : Nat := 1085099229611756544
def w44 : Nat := 18446650250148948650
def w45 : Nat := 17207390840222969548
def w46 : Nat := 17578572591318409890
def w47 : Nat := 17361553176610775200
def w48 : Nat := 18446740710750158064
def w49 : Nat := 192062347587246
def w50 : Nat := 12538212680541974016
def w51 : Nat := 18446475848706886668
def w52 : Nat := 17072773104707480750
def w53 : Nat := 228475080331212
def w54 : Nat := 12659530225188581290
def w55 : Nat := 18446612720724707464
def w56 : Nat := 18446727516610621680
def w57 : Nat := 7378697629483820646
def w58 : Nat := 18446712063318287074
def w59 : Nat := 249460290544354
def w60 : Nat := 17149969068787297792
def w61 : Nat := 66992066674950382
def w62 : Nat := 262705969688302
def w63 : Nat := 225176545447116
def w64 : Nat := 18446500132451983906
def w65 : Nat := 18446674533894045888
def w66 : Nat := 8246779703540740722
def w67 : Nat := 12610271374108307200
def w68 : Nat := 18446550907555369040
def w69 : Nat := 18446479095702163200
def w70 : Nat := 18446537661876225092
def w71 : Nat := 12297904441321516782
def w72 : Nat := 18446639212082995360
def w73 : Nat := 83889301245004
def w74 : Nat := 3673304496252531450
def w75 : Nat := 14482108531202509050
def w76 : Nat := 278159262022908
def w77 : Nat := 14468034567615334600
def w78 : Nat := 3617008641903833650
def w79 : Nat := 18446517793357509170
def w80 : Nat := 18446518652350968570
def w81 : Nat := 56049323225850
def w82 : Nat := 275951648832250
def w83 : Nat := 18446686903399861248
def w84 : Nat := 3746769465191117562
def w85 : Nat := 18446683579095173370
def w86 : Nat := 18084822448200102450
def w87 : Nat := 17279449533789302732
def w88 : Nat := 4669178159680995532
def w89 : Nat := 10137194492570012846
def w90 : Nat := 14766965554206919918
def w91 : Nat := 11719107999768421026
def w92 : Nat := 18446704839183293520
def w93 : Nat := 18446518678120772352
def w94 : Nat := 12297679264776069666
def w95 : Nat := 14699991423315401808
def w96 : Nat := 88304527626320
def w97 : Nat := 14699973487531969536
def w98 : Nat := 225322574335214
def w99 : Nat := 18446463333172183210
def w100 : Nat := 913681716079365294
def w101 : Nat := 18226345803934399728
def w102 : Nat := 48076068626287854
def w103 : Nat := 13892690936171643084
def w104 : Nat := 14757170958595522764
def w105 : Nat := 3746751529407685290
def w106 : Nat := 14771675569963632810
def w107 : Nat := 242236155550800
def w108 : Nat := 126787434607440
def w109 : Nat := 14757320200119158920
def w110 : Nat := 12587190073825341102
def w111 : Nat := 16339308766166049472
def w112 : Nat := 13245679143948
def w113 : Nat := 18446478047730142732
def w114 : Nat := 264913582878960
def w115 : Nat := 1012199461189586444
def w116 : Nat := 262559940800204
def w117 : Nat := 14757183328101338124
def w118 : Nat := 17207143724984569356
def w119 : Nat := 18446649520004508160
def w120 : Nat := 18446720713382423232
def w121 : Nat := 18446653969590627852
def w122 : Nat := 12541590431802895884
def w123 : Nat := 12249977906276641280
def w124 : Nat := 16915778314696714944
def w125 : Nat := 258110354680512
def w126 : Nat := 191366562885132
def w127 : Nat := 12249982355862760972
def w128 : Nat := 12250053549240676044
def w129 : Nat := 5832254960111211772
def w130 : Nat := 17207386390636849856
def w131 : Nat := 17207319646845054476
def w132 : Nat := 278142082153720
def w133 : Nat := 268220707697650
def w134 : Nat := 18446518824149660450
def w135 : Nat := 18446475857296821262
def w136 : Nat := 6148909172203540560
def w137 : Nat := 18446727559560294650
def w138 : Nat := 18446674714282672362
def w139 : Nat := 18446476544491588782
def w140 : Nat := 17361654726817545468
def w141 : Nat := 1085086078421893130
def w142 : Nat := 14757183877857152140
def w143 : Nat := 280375465148160
def w144 : Nat := 13901135314323947754
def w145 : Nat := 1080880403494997760
def w146 : Nat := 6075448601311466576
def w147 : Nat := 278107722415344
def w148 : Nat := 14700027294882266352
def w149 : Nat := 17316618008978848852
def w150 : Nat := 18226253101360261280
def w151 : Nat := 3689330050029789730
def w152 : Nat := 18226327868150967456
def w153 : Nat := 17577728157798146720
def w154 : Nat := 3674993371882992384
def w155 : Nat := 14973500678864670600
def w156 : Nat := 18446740762289765628
def w157 : Nat := 187647121205930
def w158 : Nat := 281251638476748
def w159 : Nat := 69320772173580
def w160 : Nat := 4340410370284600380
def w161 : Nat := 18446528831423462460
def w162 : Nat := 66228395719740
def w163 : Nat := 18391855615719571260
def w164 : Nat := 16888756304609340
def w165 : Nat := 268005959332800
def w166 : Nat := 14754017507706719424
def w167 : Nat := 12297833797699415726
def w168 : Nat := 18446641419696186018
def w169 : Nat := 48977393283367086
def w170 : Nat := 280427004755724
def w171 : Nat := 868349255382531852
def w172 : Nat := 14757451334060670924
def w173 : Nat := 12577619778586062476
def w174 : Nat := 281406257299440
def w175 : Nat := 868346987639799036
def w176 : Nat := 18374877798973091328
def w177 : Nat := 71776866402238638
def w178 : Nat := 17361643688751592178
def w179 : Nat := 3688504376926679856
def w180 : Nat := 12658122850304700330
def w181 : Nat := 11577242446809702570
def w182 : Nat := 14973571339666640844
def w183 : Nat := 12443072686692674734
def w184 : Nat := 13889369260003750848
def w185 : Nat := 12297917687000660730
def w186 : Nat := 3732415143318664140
def w187 : Nat := 15948895895271365712
def w188 : Nat := 2497864993235153658
def w189 : Nat := 1084258154755919628
def w190 : Nat := 12659248767391674286
def w191 : Nat := 18446479147241770764
def w192 : Nat := 18432123923426184972
def w193 : Nat := 18374702976624234240
def w194 : Nat := 12297834897211043758
def w195 : Nat := 3675205508907725808
def w196 : Nat := 49258868260143278
def w197 : Nat := 1085099281151364108
def w198 : Nat := 12659529142856822446
def w199 : Nat := 18379189035606212364
def w200 : Nat := 12610270274596679168
def w201 : Nat := 12250052673067347456
def w202 : Nat := 47851768254169326
def w203 : Nat := 18446648042535757992
def w204 : Nat := 18442296759627559728
def w205 : Nat := 1081092385900908492
def w206 : Nat := 3689347710935314994
def w207 : Nat := 14757397466580831950
def w208 : Nat := 18446518884279202608
def w209 : Nat := 3689348801857008432
def w210 : Nat := 12297834880031174570
def w211 : Nat := 12297818387356754090
def w212 : Nat := 14757398557502525388
def w213 : Nat := 918748342970748096
def w214 : Nat := 1148435428713435120
def w215 : Nat := 13838646915996893196
def w216 : Nat := 18446687728033582272
def w217 : Nat := 14757324598165671048
def w218 : Nat := 14699974312165690560
def w219 : Nat := 14757448241684217084
def w220 : Nat := 18432335854292488140
def w221 : Nat := 14974415764596969420
def w222 : Nat := 13889313236450328780
def w223 : Nat := 1085102528146640640
def w224 : Nat := 18446736347063384312
def w225 : Nat := 273744035641592
def w226 : Nat := 123626338676848
def w227 : Nat := 1085094865924982792
def w228 : Nat := 9838387132317104376
def w229 : Nat := 16348879061405328098
def w230 : Nat := 15453292334606
def w231 : Nat := 18446480263933267984
def w232 : Nat := 18446729724223812338
def w233 : Nat := 267121196069618
def w234 : Nat := 229591771828432
def w235 : Nat := 1085088243085410818
def w236 : Nat := 2459795468266435314
def w237 : Nat := 17651002172490708212
def w238 : Nat := 18446656872988520624
def w239 : Nat := 17361657973812822000
def w240 : Nat := 17072280789786094828
def w241 : Nat := 260498356497644
def w242 : Nat := 6510615555426900570
def w243 : Nat := 12442509728149187756
def w244 : Nat := 11574511543393512684
def w245 : Nat := 18014673391583296000
def w246 : Nat := 18446683364346808520
def w247 : Nat := 18446687779573189836
def w248 : Nat := 18446738554676574970
def w249 : Nat := 18084988019189401800
def w250 : Nat := 345656545701004492
def w251 : Nat := 18084768331612160250
def w252 : Nat := 14902075604643794638
def w253 : Nat := 227384158637774
def w254 : Nat := 18397485201154441040
def w255 : Nat := 242837450972380
def w256 : Nat := 18446617135951088780
def w257 : Nat := 14757412919873166556
def w258 : Nat := 14757324615345540236
def w259 : Nat := 3684563667122271010
def w260 : Nat := 17364456273855836410
def w261 : Nat := 8309268101867795280
def w262 : Nat := 17577817561837401072
def w263 : Nat := 12659491613432581260
def w264 : Nat := 5787368359969479900
def w265 : Nat := 5787406241581039440
def w266 : Nat := 4957412933946328268
def w267 : Nat := 14465782733441386688
def w268 : Nat := 18082228416801733360
def w269 : Nat := 18446738511726902000
def w270 : Nat := 275908699159280
def w271 : Nat := 75642964034764
def w272 : Nat := 88991722393840
def w273 : Nat := 1085097030588500480
def w274 : Nat := 14757382013288497344
def w275 : Nat := 12250066897999035120
def w276 : Nat := 18422818335611355050
def w277 : Nat := 281105609588650
def w278 : Nat := 18228597638108347640
def w279 : Nat := 18446687487515413640
def w280 : Nat := 14738254668489084040
def w281 : Nat := 17578380520380888050
def w282 : Nat := 1083695196212432650
def w283 : Nat := 868645032600407054
def w284 : Nat := 14719114078010526788
def w285 : Nat := 13891565019084669128
def w286 : Nat := 264956532551930
def w287 : Nat := 17316604797659443280
def w288 : Nat := 224592429894724
def w289 : Nat := 264226388111440
def w290 : Nat := 16492674420480
def w291 : Nat := 48115702584504570
def w292 : Nat := 6124988953138320640
def w293 : Nat := 18229630835441313960
def w294 : Nat := 1085097073538173450
def w295 : Nat := 18374873400926579200
def w296 : Nat := 18229719139968940280
def w297 : Nat := 17578660895846036210
def w298 : Nat := 17365775344212091050
def w299 : Nat := 57496538226377932
def w300 : Nat := 868084281670110734
def w301 : Nat := 17361652519204354810
def w302 : Nat := 17361464872083148880
def w303 : Nat := 868260890725363374
def w304 : Nat := 18446515585744318512
def w305 : Nat := 4539697694678990592
def w306 : Nat := 4543075445939912460
def w307 : Nat := 17564306556793713600
def w308 : Nat := 14970193588405718976
def w309 : Nat := 4557430618215890688
def w310 : Nat := 13889382454143287232
def w311 : Nat := 18162168529976884236
def w312 : Nat := 18229458641612442636
def w313 : Nat := 92719754007636
def w314 : Nat := 1082331758844
def w315 : Nat := 18229722472863562752
def w316 : Nat := 17510262536618963712
def w317 : Nat := 18446742978492890880
def w318 : Nat := 17294086455919964160
def w319 : Nat := 18446654665375329966
def w320 : Nat := 178816668443298
def w321 : Nat := 18446743030032498444
def w322 : Nat := 267181325611776
def w323 : Nat := 17578660955975578368
def w324 : Nat := 18446743184651321136
def w325 : Nat := 14974414888423640832
def w326 : Nat := 18446725016939654826
def w327 : Nat := 53807350296816
def w328 : Nat := 16544214028044
def w329 : Nat := 264707424448704
def w330 : Nat := 17361658025352429564
def w331 : Nat := 17365019232399323388
def w332 : Nat := 264965122486524
def w333 : Nat := 1085086087011827724
def w334 : Nat := 57685860384829692
def w335 : Nat := 5859272520612467024
def w336 : Nat := 18446730815145505776
def w337 : Nat := 268212117763056
def w338 : Nat := 1085089334007104256
def w339 : Nat := 18446744009285042160
def w340 : Nat := 18374967890207113200
def w341 : Nat := 18442465603381939392
def w342 : Nat := 18379132960513182732
def w343 : Nat := 11574429861705458338
def w344 : Nat := 723406143607148046
def w345 : Nat := 18085034379066405618
def w346 : Nat := 11574436484545030312
def w347 : Nat := 5787218242272515156
def w348 : Nat := 17294099650059500544
def w349 : Nat := 67555076758044924
def w350 : Nat := 17361429550272098352
def w351 : Nat := 18374967735588290508
def w352 : Nat := 1080880455034605324
def w353 : Nat := 18374742559042843392
def w354 : Nat := 17294100526232829132
def w355 : Nat := 18446726485818470400
def w356 : Nat := 67779377130163452
def w357 : Nat := 18446463633819894000
def w358 : Nat := 11038065953290
def w359 : Nat := 18216212550151634124
def w360 : Nat := 277953103592652
def w361 : Nat := 225125005839552
def w362 : Nat := 56281251459888
def w363 : Nat := 225382703877372
def w364 : Nat := 18446686954939468812
def w365 : Nat := 18446655747707088810
def w366 : Nat := 211982405910732
def w367 : Nat := 14757390843741259976
def w368 : Nat := 14757386428514878660
def w369 : Nat := 12297820552020271778
def w370 : Nat := 14757395207428033728
def w371 : Nat := 14757382064828104908
def w372 : Nat := 2459707163738808994
def w373 : Nat := 17216890491840147118
def w374 : Nat := 3674993578041422640
def w375 : Nat := 57632877668253900
def w376 : Nat := 18229723503655714032
def w377 : Nat := 17578661986767729648
def w378 : Nat := 868085372591804172
def w379 : Nat := 5787219324604274000
def w380 : Nat := 13889326379050257600
def w381 : Nat := 8102099357864587376
def w382 : Nat := 16204198715729174752
def w383 : Nat := 18374403900871474942
def w384 : Nat := 1157442765409226768
def w385 : Nat := 18446725308997431022
def w386 : Nat := 15046755950319947984
def w387 : Nat := 4629771061636907072
def w388 : Nat := 289360691352306692
def w389 : Nat := 12731870419501494448
def w390 : Nat := 75058848482372
def w391 : Nat := 18446473641093696010
def w392 : Nat := 5832250510525092080
def w393 : Nat := 17339123139398922400
def w394 : Nat := 14757432788391882478
def w395 : Nat := 14757245141270676548
def w396 : Nat := 16927600444109941482
def w397 : Nat := 211930866303168
def w398 : Nat := 6076574518398440532
def w399 : Nat := 13455272147882261178
def w400 : Nat := 52982716575792
def w401 : Nat := 14974187289516638208
def w402 : Nat := 17197820544983690922
def w403 : Nat := 3526372316402430192
def w404 : Nat := 17348130476094714048
def w405 : Nat := 17307597460963651632
def w406 : Nat := 18446463479201071308
def w407 : Nat := 13522827173100698538
def w408 : Nat := 13902824189954408688
def w409 : Nat := 6148895926524396612
def w410 : Nat := 17361588498421825728
def w411 : Nat := 18062524867779689130
def w412 : Nat := 922126094231669964
def w413 : Nat := 14770906264011328764
def w414 : Nat := 14703351238792891404
def w415 : Nat := 3689345503322124336
def w416 : Nat := 14757394382794312704
def w417 : Nat := 3689348595698578176
def w418 : Nat := 17361640450346250240
def w419 : Nat := 12297922840961417130
def w420 : Nat := 17361377598347673840
def w421 : Nat := 18446744069414584320

def s0_T : Nat := 14033993530586874562
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,64,128]
def s0_QM : List Nat := [1,4,8,16,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,2,1]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w2,w3],[w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 8391460049216894068
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 4 2 4 85 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 13599952493558414524
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,128]
def s2_QM : List Nat := [1,2,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,3,1]]
def s2_d_1 : List (List Nat) := [[w6,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w7,w1,w3],[w8,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 6323713318989223874
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (1085102592571150095,3,[1,0,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (17361641481138401520,3,[0,3,1],false) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_4 : SliceProp true s3_R s3_T (3689348814741910323,3,[2,0,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_5 : SliceProp true s3_R s3_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[1,0,3],false),(17361641481138401520,3,[0,3,1],false),(12297829382473034410,4,[3,1,2],true),(3689348814741910323,3,[2,0,3],false),(14757395258967641292,3,[0,3,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_5
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2)]),(1,[]),(2,[]),(3,[]),(0,[]),(3,[(3,0,1)]),(4,[]),(5,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,6,7,8,9,10,12,14],[0,2,3,4,5,11,13,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,64,128,256,512,1024,4096,16384]
def s3_QM : List Nat := [1,4,8,16,32,2048,8192,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 8 8 255 8 8 256 72340172838076673 18446744073709551615 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[6,3,4,2,1,7,0,10,8,11,9,12,13,17,23,5],[15,16,19,22,14,28,33,32,18,38,20,40,24,44,45,21]]
def s3_d_3 : List (List Nat) := [[w9,w1,w3,w10],[w5,w1,w3,w11],[w5,w12,w13,w14],[w15,w5,w16,w13],[w17,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 5 = s3_d_3.length := rfl
def s3_d_4_0 : List (List Nat) := [[w5,w1,w3,w13,w18],[w19,w20,w5,w1,w13],[w7,w5,w3,w13,w21],[w5,w1,w3,w13,w10],[w5,w1,w3,w10],[w4,w5,w16,w1,w13],[w22,w23,w5,w3,w13],[w24,w5,w1,w3,w13],[w5,w1,w3,w13,w14],[w5,w16,w12,w13],[w15,w5,w1,w3,w13],[w22,w5,w3,w12,w13],[w25,w5,w1,w3,w13],[w26,w5,w1,w3,w13],[w5,w1,w3,w13,w27],[w19,w5,w3,w13,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_0 : LevelN true s3_T 4 s3_d_4_0 := levelStep_fast (nl := 5) (nx := s3_x_3) (decHints s3_P 21 [3474934639180867654,11602183]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4_1 : List (List Nat) := [[w28,w5,w1,w3,w13],[w9,w5,w1,w3,w13],[w9,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_1 : LevelN true s3_T 4 s3_d_4_1 := levelStep_fast (nl := 5) (nx := s3_x_3) (decHints s3_P 4 [26723]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4 : List (List Nat) := (s3_d_4_0 ++ s3_d_4_1)
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := (LevelN_append s3_l_4_0 s3_l_4_1)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 19 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w7,w5,w1,w3,w13],[w4,w5,w1,w3,w13],[w29,w5,w1,w3,w13],[w5,w16,w1,w3,w13],[w5,w1,w3,w12,w13],[w19,w5,w1,w3,w13],[w5,w1,w3,w13,w21],[w22,w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 19) (nx := s3_x_4) (decHints s3_P 170 [1157742323005657360,10601772817646123696,3682561382896775947,1301895657993278139,480258970816529,3592465313249127204,12898444930325852929,2522016620527727406,14226936300211675275,4846473541588423953,154180942436499491,146281550705722371,34]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 8 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (decHints s3_P 24 [13337148724740172568,4290560846840775088,2]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 8610864948890824716
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,22,23),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,13,14,16,19,21,22,25,26],[0,5,6,9,23,27])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8192,16384,65536,524288,2097152,4194304,33554432,67108864]
def s4_QM : List Nat := [1,32,64,512,8388608,134217728]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 9 6 64 285942833483841 18014398509481983 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_7 : List (List Nat) := [[w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelN true s4_T 7 s4_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [110560]) s4_cfg (LevelN_nil true s4_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_l_7 (by decide +kernel)

def s5_T : Nat := 9184105678446559092
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,4,8,11,13,14],[0,3,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,16,256,2048,8192,16384]
def s5_QM : List Nat := [1,8,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 7 6 3 8 37449 262143 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,0,3,1]]
def s5_d_3 : List (List Nat) := [[w7,w1,w3,w13],[w5,w1,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 4 [12816]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 9114861777597660798
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64]
def s6_QM : List Nat := [1,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s6_d_2 : List (List Nat) := [[w7,w2,w3],[w5,w1,w32],[w26,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 3 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w7,w5,w1,w3],[w5,w1,w2,w3],[w4,w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 3) (nx := s6_x_2) (decHints s6_P 4 [8448]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 3 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 12 [205163978892336]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 6915382748194037752
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,5,6,9,10,12],[1,2,13])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,512,1024,4096]
def s7_QM : List Nat := [2,4,8192]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 7 6 3 8 37449 262143 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := [[w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [53216]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 18164420364150832148
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[3,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,4,11,13,14],[0,3,5,6,9])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,16,2048,8192,16384]
def s8_QM : List Nat := [1,8,32,64,512]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 5 5 32 1082401 33554431 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 8536140394893047414
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,16,32,64]
def s9_QM : List Nat := [1,8,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,1,3]]
def s9_d_1 : List (List Nat) := [[w5,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w5,w1,w34],[w35,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12321]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 1446803456761533460
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,16]
def s10_QM : List Nat := [1,8,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 2 4 16 17 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w2,w34],[w8,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w5,w1,w34],[w8,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [12306]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 3761688987579986996
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,16,32]
def s11_QM : List Nat := [1,2,8,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w1,w37],[w38,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w7,w1,w3],[w8,w1,w3],[w1,w3,w34],[w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 8970181431921507452
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,64]
def s12_QM : List Nat := [1,2,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,1]]
def s12_d_1 : List (List Nat) := [[w39,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w7,w1,w3],[w8,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 1 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [12321]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 6878227484323897204
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(71777214294589695,3,[0,1,2],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,4,5,6,8,11,12,14],[0,3,7,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,16,32,64,256,2048,4096,16384]
def s13_QM : List Nat := [1,8,128,8192,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 4 4 31 8 5 32 35468117025 1099511627775 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,3,0,5,1,4,6]]
def s13_d_3 : List (List Nat) := [[w28,w3,w13,w21],[w5,w3,w21,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w5,w3,w13,w21],[w5,w1,w3,w13,w31],[w40,w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 9 [12887213378]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 3 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (decHints s13_P 14 [7142709369256153568,2]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 3995879741670569844
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,4,5,6,8,9,10],[0,1,3,7,11,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,16,32,64,256,512,1024]
def s14_QM : List Nat := [1,2,8,128,2048,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 7 6 64 69810262081 4398046511103 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [36832]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 18068717411758045888
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [64,128,2048,4096]
def s15_QM : List Nat := [4,8,16,32,256]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 31 4 5 32 33825 1048575 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 2251619983928810610
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,5,[3,0,2,4],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,6,[1,3,2,4],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (12297829382473034410,5,[4,1,3,2],true) := mkSlice (w := 1) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (4919131752989213764,4,[2,4,3],false) := mkSlice (w := 2) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (281470681808895,7,[0,1,3,2],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (723401728380766730,4,[4,1,3],true) := mkSlice (w := 1) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (187647121205930,4,[2,1,3],true) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (6124988953138320640,5,[1,2,4],false) := mkSlice (w := 8) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (18374966859414961920,6,[0,2,1,4],false) := mkSlice (w := 8) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (1095216660735,3,[1,0,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (56294136361779,3,[3,0,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (17361641481138401520,4,[3,4,1,0],true) := mkSlice (w := 4) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (225176545447116,3,[0,2,3],false) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (280375465148160,3,[0,2,1],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,5,[3,0,2,4],false),(6148914691236517205,6,[1,3,2,4],false),(12297829382473034410,5,[4,1,3,2],true),(4919131752989213764,4,[2,4,3],false),(281470681808895,7,[0,1,3,2],false),(723401728380766730,4,[4,1,3],true),(57421771435671756,4,[0,2,4],false),(187647121205930,4,[2,1,3],true),(71777214294589695,6,[1,0,2,4],false),(6124988953138320640,5,[1,2,4],false),(18374966859414961920,6,[0,2,1,4],false),(23925738098196565,4,[1,2,4],false),(16557098929935,4,[0,1,3],false),(3674993371882992384,3,[0,2,4],false),(1095216660735,3,[1,0,2],false),(56294136361779,3,[3,0,2],false),(17361641481138401520,4,[3,4,1,0],true),(225176545447116,3,[0,2,3],false),(280375465148160,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_18
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(3,0,1)]),(7,[]),(8,[(2,0,2),(1,4,1)]),(8,[]),(9,[]),(10,[]),(8,[(2,0,3),(1,1,3)]),(11,[]),(8,[(1,1,3),(1,2,3)]),(9,[(2,0,1),(1,3,2)]),(12,[]),(10,[(3,1,2),(1,4,0)]),(13,[]),(0,[(1,2,3)]),(8,[(1,1,3),(0,4,0)]),(6,[(1,0,2)]),(14,[]),(15,[]),(9,[(0,1,2),(1,1,2)]),(8,[(2,0,2),(3,4,1)]),(9,[(2,0,1)]),(5,[(1,0,2)]),(7,[(3,0,1)]),(4,[(1,1,3),(0,4,0)]),(12,[(2,0,2)]),(4,[(2,2,3),(1,4,1)]),(16,[]),(1,[(2,2,3)]),(1,[(1,2,3)]),(12,[(1,0,1)]),(10,[(0,0,1)]),(4,[(2,1,3),(1,4,0)]),(4,[(2,1,3)]),(0,[(0,0,1)]),(17,[]),(4,[(2,0,1)]),(8,[(1,2,3)]),(9,[(1,1,2)]),(12,[(2,0,1)]),(4,[(2,0,1),(1,4,3)]),(4,[(2,1,3),(2,0,1)]),(1,[(0,2,3)]),(10,[(2,1,3)]),(18,[]),(9,[(2,0,2)]),(8,[(1,1,2),(0,4,0)]),(10,[(2,1,2)]),(9,[(3,0,1)]),(6,[]),(9,[(1,0,2)]),(4,[(1,0,3),(2,1,3)]),(5,[(3,0,1)]),(5,[(1,0,1)]),(9,[(1,0,1)]),(8,[(1,1,3)]),(4,[(3,1,2),(1,4,3)]),(5,[(3,0,2)]),(4,[(1,1,2),(0,4,0)]),(8,[(2,2,3)]),(9,[(3,1,2)]),(9,[(0,0,1)]),(9,[(2,1,2)]),(4,[(2,0,2),(1,4,3)]),(10,[(1,1,3)]),(4,[(2,0,2),(0,1,2)]),(4,[(2,0,2),(2,2,3)]),(4,[(1,1,3),(0,0,1)]),(4,[(2,1,3),(3,4,0)]),(9,[(3,0,2)]),(4,[(3,1,2),(3,4,0)]),(4,[(3,1,2),(0,0,1)]),(4,[(1,1,3)]),(4,[(1,2,3)]),(4,[(2,1,3),(1,1,2)]),(4,[(2,2,3),(3,4,0)]),(4,[(3,1,2),(2,4,3)]),(11,[(3,0,1)]),(4,[(2,1,3),(1,4,2)]),(4,[(1,1,2),(2,4,3)]),(4,[(1,1,2),(1,4,3)]),(10,[(2,1,2),(1,4,3)]),(4,[(0,1,2),(1,4,3)]),(4,[(3,1,2)]),(4,[(1,1,2),(2,2,3)]),(10,[(2,1,3),(1,4,2)]),(1,[(2,2,3),(3,4,0)]),(4,[(1,1,2)]),(4,[(3,1,2),(1,2,3)]),(4,[(2,0,3)]),(4,[(2,2,3)]),(12,[(1,0,2)]),(4,[(0,0,1),(1,4,3)]),(4,[(0,0,1)]),(4,[(0,0,2),(1,4,3)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(0,1,2)]),(9,[(0,1,2)]),(4,[(2,1,3),(3,4,2)]),(4,[(2,1,2),(1,4,3)]),(4,[(2,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,4,5,6,10,11,12,14,16,17,18,19,20,21,24,25,26,27,28],[0,2,3,7,8,9,13,15,22,23,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,16,32,64,1024,2048,4096,16384,65536,131072,262144,524288,1048576,2097152,16777216,33554432,67108864,134217728,268435456]
def s16_QM : List Nat := [1,4,8,128,256,512,8192,32768,4194304,8388608,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 107 107 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[5,0,2,1,9,3,7,11,4,6,16,18,32,10,54,13],[38,19,34,37,23,40,64,8,33,69,48,42,22,77,49,27],[61,43,58,17,39,62,79,59,73,92,88,41,84,30,36,55],[78,100,101,26,67,102,95,60,68,44,80,45,94,98,106,107],[111,114,20,121,50,162,108,109,110,112,25,116,122,138,247,268],[270,294,28,31,115,120,124,129,130,131,133,57,146,157,159,160],[174,187,189,202,216,222,266,271,293,295,300,318,324,326,328,113],[118,46,119,126,127,51,134,137,140,142,144,150,152,158,161,170],[171,186,188,204,211,215,217,224,245,251,256,260,265,269,276,288],[290,299,301,309,321,322,323,327,375,439,14,35,117,123,128,132],[139,141,154,155,156,163,164,168,173,175,176,178,181,183,184,185],[197,200,201,203,205,206,207,213,218,221,225,229,234,237,238,239],[240,246,250,254,257,261,272,273,275,279,283,284,286,291,292,305],[306,307,313,315,319,330,331,334,337,340,341,394,125,135,136,143],[145,147,148,149,151,153,165,166,167,169,179,182,192,198,199,209],[210,212,219,220,223,226,227,230,232,233,235,236,241,242,243,244],[248,81,252,253,255,264,267,274,280,281,282]]
def s16_d_4 : List (List Nat) := [[w41,w1,w42,w3,w30],[w29,w43,w36,w1,w30],[w43,w36,w1,w13,w44],[w45,w3,w46,w13,w30],[w5,w1,w47,w13,w48],[w49,w50,w1,w3,w51],[w1,w52,w3,w13,w30],[w53,w54,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 8 = s16_d_4.length := rfl
def s16_d_5_0 : List (List Nat) := [[w1,w2,w3,w13,w55,w56],[w57,w1,w3,w13,w30,w56],[w5,w1,w3,w13,w30,w58],[w59,w5,w1,w3,w13,w30],[w5,w1,w60,w3,w30,w51],[w61,w5,w1,w3,w30,w51],[w62,w5,w1,w3,w13,w51],[w63,w0,w5,w1,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 7 [8725265]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w63,w5,w1,w60,w3,w56],[w63,w61,w5,w1,w3,w56],[w5,w1,w3,w13,w64,w65],[w5,w1,w3,w13,w51,w64],[w66,w67,w1,w3,w30],[w63,w23,w1,w3,w13,w68],[w23,w1,w3,w46,w13,w30],[w23,w1,w47,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 13 [1688877351405568]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w5,w1,w3,w13,w69,w70],[w63,w71,w1,w3,w13,w72],[w73,w71,w1,w3,w13,w72],[w74,w36,w1,w3,w13,w30],[w36,w75,w1,w3,w13,w30],[w76,w5,w77,w3,w13,w30],[w78,w5,w3,w13,w30,w51],[w5,w1,w3,w13,w79,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 4 [817]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w63,w78,w5,w3,w13,w56],[w5,w1,w3,w13,w30,w80],[w81,w5,w1,w3,w13,w30],[w82,w5,w1,w3,w13,w83],[w84,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w85],[w5,w1,w3,w86,w13,w56],[w29,w39,w67,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 3 [51987]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w39,w5,w67,w87,w3,w30],[w88,w39,w5,w67,w3,w30],[w41,w39,w1,w3,w13,w30],[w36,w89,w1,w3,w13,w30],[w36,w39,w90,w3,w13,w30],[w29,w88,w36,w1,w3,w30],[w19,w91,w67,w1,w3,w30],[w5,w1,w3,w13,w30,w92]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 10 [55603396522820]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w5,w1,w3,w13,w93,w68],[w63,w94,w1,w3,w13,w68],[w5,w95,w1,w3,w13,w30],[w96,w5,w1,w3,w13,w83],[w36,w41,w97,w1,w3,w30],[w98,w36,w1,w3,w13,w30],[w63,w36,w1,w3,w13,w99],[w100,w36,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 11 [3170779574664501028,203]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w29,w36,w1,w42,w3,w30],[w29,w36,w1,w3,w101,w30],[w29,w36,w1,w3,w30,w83],[w102,w36,w1,w3,w13,w30],[w29,w36,w103,w1,w3,w30],[w29,w36,w104,w1,w3,w30],[w1,w42,w3,w13,w30,w44],[w36,w1,w3,w13,w44,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 10 [17634241276225565711,192]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w105,w36,w1,w3,w13,w30],[w36,w1,w106,w3,w13,w30],[w107,w5,w1,w3,w13,w30],[w43,w36,w5,w1,w13,w30],[w108,w5,w1,w3,w13,w30],[w19,w45,w3,w13,w30,w44],[w109,w45,w3,w13,w30,w44],[w1,w45,w3,w13,w44,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 15 [13194438260961725259,4126331124]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w19,w110,w45,w3,w13,w30],[w19,w5,w111,w3,w13,w30],[w5,w45,w3,w13,w30,w51],[w112,w5,w45,w3,w13,w30],[w63,w5,w45,w3,w13,w56],[w5,w1,w3,w13,w30,w113],[w114,w115,w5,w1,w13,w30],[w116,w5,w1,w3,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 9 [2888756363214003]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w5,w117,w45,w3,w13,w30],[w5,w1,w118,w3,w13,w30],[w5,w1,w3,w13,w119,w65],[w5,w1,w3,w13,w30,w120],[w5,w1,w3,w13,w51,w119],[w5,w1,w3,w13,w30,w121],[w122,w1,w3,w13,w30,w44],[w123,w1,w3,w46,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 8 [897417548099]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w63,w5,w124,w3,w13,w30],[w125,w5,w1,w3,w13,w30],[w122,w110,w1,w3,w13,w30],[w126,w5,w1,w3,w13,w30],[w127,w5,w1,w3,w13,w30],[w128,w5,w1,w3,w13,w56],[w129,w5,w1,w3,w13,w30],[w5,w1,w130,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 7 [336694305]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w5,w1,w131,w3,w13,w30],[w132,w5,w1,w3,w13,w30],[w133,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w134,w56],[w5,w1,w3,w13,w30,w135],[w98,w5,w1,w3,w13,w56],[w136,w1,w90,w3,w13,w30],[w63,w5,w1,w3,w13,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 6 [9568321]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w5,w1,w3,w13,w99,w65],[w5,w1,w3,w13,w30,w138],[w5,w1,w3,w13,w30,w139],[w5,w1,w3,w140,w13,w99],[w63,w141,w5,w1,w3,w13],[w5,w142,w3,w13,w30,w99],[w143,w5,w144,w1,w3,w30],[w100,w145,w5,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 9 [49282430737]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_13 : List (List Nat) := [[w143,w100,w5,w1,w3,w30],[w29,w146,w1,w3,w101,w30],[w29,w5,w1,w3,w30,w48],[w147,w29,w5,w1,w3,w30],[w114,w29,w5,w1,w3,w83],[w29,w43,w5,w1,w3,w30],[w29,w136,w97,w1,w3,w30],[w29,w5,w148,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_13 : LevelN true s16_T 5 s16_d_5_13 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 6 [47500640438]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_14 : List (List Nat) := [[w102,w145,w5,w1,w3,w30],[w102,w5,w1,w3,w13,w56],[w5,w1,w149,w3,w13,w30],[w29,w5,w1,w3,w69,w56],[w5,w1,w47,w101,w13,w30],[w5,w1,w3,w13,w44,w48],[w5,w1,w3,w150,w13,w30],[w5,w109,w3,w13,w44,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_14 : LevelN true s16_T 5 s16_d_5_14 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 11 [3697726595869503664,191952655]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_15 : List (List Nat) := [[w151,w5,w3,w13,w44,w83],[w5,w1,w47,w3,w13,w83],[w43,w5,w1,w3,w13,w44],[w5,w97,w1,w47,w13,w56],[w5,w1,w3,w152,w13,w30],[w5,w1,w3,w153,w13,w30],[w5,w1,w106,w3,w13,w56],[w154,w5,w109,w3,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_15 : LevelN true s16_T 5 s16_d_5_15 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 12 [12811631760526872049,152080363872009]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_16 : List (List Nat) := [[w154,w5,w1,w47,w13,w56],[w5,w1,w155,w3,w13,w30],[w5,w109,w3,w13,w56,w156],[w157,w19,w50,w1,w3,w30],[w158,w5,w1,w3,w13,w65],[w159,w5,w1,w3,w13,w30],[w160,w5,w1,w13,w30,w161],[w162,w160,w5,w1,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_16 : LevelN true s16_T 5 s16_d_5_16 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 6 [2226559762]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_17 : List (List Nat) := [[w160,w5,w3,w13,w163,w30],[w164,w160,w5,w3,w13,w30],[w165,w5,w1,w3,w13,w30],[w76,w110,w1,w3,w13,w30],[w76,w5,w1,w3,w13,w51],[w76,w5,w166,w3,w13,w30],[w76,w167,w1,w3,w13,w30],[w110,w1,w3,w13,w30,w168]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_17 : LevelN true s16_T 5 s16_d_5_17 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 7 [558596432]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_18 : List (List Nat) := [[w49,w91,w1,w3,w13,w30],[w5,w50,w1,w3,w30,w51],[w169,w5,w1,w3,w30,w51],[w49,w5,w1,w3,w13,w51],[w50,w110,w1,w3,w27,w30],[w143,w110,w1,w3,w27,w30],[w170,w110,w1,w3,w13,w30],[w50,w110,w1,w3,w30,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_18 : LevelN true s16_T 5 s16_d_5_18 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 9 [21161267570192945]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_19 : List (List Nat) := [[w169,w110,w1,w3,w30,w51],[w49,w110,w1,w3,w13,w51],[w50,w122,w110,w1,w3,w30],[w19,w50,w110,w45,w3,w30],[w49,w19,w50,w1,w3,w30],[w171,w110,w1,w3,w13,w30],[w19,w110,w172,w3,w13,w30],[w169,w50,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_19 : LevelN true s16_T 5 s16_d_5_19 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 16 [5435580642170298609,1713532431]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_20 : List (List Nat) := [[w173,w110,w1,w3,w13,w30],[w158,w110,w1,w3,w13,w30],[w174,w110,w1,w3,w13,w30],[w110,w1,w3,w13,w30,w69],[w5,w1,w3,w13,w51,w168],[w91,w1,w3,w13,w51,w168],[w160,w91,w3,w13,w30],[w175,w91,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_20 : LevelN true s16_T 5 s16_d_5_20 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 4 [100546]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_21 : List (List Nat) := [[w171,w91,w1,w3,w13,w30],[w170,w5,w1,w3,w13,w51],[w160,w5,w3,w13,w27,w30],[w5,w1,w3,w176,w30,w51],[w177,w5,w1,w3,w30,w51],[w5,w1,w178,w13,w30,w51],[w158,w5,w1,w3,w13,w51],[w179,w5,w3,w13,w30,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_21 : LevelN true s16_T 5 s16_d_5_21 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 2 [136]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_22 : List (List Nat) := [[w180,w1,w3,w13,w30,w51],[w181,w1,w3,w13,w30,w51],[w5,w182,w3,w13,w30,w51],[w5,w1,w3,w13,w51,w69],[w183,w1,w3,w13,w30],[w114,w19,w181,w1,w13,w30],[w19,w5,w184,w3,w13,w30],[w5,w1,w3,w21,w30,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_22 : LevelN true s16_T 5 s16_d_5_22 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 6 [6095953073]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_23 : List (List Nat) := [[w147,w5,w1,w3,w21,w30],[w114,w5,w1,w3,w21,w83],[w5,w185,w1,w3,w13,w83],[w186,w5,w1,w3,w30,w56],[w114,w186,w5,w1,w3,w30],[w5,w148,w1,w3,w21,w30],[w5,w1,w187,w3,w13,w30],[w188,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_23 : LevelN true s16_T 5 s16_d_5_23 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 4 [29713]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_24 : List (List Nat) := [[w63,w189,w5,w1,w13,w56],[w5,w1,w3,w21,w69,w56],[w145,w5,w117,w3,w21,w30],[w190,w1,w3,w13,w30,w191],[w189,w67,w190,w1,w3,w30],[w114,w189,w190,w1,w13,w30],[w5,w117,w3,w13,w21,w56],[w5,w1,w3,w13,w192,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_24 : LevelN true s16_T 5 s16_d_5_24 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 5 [45401785]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_25 : List (List Nat) := [[w5,w117,w3,w193,w21,w30],[w158,w194,w1,w3,w13,w30],[w174,w154,w5,w1,w3,w56],[w195,w5,w1,w3,w13,w56],[w196,w197,w5,w1,w3,w30],[w198,w1,w3,w13,w199,w30],[w197,w200,w198,w1,w3,w30],[w196,w197,w198,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_25 : LevelN true s16_T 5 s16_d_5_25 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 9 [8211798682125689522]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_26 : List (List Nat) := [[w63,w201,w5,w1,w3,w56],[w63,w202,w5,w1,w3,w56],[w5,w1,w3,w140,w13,w203],[w5,w1,w3,w13,w204,w56],[w63,w179,w5,w3,w13,w56],[w205,w5,w1,w3,w13,w56],[w63,w180,w1,w3,w13,w56],[w63,w181,w1,w3,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_26 : LevelN true s16_T 5 s16_d_5_26 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 6 [3092595662592]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_27 : List (List Nat) := [[w63,w5,w182,w3,w13,w56],[w63,w206,w5,w3,w13,w56],[w63,w5,w207,w3,w13,w56],[w5,w1,w3,w13,w208,w56],[w63,w209,w5,w3,w13,w56],[w53,w5,w1,w3,w13,w56],[w63,w210,w1,w3,w13,w56],[w63,w211,w1,w3,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_27 : LevelN true s16_T 5 s16_d_5_27 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 4 [36864]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_28 : List (List Nat) := [[w63,w5,w212,w3,w13,w56],[w213,w214,w5,w1,w3,w30],[w214,w5,w215,w1,w3,w30],[w114,w5,w1,w3,w13,w216],[w181,w117,w1,w3,w13,w30],[w5,w117,w182,w3,w13,w30],[w5,w217,w3,w13,w30,w69],[w5,w218,w219,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_28 : LevelN true s16_T 5 s16_d_5_28 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 4 [214001]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_29 : List (List Nat) := [[w5,w117,w3,w13,w220,w30],[w54,w1,w221,w3,w13,w30],[w54,w222,w1,w3,w13,w30],[w53,w223,w5,w1,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_29 : LevelN true s16_T 5 s16_d_5_29 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 6 [2286301046923504]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_5 : List (List Nat) := ((((s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2)) ++ ((s16_d_5_3 ++ s16_d_5_4) ++ (s16_d_5_5 ++ s16_d_5_6))) ++ (((s16_d_5_7 ++ s16_d_5_8) ++ (s16_d_5_9 ++ s16_d_5_10)) ++ ((s16_d_5_11 ++ s16_d_5_12) ++ (s16_d_5_13 ++ s16_d_5_14)))) ++ (((s16_d_5_15 ++ (s16_d_5_16 ++ s16_d_5_17)) ++ ((s16_d_5_18 ++ s16_d_5_19) ++ (s16_d_5_20 ++ s16_d_5_21))) ++ (((s16_d_5_22 ++ s16_d_5_23) ++ (s16_d_5_24 ++ s16_d_5_25)) ++ ((s16_d_5_26 ++ s16_d_5_27) ++ (s16_d_5_28 ++ s16_d_5_29)))))
set_option maxRecDepth 16384 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2)) (LevelN_append (LevelN_append s16_l_5_3 s16_l_5_4) (LevelN_append s16_l_5_5 s16_l_5_6))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_7 s16_l_5_8) (LevelN_append s16_l_5_9 s16_l_5_10)) (LevelN_append (LevelN_append s16_l_5_11 s16_l_5_12) (LevelN_append s16_l_5_13 s16_l_5_14)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_15 (LevelN_append s16_l_5_16 s16_l_5_17)) (LevelN_append (LevelN_append s16_l_5_18 s16_l_5_19) (LevelN_append s16_l_5_20 s16_l_5_21))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_22 s16_l_5_23) (LevelN_append s16_l_5_24 s16_l_5_25)) (LevelN_append (LevelN_append s16_l_5_26 s16_l_5_27) (LevelN_append s16_l_5_28 s16_l_5_29)))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 236 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w5,w1,w3,w13,w30,w224],[w225,w5,w1,w3,w37,w13,w30],[w225,w5,w1,w3,w13,w30],[w1,w2,w3,w13,w30,w55],[w5,w1,w3,w13,w55,w56],[w5,w1,w3,w13,w30,w55,w224],[w226,w5,w1,w3,w13,w30,w55],[w227,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 117 [1953314917153710883,2463945875447837812,16263755305756721171,12683896816817541905,1153828085029605728,1157619401737935617,123762475607497473,9345306895117824923,1262264919608335240,43658976531968440]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w57,w1,w3,w13,w30],[w7,w1,w2,w3,w13,w30,w56],[w228,w5,w1,w3,w13,w30],[w1,w2,w3,w13,w30,w72],[w1,w2,w3,w13,w72],[w62,w20,w1,w3,w13,w30],[w110,w1,w3,w13,w30],[w61,w36,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 125 [6154462510072529377,7352987347953163798,2523969902580033803,13278710124128502066,16145797559997205937,5899766322042724905,229685654128156766,2166238361463962976,4477115372438166498,2170803335708148201,8055054816]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w1,w60,w3,w30,w44],[w157,w1,w60,w3,w30],[w5,w1,w229,w3,w13,w30],[w5,w1,w2,w3,w13,w30,w51],[w19,w5,w1,w60,w3,w30],[w61,w19,w5,w1,w3,w30],[w62,w19,w5,w1,w3,w13,w30],[w63,w0,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 155 [279819532574569803,2751175867855136286,6125428902935791078,432879947089976928,4770195880932306454,5833050820422108279,635274021255364111,10676674895574016544,651268570294325088,5767741268622408048,648524994429978880,7223582494674712080,27286927987290369]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w63,w5,w1,w60,w3,w30],[w63,w61,w5,w1,w3,w30],[w63,w5,w1,w2,w3,w13,w56],[w230,w5,w1,w3,w13,w30],[w0,w5,w1,w13,w30,w56],[w5,w1,w3,w13,w231],[w5,w1,w60,w3,w30,w56],[w61,w5,w1,w3,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 169 [14605246926860739110,7392194561510369545,12710954915688048927,7594488876818301114,10517611159858053622,7003962852462571551,9378886997424502592,43172281150713864,7340900798485630434,14492409886637293598,432346406247308441,2316376528335237126,6917688152069109280,96]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w62,w5,w1,w3,w13,w56],[w36,w1,w3,w32,w13,w30],[w63,w5,w1,w3,w32,w13,w30],[w5,w1,w3,w13,w30,w232],[w233,w5,w1,w3,w32,w13,w30],[w233,w5,w1,w3,w13,w30],[w36,w1,w3,w13,w30,w64],[w5,w16,w1,w3,w13,w30,w64]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 136 [17294387855524661248,10376608233875841542,1957688265951883808,12686465397043502061,2387219106586366385,3584222395115876367,7003698914019629952,5148881076763867158,17415894816479976219,1976748349594153728,8019551060230903323,91834349665]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w19,w5,w1,w3,w13,w30,w64],[w5,w1,w3,w13,w64,w56],[w5,w1,w3,w13,w30,w64,w232],[w234,w5,w1,w3,w13,w30,w64],[w235,w5,w1,w3,w13,w30],[w23,w8,w1,w3,w13,w30,w56],[w36,w66,w1,w3,w13,w30],[w23,w36,w39,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 106 [10292888991860866870,12730279322528742200,12686467540671108714,8884242398248284602,3582763154103380763,8593344970007511480,1202736738116055940,2482601744625996597,651651002711878451]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w23,w36,w67,w1,w3,w30],[w23,w1,w3,w13,w30,w68],[w96,w23,w1,w3,w13,w30],[w19,w23,w36,w1,w3,w13,w30],[w63,w23,w36,w1,w3,w13,w30],[w19,w23,w1,w3,w13,w30,w44],[w23,w109,w1,w3,w13,w30,w44],[w23,w1,w3,w13,w44,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 88 [2965162967074029353,2262631548100698153,1306566306579874074,1253408080522256417,2162047235724020255,17293940937067293819,3537767497745]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w23,w1,w47,w3,w13,w30],[w23,w5,w1,w3,w13,w30,w65],[w23,w110,w1,w3,w13,w30],[w23,w5,w1,w3,w13,w30,w51],[w63,w23,w5,w1,w3,w13,w56],[w23,w136,w1,w3,w13,w30],[w236,w5,w1,w3,w13,w30],[w23,w5,w117,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 139 [1229237365699043106,17294139146850480162,1301860294151080470,1780725862448804320,6050040836666896658,2859792442686900315,2464332552956805154,4040328176932608806,12682292345115735171,12731677250652405773,17293841403175986160,99]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w143,w5,w1,w3,w237,w13,w30],[w5,w1,w3,w13,w238],[w145,w5,w1,w3,w13,w30,w70],[w8,w5,w1,w3,w13,w30,w69],[w8,w5,w1,w3,w239,w13,w30],[w1,w240,w3,w13,w30,w44],[w241,w5,w1,w3,w13,w30],[w63,w5,w1,w3,w13,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 127 [16163947326499143707,6774939234603849406,5743854542361272810,5844293646074094191,12835261914421617724,3711829429461223506,12219859619060650248,12251588915593158458,3698960751825958064,585618840149]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w19,w5,w1,w3,w13,w72],[w73,w5,w1,w3,w13,w72],[w242,w1,w3,w13,w30],[w19,w5,w243,w1,w3,w13,w30],[w5,w243,w1,w3,w13,w30],[w244,w5,w1,w3,w13,w30],[w63,w20,w71,w1,w3,w13,w30],[w78,w36,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 171 [12877111092256775683,3864093999495799986,12729993495243129263,6150327327444349620,13054701675806067307,444496704782882386,40560094910418997,5148794231987458128,1333971698055154344,11936937431125160993,3715745803967046997,9572495981622050,26265]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w36,w97,w1,w3,w34,w13,w30],[w154,w36,w1,w3,w34,w13,w30],[w5,w77,w3,w12,w13,w30],[w82,w5,w1,w3,w12,w13,w30],[w76,w5,w1,w3,w34,w13,w30],[w5,w1,w3,w34,w13,w30,w51],[w19,w78,w5,w3,w13,w30],[w82,w19,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 64 [2490934737235361569,3959140960915489025,8046545891801577179,12862753207349587,1277931136409608736,3855004229570561]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w5,w77,w97,w3,w34,w13,w30],[w154,w5,w77,w3,w34,w13,w30],[w5,w77,w1,w3,w245,w13,w30],[w5,w1,w3,w13,w30,w246],[w154,w5,w77,w3,w13,w30],[w5,w77,w3,w13,w30,w247],[w145,w5,w77,w1,w3,w13,w30],[w5,w77,w1,w3,w13,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 88 [4706703754840183442,9300253341478114347,2454871313911754881,799196180317778187,7028026796477037119,3521556665467607835,12784463971601813828,297187857]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_12 : List (List Nat) := [[w143,w5,w77,w1,w3,w13,w30],[w78,w5,w97,w3,w34,w13,w30],[w5,w1,w3,w13,w30,w79],[w63,w78,w5,w3,w13,w30],[w78,w5,w1,w3,w13,w30,w56],[w74,w5,w1,w3,w34,w13,w30],[w74,w5,w1,w3,w13,w30],[w5,w1,w3,w34,w13,w30,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_12 : LevelN true s16_T 6 s16_d_6_12 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 108 [2490952339244008385,7575372771884207609,10816258383798020136,11032441546738136180,10168967564752327017,4544617879078318521,8593205712678625816,12791336441832828804,17481764263630740227,753]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_13 : List (List Nat) := [[w5,w97,w1,w3,w13,w30,w248],[w82,w5,w97,w1,w3,w13,w30],[w5,w75,w1,w3,w34,w13,w30],[w5,w75,w1,w3,w13,w30],[w5,w1,w3,w34,w13,w30,w93],[w154,w5,w1,w3,w13,w30,w248],[w82,w154,w5,w1,w3,w13,w30],[w197,w5,w1,w34,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_13 : LevelN true s16_T 6 s16_d_6_13 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 80 [2242618292733407521,10661466327329237823,4249172023650293617,5815467308950272011,13135048154089042460,1986961664212316992,17416916991380403507,33549]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_14 : List (List Nat) := [[w5,w1,w3,w249,w13,w30],[w5,w1,w3,w86,w13,w30],[w63,w5,w1,w3,w34,w13,w56],[w5,w103,w1,w3,w34,w13,w30],[w5,w1,w3,w34,w13,w30,w69],[w82,w145,w5,w1,w3,w13,w30],[w82,w5,w1,w3,w13,w56],[w250,w5,w1,w3,w34,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_14 : LevelN true s16_T 6 s16_d_6_14 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 97 [5148793258880607011,1333771453860774168,13287453398426448659,4652537144440570870,13128797145600891659,9252758340762737485,2404924544726368808,37265]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_15 : List (List Nat) := [[w5,w104,w1,w3,w34,w13,w30],[w5,w1,w3,w251,w13,w30],[w63,w5,w252,w3,w13,w30],[w253,w5,w1,w3,w13,w30],[w4,w5,w1,w3,w13,w30,w51],[w63,w4,w5,w1,w3,w13,w56],[w5,w1,w33,w3,w254,w30],[w1,w33,w3,w13,w30,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_15 : LevelN true s16_T 6 s16_d_6_15 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 116 [1311170137457856801,4068870835237243161,1225812086531775155,1743881590744821640,8935310152345010432,5632431944389111857,14708200497399988774,3613681313286343543,41782021215411]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_16 : List (List Nat) := [[w255,w5,w1,w3,w13,w30],[w39,w5,w1,w3,w254,w30],[w39,w5,w67,w1,w3,w13,w30],[w39,w5,w67,w1,w3,w30],[w29,w36,w39,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w256],[w145,w39,w5,w1,w3,w13,w30],[w143,w39,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_16 : LevelN true s16_T 6 s16_d_6_16 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 157 [4616480310608532001,3325528346466882679,16576473743099044363,1325759282181878305,1522764386184938517,2162330538919236322,17735213343618048486,4485416962243772246,2531886293154133167,7667404827261999041,5841578234863792272,1518905032808157716,18315]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_17 : List (List Nat) := [[w5,w1,w3,w12,w254,w30],[w19,w5,w1,w3,w254,w30],[w5,w1,w3,w254,w30,w247],[w63,w5,w1,w3,w254,w30],[w29,w36,w67,w1,w3,w30],[w88,w36,w5,w1,w3,w13,w30],[w36,w5,w67,w1,w87,w3,w30],[w88,w36,w5,w67,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_17 : LevelN true s16_T 6 s16_d_6_17 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 152 [8989380432046858272,12685270296365262007,839370986464784386,14394175526438701830,15514232902134052455,52361381401376372,6968934177132214027,12854962844078356134,17633323310469032226,12795344611067691251,10544889712647028544,2462222334748598962,1047925854393]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_18 : List (List Nat) := [[w67,w1,w3,w30,w44],[w157,w67,w1,w3,w30],[w19,w5,w67,w1,w3,w30],[w63,w5,w67,w1,w3,w30],[w5,w97,w1,w3,w13,w30,w68],[w154,w5,w1,w3,w13,w30,w68],[w63,w5,w1,w3,w13,w68],[w5,w257,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_18 : LevelN true s16_T 6 s16_d_6_18 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 162 [16293568120017898827,2585099317054147794,459418163418113582,2188796882617414178,2458972019415714464,648591681635681711,649560382778665638,12251590041868313184,10856554978034280080,7707366706249886310,7384480785247767366,7596070773281165824,136830450573125766,124510]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_19 : List (List Nat) := [[w5,w258,w3,w13,w30],[w96,w5,w97,w1,w3,w13,w30],[w96,w154,w5,w1,w3,w13,w30],[w259,w36,w1,w3,w13,w30],[w36,w41,w1,w3,w13,w30],[w36,w1,w90,w3,w13,w30],[w36,w1,w3,w260,w13,w30],[w36,w1,w3,w13,w30,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_19 : LevelN true s16_T 6 s16_d_6_19 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 141 [1289856924193268705,6940006500371867823,3674970437807513780,3703815969408426598,10548031428144359154,6918296140578169657,3716229722470133654,3104379970048340713,3718032654233473721,7364279410240454683,7122894362851988150,3513923607323]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_20 : List (List Nat) := [[w29,w19,w36,w1,w3,w13,w30],[w29,w36,w97,w1,w3,w30],[w63,w29,w36,w1,w3,w13,w30],[w29,w145,w36,w1,w3,w30],[w143,w29,w36,w1,w3,w30],[w36,w97,w1,w3,w13,w30,w44],[w154,w36,w1,w3,w13,w30,w44],[w151,w36,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_20 : LevelN true s16_T 6 s16_d_6_20 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 99 [12633637868906690415,3115739668333284185,12908711478085523189,15677077582877749940,5416988895412436227,12885976433492676608,2544319838187905716,2502214628072725323,10376824149316955941,462058775585628985]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_21 : List (List Nat) := [[w19,w36,w91,w1,w3,w13,w30],[w19,w145,w36,w5,w1,w13,w30],[w36,w5,w1,w42,w3,w13,w30],[w5,w1,w42,w3,w13,w30],[w36,w5,w1,w3,w101,w13,w30],[w36,w5,w1,w3,w13,w30,w83],[w36,w261,w5,w1,w3,w13,w30],[w261,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_21 : LevelN true s16_T 6 s16_d_6_21 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 101 [13910302812932191525,13020489343464318140,1390429352638493940,17379254946708112433,4961118726352320698,17451337647910834075,2532343181034402464,8120329065886462499,835854988805737335,1259031310]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_22 : List (List Nat) := [[w36,w5,w1,w3,w262,w13,w30],[w36,w5,w1,w3,w13,w30,w93],[w5,w263,w1,w3,w13,w30],[w197,w36,w5,w1,w13,w30],[w264,w5,w1,w3,w13,w30],[w63,w36,w94,w1,w3,w13,w30],[w36,w5,w103,w1,w3,w13,w30],[w265,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_22 : LevelN true s16_T 6 s16_d_6_22 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 144 [12852265033000960181,7593793713708604448,1749494754345846806,6277795050510711937,11033442580321256755,9378766158374262559,12278649216505753875,799690824877216102,3573908816853660452,16611378269504570180,7055738188737]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_23 : List (List Nat) := [[w36,w5,w104,w1,w3,w13,w30],[w1,w45,w3,w13,w30,w44],[w19,w5,w45,w3,w13,w30],[w63,w5,w45,w3,w13,w30],[w115,w5,w1,w3,w13,w30],[w116,w5,w1,w3,w13,w30],[w5,w1,w45,w3,w13,w30,w56],[w114,w5,w1,w45,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_23 : LevelN true s16_T 6 s16_d_6_23 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 179 [3909954762641576593,18065439819950747475,16106426036896400874,12878804339256942384,6674580059330655034,17667576209279851673,3726961482455320006,5315454571461169603,4292203696435342233,12759009128307408495,8035566642802135857,1949479993094144447,1441628727409127699,4970479200836622657,9187372948923510540,652933521913002400,1949478900789981407,0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_24 : List (List Nat) := [[w266,w5,w1,w3,w13,w30,w56],[w114,w266,w5,w1,w3,w13,w30],[w5,w267,w1,w3,w268,w13,w30],[w63,w5,w1,w3,w268,w13,w30],[w5,w1,w3,w13,w30,w269],[w270,w5,w1,w3,w268,w13,w30],[w270,w5,w1,w3,w13,w30],[w5,w16,w1,w3,w13,w30,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_24 : LevelN true s16_T 6 s16_d_6_24 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 72 [10450903749338142392,3826565563213889681,13206596663857713714,1842308848931275197,17594189471764742968,5618098181655]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_25 : List (List Nat) := [[w19,w5,w1,w3,w13,w30,w119],[w271,w5,w1,w3,w13,w30,w119],[w5,w1,w3,w13,w119,w56],[w5,w1,w3,w13,w30,w119,w269],[w272,w5,w1,w3,w13,w30,w119],[w273,w5,w1,w3,w13,w30],[w19,w123,w1,w3,w13,w30,w44],[w123,w109,w1,w3,w13,w30,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_25 : LevelN true s16_T 6 s16_d_6_25 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 85 [1842466168588369718,13842949897545005189,15788243718696617569,9807487314693931696,1964046288845746616,4674485188632361096,5702318760303641009,12879924670263969526,28916]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_26 : List (List Nat) := [[w123,w1,w3,w13,w44,w56],[w5,w1,w124,w3,w13,w30],[w123,w5,w1,w3,w13,w30,w65],[w63,w123,w5,w16,w3,w13,w30],[w19,w5,w122,w1,w3,w13,w30],[w5,w122,w1,w3,w13,w30],[w19,w123,w110,w1,w3,w13,w30],[w123,w110,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_26 : LevelN true s16_T 6 s16_d_6_26 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 150 [6892671797545120847,3744169969826268879,6124949581089215251,9511902596914242293,4261546471984525503,3414978263036174719,3464703842687856406,5186115704523420401,13926321032482861845,15373295773181510681,12955474244023145400,14668554598723418572,8246807140205993473,438096934439]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_27 : List (List Nat) := [[w123,w5,w1,w3,w13,w30,w51],[w112,w123,w5,w1,w3,w13,w30],[w128,w5,w1,w3,w13,w30],[w123,w5,w1,w3,w140,w13,w30],[w63,w123,w5,w1,w3,w13,w56],[w123,w5,w274,w1,w3,w13,w30],[w275,w5,w1,w3,w13,w30],[w123,w5,w117,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_27 : LevelN true s16_T 6 s16_d_6_27 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 115 [11183422168295742831,2283570302279540530,3711829421426426659,4727675989782108936,4292204864666830232,3581235487923941823,8000277223919698143,2464719358876653246,1982840887935342867,1004790474878945499,44037854995616572]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_28 : List (List Nat) := [[w76,w5,w1,w3,w13,w276,w30],[w277,w5,w1,w3,w12,w13,w30],[w5,w1,w3,w13,w276,w30,w51],[w277,w19,w5,w1,w3,w13,w30],[w5,w1,w3,w278,w13,w30],[w5,w1,w3,w13,w30,w279],[w5,w280,w1,w3,w13,w30,w56],[w5,w1,w3,w281,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_28 : LevelN true s16_T 6 s16_d_6_28 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 111 [5414090458677344075,2531914837510943927,5148758982348837120,1311170263098716600,1947386280226656636,1630614300303770032,1155454921685536773,13265196093155602800,546800]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_29 : List (List Nat) := [[w5,w1,w3,w13,w30,w134],[w259,w5,w1,w3,w13,w30,w56],[w282,w5,w1,w3,w13,w30,w247],[w197,w5,w1,w3,w13,w276,w30],[w5,w1,w3,w140,w13,w276,w30],[w63,w282,w5,w1,w3,w13,w30],[w63,w5,w1,w3,w13,w276,w56],[w283,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_29 : LevelN true s16_T 6 s16_d_6_29 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 99 [8540629626054058341,10816239687631337080,833369902274736497,3605414838933698085,8409948326504919478,1203306994770907575,9328953264539110161,168341704586175]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_30 : List (List Nat) := [[w98,w5,w1,w3,w13,w30],[w5,w1,w90,w3,w13,w30,w56],[w114,w5,w1,w90,w3,w13,w30],[w5,w284,w1,w3,w13,w30,w56],[w114,w5,w284,w1,w3,w13,w30],[w5,w16,w1,w260,w13,w30],[w19,w5,w1,w260,w13,w30],[w5,w285,w1,w3,w260,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_30 : LevelN true s16_T 6 s16_d_6_30 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 101 [8142703497959715091,4230709195419523351,10921432555013539711,5844289921131524240,8576261821398454353,3508500971051143175,2007773615462519552,794765509401316123,283]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_31 : List (List Nat) := [[w63,w5,w1,w3,w260,w13,w30],[w5,w1,w3,w13,w30,w137],[w286,w5,w1,w3,w260,w13,w30],[w286,w5,w1,w3,w13,w30],[w19,w5,w1,w287,w13,w30],[w5,w16,w1,w3,w13,w30,w99],[w19,w5,w1,w3,w13,w30,w99],[w63,w5,w1,w3,w13,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_31 : LevelN true s16_T 6 s16_d_6_31 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 133 [15947540239641939995,12840380132910401583,1016649758183456209,12888660032096007284,3736722810284945633,3304264555583278547,14367335034592221,8794122738722107403,6968125825202290507,7148641705719303011,17668478491089938422,17883611123359288234,183]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_32 : List (List Nat) := [[w288,w5,w1,w3,w13,w30,w99],[w5,w1,w3,w13,w99,w56],[w5,w1,w3,w13,w30,w99,w137],[w289,w5,w1,w3,w13,w30,w99],[w141,w5,w1,w3,w13,w30],[w5,w144,w1,w3,w13,w30],[w29,w5,w1,w3,w13,w30,w65],[w143,w29,w5,w16,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_32 : LevelN true s16_T 6 s16_d_6_32 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 121 [12936848843898311061,270228121316961591,14832095418450929212,13021891201162129843,1983978242662711735,1979080805098559763,13510583494258145416,3464166543316825025,9275250848315146499,4217608677416241931,12426767569602099279]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_33 : List (List Nat) := [[w100,w5,w1,w3,w13,w30],[w29,w110,w1,w3,w13,w30],[w29,w5,w1,w3,w13,w30,w51],[w29,w19,w145,w5,w1,w3,w30],[w143,w29,w19,w5,w1,w3,w30],[w29,w5,w1,w3,w101,w30],[w29,w5,w1,w3,w30,w83],[w29,w5,w97,w1,w3,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_33 : LevelN true s16_T 6 s16_d_6_33 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 128 [13344503330979778739,13366544567351970608,13766954080838022528,2162177601061580981,12980572815138130722,836325374343252160,4661272924474687348,4270586082955823883,823017596469067339,4930612545158674187,12836583515302546235,14409917248874967216,1345782088485167]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_34 : List (List Nat) := [[w114,w29,w5,w97,w1,w3,w30],[w102,w5,w1,w3,w13,w30],[w29,w5,w1,w3,w140,w13,w30],[w63,w29,w145,w5,w1,w3,w30],[w63,w29,w5,w1,w3,w13,w56],[w29,w180,w1,w3,w30],[w29,w5,w103,w1,w3,w30],[w29,w5,w1,w3,w30,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_34 : LevelN true s16_T 6 s16_d_6_34 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 126 [590960086131625343,10959352149790690075,13797886731234531339,9165304223878920888,13004072955640719358,4947255896582327136,16185411383045776052,795176723097329249,8377591731579491257,12988578896846828471,15325754706115216563,16114707058404864546,71792448]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_35 : List (List Nat) := [[w29,w145,w5,w1,w3,w30,w56],[w29,w136,w1,w3,w13,w30],[w290,w29,w5,w1,w3,w30,w56],[w291,w5,w1,w3,w13,w30],[w29,w5,w104,w1,w3,w30],[w29,w5,w1,w3,w239,w30],[w292,w5,w1,w3,w13,w30,w51],[w112,w292,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_35 : LevelN true s16_T 6 s16_d_6_35 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 132 [9162485666840506535,4909560444640823223,8804321794611137359,9338516339932052043,3317142036791380019,10427687559367621597,4270611965389906105,4270550694873495307,7667005271642451019,4903024972224212299,3118108327493975100,55255476937396]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_36 : List (List Nat) := [[w292,w5,w1,w3,w140,w13,w30],[w63,w292,w5,w1,w3,w13,w56],[w292,w5,w274,w1,w3,w13,w30],[w5,w109,w3,w12,w13,w30],[w5,w1,w3,w293,w13,w30],[w19,w91,w1,w3,w13,w30,w44],[w19,w5,w1,w3,w46,w13,w30],[w5,w1,w3,w46,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_36 : LevelN true s16_T 6 s16_d_6_36 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 100 [1453273320871643675,1080882606580568391,109075197823153495,9455385981207319041,4835378634428434,7273455792946153487,8358683116568645056,8599623]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_37 : List (List Nat) := [[w19,w151,w5,w3,w13,w30],[w5,w1,w3,w101,w13,w30,w44],[w5,w1,w3,w13,w44,w83],[w105,w5,w1,w3,w13,w30,w44],[w105,w5,w1,w3,w13,w30],[w5,w97,w109,w3,w13,w30,w44],[w151,w5,w97,w3,w13,w30,w44],[w5,w97,w1,w3,w13,w44,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_37 : LevelN true s16_T 6 s16_d_6_37 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 118 [4567768846456463360,1989451605390597638,16126336599263775823,14793000555700860176,5426163776705203787,5714520352073296881,1239849217104528624,81647019348230931,17633900984998566683,1345435480615504806,17952117726147997945,7758664175893652493,23743]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_38 : List (List Nat) := [[w5,w97,w1,w47,w3,w13,w30],[w294,w5,w97,w1,w3,w13,w30],[w5,w1,w3,w262,w13,w30,w44],[w5,w1,w106,w3,w13,w30,w44],[w5,w1,w106,w3,w13,w30],[w154,w5,w109,w3,w13,w30,w44],[w154,w5,w109,w3,w13,w30],[w154,w5,w1,w3,w13,w44,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_38 : LevelN true s16_T 6 s16_d_6_38 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 98 [13763420534579793394,115910470247964425,2511870645369942299,12934540649070606347,824564499040630144,9455333191774744587,5407613749789936395,797507330347536930,1004741907117601045,10370646482877352900,392177]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_39 : List (List Nat) := [[w154,w5,w1,w47,w3,w13,w30],[w294,w154,w5,w1,w3,w13,w30],[w5,w109,w1,w3,w295,w13,w30],[w5,w1,w3,w296,w13,w30],[w145,w5,w109,w1,w3,w13,w30],[w5,w109,w1,w3,w13,w56],[w5,w1,w3,w297,w13,w30],[w5,w103,w1,w3,w13,w30,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_39 : LevelN true s16_T 6 s16_d_6_39 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 108 [4661313297502453940,3967413172970000988,10210144447260135986,8139253920096383314,12011909906325485576,16168040485855652608,149199948873800465,10210144447255742729,12408463609138]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_40 : List (List Nat) := [[w5,w1,w3,w298,w13,w30],[w5,w1,w3,w13,w44,w56,w156],[w112,w5,w1,w3,w13,w44,w56],[w5,w1,w47,w13,w56],[w290,w5,w1,w3,w13,w44,w56],[w299,w5,w1,w3,w13,w30,w44],[w300,w5,w1,w3,w13,w30],[w5,w16,w1,w301,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_40 : LevelN true s16_T 6 s16_d_6_40 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 125 [337914571978179760,8592875953797533771,13068217478939161476,16188869986608459783,17875032988280951281,16889589449971695885,2646698175198231297,1376712898236715539,7041378586330554675,12682224628073313177,44452324532]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_41 : List (List Nat) := [[w19,w5,w1,w301,w13,w30],[w19,w5,w1,w302,w13,w30],[w19,w303,w5,w1,w3,w13,w30],[w157,w19,w110,w1,w3,w13,w30],[w5,w1,w3,w13,w304],[w305,w5,w1,w3,w14,w30],[w5,w1,w3,w12,w14,w30],[w5,w1,w3,w14,w30,w247]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_41 : LevelN true s16_T 6 s16_d_6_41 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 147 [1959940581013696947,10497891700858478411,5425435674516926905,10020668981046235306,16790261652031281941,16188656556910024369,837874112992910865,13420797371018645984,1157443872705481632,16878215748975173947,4258084189991802817,8338304349291782417,17]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_42 : List (List Nat) := [[w5,w1,w3,w13,w21,w30,w65],[w154,w5,w1,w3,w13,w30,w65],[w160,w5,w1,w3,w13,w30],[w160,w5,w1,w13,w30],[w160,w5,w3,w12,w13,w30],[w160,w5,w3,w13,w30],[w306,w5,w1,w3,w13,w30],[w189,w5,w16,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_42 : LevelN true s16_T 6 s16_d_6_42 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 155 [795876610439445063,1157761706308092088,1153355434941517328,1519138114777453024,5766191509389640981,3238597931997827553,6778005743905349146,1233425413826121913,16148678709559892795,2207807044515508499,4747130608644272096,2168581011486413943,4285478855240268555,27]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_43 : List (List Nat) := [[w158,w5,w16,w1,w3,w13,w30],[w5,w1,w3,w307,w13,w30],[w181,w16,w1,w3,w13,w30],[w5,w1,w308,w3,w13,w30],[w309,w5,w1,w3,w13,w30],[w5,w310,w1,w3,w13,w30],[w110,w1,w3,w12,w13,w30],[w5,w1,w3,w12,w13,w30,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_43 : LevelN true s16_T 6 s16_d_6_43 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 192 [13567361845166668737,4254572644828066357,5997400030318396641,275792975524529411,3265110416236020800,12683284509571035181,4616488965532984243,8077048916861815464,14430801495845833479,3511131280729235633,9242513727172096562,4268192570683298074,9042386490272938,10073314088986935569,6571303508317530361,2185]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_44 : List (List Nat) := [[w114,w19,w5,w1,w12,w13,w30],[w76,w19,w5,w1,w3,w13,w30],[w63,w5,w1,w3,w12,w13,w56],[w5,w166,w3,w12,w13,w30],[w76,w5,w1,w3,w13,w31,w30],[w174,w5,w1,w3,w12,w13,w30],[w5,w1,w3,w311,w13,w30],[w76,w5,w1,w3,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_44 : LevelN true s16_T 6 s16_d_6_44 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 88 [12263858509981450264,1161017971929815456,1710062676751802651,8915355518212306639,5651770030170915,13296878632282112276,1988636221875259553,14]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_45 : List (List Nat) := [[w5,w1,w3,w312,w12,w13,w30],[w313,w76,w5,w1,w3,w13,w30],[w112,w76,w5,w1,w3,w13,w30],[w314,w76,w5,w1,w3,w13,w30],[w5,w1,w3,w315,w13,w30],[w91,w110,w1,w3,w13,w30],[w5,w110,w1,w3,w316,w13,w30],[w5,w110,w1,w3,w13,w30,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_45 : LevelN true s16_T 6 s16_d_6_45 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 101 [16106320891460532240,2538756135871732208,1673996562009439011,10099582449517591,13076475007507942578,21375537641627160,76858401337912075,2669302020114002635,2718079998487940901,131]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_46 : List (List Nat) := [[w19,w5,w50,w1,w3,w30],[w169,w19,w5,w1,w3,w30],[w49,w19,w5,w1,w3,w13,w30],[w110,w1,w3,w13,w27,w30],[w110,w1,w3,w316,w13,w30],[w110,w1,w3,w13,w30,w51],[w19,w50,w110,w1,w3,w13,w30],[w19,w50,w110,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_46 : LevelN true s16_T 6 s16_d_6_46 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 178 [5315290219606581760,17296926063027685632,824359944862841656,3098672402729578672,12682242897544743680,16497250246939316224,10099092970377099407,13912094856908127762,3222529559573034232,14627885370314633739,831981806618266379,6884649360538329035,10023673667388778672,14751765673063002256,18212292783051313432,10361387553856920732,17728701730407627210,14267930288643121181,38772268809]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_47 : List (List Nat) := [[w169,w19,w110,w1,w3,w30],[w49,w19,w110,w1,w3,w13,w30],[w143,w19,w110,w1,w3,w13,w30],[w50,w110,w1,w3,w13,w30],[w50,w110,w1,w3,w30],[w169,w110,w1,w3,w13,w30],[w169,w110,w1,w3,w30],[w110,w1,w3,w13,w21,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_47 : LevelN true s16_T 6 s16_d_6_47 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 173 [792827095902063500,806177275710014128,121976182148890630,14922397949937188431,13600676446075821242,7389037125905912108,11292251267817153163,14639846836339084473,173918680749481145,115143929065760286,18208652026505273886,2161930993503707826,832052727804535270,2163383698032845280,1338339815994556902,1274677680489483025,153115475810497]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_48 : List (List Nat) := [[w154,w110,w1,w3,w13,w30],[w110,w1,w3,w13,w30,w247],[w110,w1,w3,w13,w31,w30],[w145,w110,w1,w3,w13,w30],[w110,w1,w3,w13,w30,w56],[w110,w1,w3,w13,w30,w317],[w143,w110,w1,w3,w13,w30],[w91,w5,w1,w3,w13,w30,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_48 : LevelN true s16_T 6 s16_d_6_48 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 183 [1210073027208487627,14632402690952444081,2748997644818516753,13308295825968927121,13313205647502330780,12685708636321290512,914831060039497928,2272910491461062973,7929907432233942197,10016015574632018434,7376905864999647408,631850957230621282,12819703840868774028,914705836743729772,14752870329442077579,2908132357904840890,3159475]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_49 : List (List Nat) := [[w19,w5,w1,w3,w13,w30,w168],[w91,w1,w3,w13,w30,w51],[w19,w91,w1,w3,w13,w30,w168],[w19,w35,w91,w3,w13,w30],[w19,w91,w1,w318,w3,w13,w30],[w114,w19,w91,w1,w3,w13,w30],[w143,w19,w91,w1,w3,w13,w30],[w91,w1,w3,w13,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_49 : LevelN true s16_T 6 s16_d_6_49 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 95 [76581593890633615,4476245823285218191,1083972345933077275,13328278925603827903,128616562864226780,301185203302657,1521952623506018252,12905977085273516939,1949425668300650167,763174522638]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_50 : List (List Nat) := [[w114,w91,w1,w3,w13,w30],[w5,w1,w3,w13,w27,w30,w51],[w19,w35,w5,w3,w13,w27,w30],[w143,w19,w5,w1,w3,w27,w30],[w170,w19,w5,w1,w3,w13,w30],[w5,w1,w3,w316,w13,w30,w51],[w5,w1,w3,w13,w30,w51,w319],[w320,w5,w1,w3,w13,w30,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_50 : LevelN true s16_T 6 s16_d_6_50 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 68 [17296918798226623923,13203159772087562480,16235791083833603573,10310292311210980593,9633396762869101241,7201583118053759815,12524291279480558047,162737199]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_51 : List (List Nat) := [[w5,w1,w3,w13,w21,w30,w51],[w154,w5,w1,w3,w13,w30,w51],[w5,w1,w3,w13,w31,w30,w51],[w145,w5,w1,w3,w13,w30,w51],[w5,w1,w3,w13,w51,w56],[w5,w1,w3,w13,w30,w51,w156],[w5,w1,w3,w13,w51,w317],[w5,w1,w3,w13,w30,w51,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_51 : LevelN true s16_T 6 s16_d_6_51 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 91 [5725692299073293073,8361877466672466829,10337387989760212209,5021970006697511423,12755796896317551645,795745545409272593,17297754637325572225,795906852217555723,1243375418720498715,1130330548]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_52 : List (List Nat) := [[w322,w5,w1,w3,w13,w30,w51],[w167,w1,w3,w13,w30],[w19,w5,w1,w3,w13,w304],[w19,w160,w5,w3,w13,w30],[w158,w19,w5,w1,w3,w13,w30],[w19,w5,w1,w3,w311,w13,w30],[w19,w179,w5,w3,w13,w30],[w174,w19,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_52 : LevelN true s16_T 6 s16_d_6_52 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 100 [2009201479510962620,5794775931276353694,12014033250968733952,1160249772876009472,1287765733295591425,15347074429530225429,4669119896545927000,863837330116632753,3109156496635457809,2999]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_53 : List (List Nat) := [[w19,w180,w1,w3,w13,w30],[w19,w181,w1,w3,w13,w30],[w19,w5,w182,w3,w13,w30],[w19,w5,w1,w3,w13,w30,w69],[w114,w19,w145,w5,w1,w13,w30],[w19,w175,w5,w1,w3,w13,w30],[w5,w1,w3,w323,w13,w30],[w19,w171,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_53 : LevelN true s16_T 6 s16_d_6_53 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 107 [3116649293318070784,40532816472007707,230160490169323955,1948354069667858832,1965242553200876541,1232808849598682382,1283985074386416927,3534427442019161807,1765858604404380210,384346640122952]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_54 : List (List Nat) := [[w171,w5,w1,w3,w13,w30],[w19,w5,w172,w3,w13,w30],[w63,w5,w1,w3,w13,w304],[w5,w1,w3,w13,w304,w317],[w5,w1,w3,w13,w31,w304],[w5,w1,w3,w13,w304,w324],[w5,w1,w325,w3,w13,w30],[w146,w5,w1,w3,w101,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_54 : LevelN true s16_T 6 s16_d_6_54 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 175 [1262164118379508259,2158655719895234440,481898129928066322,7726928377611512656,17561933640908585369,13360837844198057229,12296133892419374230,7726834723234817088,12964175098230642361,7726834478435601907,12225479273809221305,1454908124726270378,9962374807019567385,5497915018595028104,118685822665625]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_55 : List (List Nat) := [[w5,w1,w3,w101,w21,w30],[w114,w5,w1,w3,w101,w13,w30],[w5,w1,w3,w13,w30,w48],[w147,w5,w1,w3,w101,w13,w30],[w147,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w83,w326],[w5,w1,w3,w21,w30,w83],[w114,w5,w1,w3,w13,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_55 : LevelN true s16_T 6 s16_d_6_55 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 129 [12817590959021011259,17680883901120844819,18180970057681312553,13164238723206051085,13526358354116024598,1733887171386612609,15050954204791665793,1318178218690947574,15327070299694093371,2167271426715490740,2178505638225615675,4943715513369702161,12943245255001223601,41635920315]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_56 : List (List Nat) := [[w5,w1,w3,w13,w30,w83,w48],[w327,w5,w1,w3,w13,w30,w83],[w43,w5,w1,w3,w13,w30],[w186,w5,w1,w3,w30],[w5,w97,w1,w3,w21,w30,w56],[w114,w5,w97,w1,w3,w21,w30],[w136,w5,w97,w1,w3,w13,w30],[w114,w5,w97,w1,w3,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_56 : LevelN true s16_T 6 s16_d_6_56 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 97 [12941939812838611867,1983978233923314209,13277096071177286065,3394811358655222033,10780225642950232313,4292978535346332053,17735064686004870681,17948728347691293666,16074367292079702557,1953242253706209569,10]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_57 : List (List Nat) := [[w5,w185,w97,w1,w3,w13,w30],[w114,w5,w148,w1,w3,w13,w30],[w5,w148,w1,w3,w13,w30],[w63,w189,w5,w1,w3,w13,w30],[w63,w5,w1,w3,w13,w21,w56],[w5,w1,w3,w21,w30,w69],[w145,w5,w1,w3,w21,w30,w56],[w114,w145,w5,w1,w3,w21,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_57 : LevelN true s16_T 6 s16_d_6_57 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 82 [12784927092875845409,9295462065330398081,2159681748185073681,12804210387244202882,13141409139197564266,5493002982894355636,2178466326832426828,8500892266397642564,0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_58 : List (List Nat) := [[w189,w190,w1,w3,w13,w30],[w190,w1,w3,w13,w30],[w189,w5,w1,w3,w13,w30,w191],[w5,w1,w3,w13,w30,w191],[w328,w5,w1,w3,w13,w30],[w189,w5,w1,w13,w30,w56],[w114,w189,w5,w1,w3,w13,w30],[w114,w189,w5,w1,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_58 : LevelN true s16_T 6 s16_d_6_58 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 132 [1957668980517778715,2157991000916746080,3593620899625511922,7834465314568994336,13393179584017850398,1806561590172680625,12805782437992968633,12773355547292474161,12814642896142680497,7820632179382911409,15526606525596179229,1004792756919202225,1953286365053271125,36671861215]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_59 : List (List Nat) := [[w114,w5,w1,w3,w13,w21,w56],[w290,w5,w1,w3,w21,w30,w56],[w158,w5,w1,w3,w13,w56],[w114,w5,w219,w3,w13,w21,w30],[w114,w5,w117,w3,w13,w21,w30],[w5,w117,w3,w13,w21,w30],[w114,w5,w1,w3,w193,w21,w30],[w114,w5,w1,w3,w13,w192,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_59 : LevelN true s16_T 6 s16_d_6_59 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 77 [17506549138540397727,8071510188860938919,1692170151686227719,477112806690935007,1228274394872170992,14168043459280154945,8547721869858484507,126795870208]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_60 : List (List Nat) := [[w5,w1,w3,w13,w192,w30],[w5,w1,w3,w239,w21,w30],[w329,w158,w5,w1,w3,w13,w30],[w5,w1,w3,w330,w13,w30],[w328,w158,w5,w1,w3,w13,w30],[w114,w5,w1,w3,w331,w13,w30],[w332,w5,w1,w3,w13,w30],[w333,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_60 : LevelN true s16_T 6 s16_d_6_60 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 148 [15393154509261841187,13266229570758066497,13457288103903106228,13459636010900241091,274354229036038003,13282538005825790755,1969495744569772417,3593600337148229512,3612761679623617364,4294542285382094849,2428314429431692283,10456101050475813666,4287735293088832393,666174896956]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_61 : List (List Nat) := [[w22,w154,w5,w1,w3,w30,w56],[w114,w22,w154,w5,w1,w3,w30],[w114,w22,w5,w1,w3,w13,w56],[w114,w334,w5,w1,w3,w13,w30],[w114,w22,w5,w219,w3,w13,w30],[w114,w22,w5,w117,w3,w13,w30],[w335,w5,w1,w3,w262,w13,w30],[w114,w5,w1,w3,w262,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_61 : LevelN true s16_T 6 s16_d_6_61 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 23 [4903697063712287,14919057821070495761,6]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_62 : List (List Nat) := [[w5,w1,w3,w13,w30,w336],[w337,w5,w1,w3,w262,w13,w30],[w337,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w93,w56],[w338,w5,w1,w3,w13,w30],[w63,w154,w5,w1,w3,w13,w56],[w154,w5,w1,w3,w31,w30,w56],[w114,w154,w5,w1,w3,w31,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_62 : LevelN true s16_T 6 s16_d_6_62 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 98 [8174327011149423395,11030197504879102812,12803928029756146817,13842949905217269937,2428289298152670657,13295111610486168354,9531940872142930096,5153790007144009499,28]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_63 : List (List Nat) := [[w174,w154,w5,w1,w3,w30],[w154,w136,w5,w1,w3,w13,w30],[w114,w154,w5,w1,w3,w13,w56],[w154,w5,w1,w3,w30,w56,w339],[w114,w195,w5,w1,w3,w13,w30],[w195,w5,w1,w3,w13,w30],[w154,w5,w185,w1,w3,w13,w30],[w114,w154,w5,w1,w3,w340,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_63 : LevelN true s16_T 6 s16_d_6_63 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 69 [8587004905755052811,15352199791866784940,446383336187904180,7142133175749970849,1689276780406452771,14281441131899502776,1125948263350453]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_64 : List (List Nat) := [[w223,w154,w5,w1,w3,w30],[w63,w197,w5,w1,w3,w13],[w5,w166,w3,w13,w30,w247],[w5,w1,w3,w13,w341,w30],[w5,w1,w3,w13,w342,w30],[w198,w1,w3,w13,w30,w247],[w197,w5,w198,w1,w3,w13,w30],[w197,w198,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_64 : LevelN true s16_T 6 s16_d_6_64 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 177 [13961487720360157370,814156659940423441,6595552561593011211,6456623123638688603,1806702890244741541,4256314081146509441,4648138381818274637,8945032322255975488,5022802259583533436,14006870388232595271,10018539845607721879,17417868724087075305,239173680053836145,13272635427478249099,17843105563072311441,10059787143311237917,139]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_65 : List (List Nat) := [[w198,w1,w3,w13,w30],[w197,w343,w1,w3,w13,w30],[w197,w5,w1,w3,w13,w199,w30],[w63,w344,w5,w1,w3,w13,w30],[w63,w201,w5,w1,w3,w30],[w63,w202,w5,w1,w3,w30],[w63,w5,w71,w1,w3,w13,w56],[w63,w5,w1,w3,w345,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_65 : LevelN true s16_T 6 s16_d_6_65 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 128 [137555403423616994,1969510215446334302,13957976526157886747,13050054398493704637,4263645637070927185,12976295610310280987,705570245416733123,7392161381297699689,7377501405029296287,7570375833618004656,487266128707889931,1923525438253691051,258020882]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_66 : List (List Nat) := [[w63,w94,w5,w1,w3,w13,w56],[w63,w5,w1,w3,w140,w13,w56],[w63,w5,w1,w140,w13,w56],[w346,w5,w1,w3,w140,w13,w30],[w347,w5,w1,w3,w140,w13,w30],[w5,w1,w348,w3,w140,w13,w30],[w349,w5,w1,w3,w140,w13,w30],[w63,w5,w1,w350,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_66 : LevelN true s16_T 6 s16_d_6_66 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 57 [12152605198419408560,13433013631867136905,16082841160220051622,12988864132839259408,12684967156042636144,178940838]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_67 : List (List Nat) := [[w63,w145,w5,w1,w3,w351,w30],[w63,w352,w5,w1,w3,w13,w30],[w63,w5,w1,w3,w13,w351,w56],[w63,w5,w1,w3,w353,w13,w56],[w5,w1,w354,w3,w13,w30],[w63,w5,w1,w3,w13,w355],[w5,w1,w3,w13,w204,w30],[w63,w179,w5,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_67 : LevelN true s16_T 6 s16_d_6_67 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 98 [6154927227737805841,8208452745500529585,8629351722600209,11072843252590969002,17587708315560982666,16192851582062275331,11495457399688076112,2745]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_68 : List (List Nat) := [[w63,w5,w1,w3,w13,w31,w56],[w356,w5,w1,w3,w13,w30],[w63,w5,w1,w3,w13,w357],[w205,w5,w1,w3,w13,w30],[w63,w180,w1,w3,w13,w30],[w63,w181,w1,w3,w13,w30],[w63,w5,w182,w3,w13,w30],[w63,w145,w5,w1,w3,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_68 : LevelN true s16_T 6 s16_d_6_68 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 150 [9449178325034483563,9275587255984015479,49733153092319755,11028084822277453680,4717265817230784650,2234944272922674193,3116520745025806952,7392160722285138987,1953161448474765663,18253886820401888576,1953250314708972953,16105430130176923972,13501692698339749953,166]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_69 : List (List Nat) := [[w63,w5,w1,w3,w13,w56,w156],[w63,w5,w1,w3,w13,w56,w248],[w358,w63,w5,w1,w3,w13,w56],[w63,w5,w1,w3,w13,w56,w339],[w290,w63,w5,w1,w3,w13,w56],[w5,w1,w3,w359,w31,w30],[w360,w5,w1,w3,w13,w30],[w5,w1,w3,w359,w30,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_69 : LevelN true s16_T 6 s16_d_6_69 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 99 [7769262069503322889,7400893988687900991,4593044858330901408,7762510996041496243,8622770185058519389,4924741321290927172,11937235089132423332,14178091066381215129,14450546469902132292,279484]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_70 : List (List Nat) := [[w214,w5,w1,w3,w30],[w5,w1,w3,w13,w30,w216],[w5,w166,w1,w3,w13,w30,w56],[w114,w5,w166,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w208],[w179,w5,w1,w3,w13,w30,w56],[w114,w179,w5,w1,w3,w13,w30],[w174,w5,w1,w3,w13,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_70 : LevelN true s16_T 6 s16_d_6_70 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 122 [4746577660151198176,2162267535350308429,9332268918902558285,1677381610842660763,1975931938708830209,18126037427894106897,1923669777492550435,2592269185997451531,792837605236673432,9951695920800250257,1983271305990408056,1799982]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_71 : List (List Nat) := [[w361,w174,w5,w1,w3,w13,w30],[w362,w174,w5,w1,w3,w13,w30],[w363,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w364],[w180,w1,w3,w13,w30,w56],[w181,w1,w3,w13,w30,w56],[w114,w181,w1,w3,w13,w30],[w53,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_71 : LevelN true s16_T 6 s16_d_6_71 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 152 [3731525934907243385,10481864323070657314,1711687969470501049,1257758130285582353,10403560974398268128,194810671446100251,15110376864037189552,1950006487970326015,220028770420110350,12700218294527975177,5202260089100328705,6168032719112614276,65126769311641]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_72 : List (List Nat) := [[w5,w1,w182,w3,w13,w30,w56],[w114,w5,w1,w182,w3,w13,w30],[w5,w103,w1,w3,w13,w30,w56],[w114,w5,w103,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w69,w365],[w366,w5,w1,w3,w13,w30,w69],[w5,w1,w3,w13,w69,w56],[w145,w5,w117,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_72 : LevelN true s16_T 6 s16_d_6_72 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 88 [1979952126882454367,9231566735945097113,1806102988940480875,5475044253696831936,45863669516029875,9345454758731763503,5225331436664265610,5899456152189656840,506612330512]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_73 : List (List Nat) := [[w5,w367,w1,w3,w13,w30,w56],[w206,w5,w1,w3,w13,w30,w56],[w5,w1,w207,w3,w13,w30,w56],[w5,w368,w1,w3,w13,w30,w56],[w167,w1,w3,w13,w30,w56],[w369,w1,w3,w13,w30,w56],[w5,w117,w1,w3,w13,w56],[w5,w370,w1,w3,w13,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_73 : LevelN true s16_T 6 s16_d_6_73 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 112 [15127902772124128952,17517754875978652568,10385591130254335750,157064254284955912,12682144183286675634,12682331923107777288,1951948388611866055,1948733856456383313,16730317018713807883,11940654957567012865,79776077905073848]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_74 : List (List Nat) := [[w209,w5,w1,w3,w13,w30,w56],[w210,w1,w3,w13,w30,w56],[w211,w1,w3,w13,w30,w56],[w5,w1,w212,w3,w13,w30,w56],[w5,w371,w1,w3,w13,w30,w56],[w5,w117,w1,w219,w3,w13,w30],[w5,w1,w219,w3,w13,w340,w30],[w5,w117,w1,w3,w193,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_74 : LevelN true s16_T 6 s16_d_6_74 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 98 [52290510655160895,436278800240738862,883185327961838009,11528506074533165824,4747286389699875546,9347706949505037339,10489283250016949055,16115302168211233131,1490763476278940241,7633941246150131997]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_75 : List (List Nat) := [[w114,w372,w117,w1,w3,w13,w30],[w114,w372,w1,w3,w13,w30],[w1,w373,w3,w13,w30],[w114,w5,w218,w1,w3,w13,w30],[w114,w374,w5,w1,w3,w13,w30],[w114,w5,w1,w3,w13,w220,w30],[w114,w375,w5,w1,w3,w13,w30],[w5,w1,w3,w376,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_75 : LevelN true s16_T 6 s16_d_6_75 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 82 [73485918480543765,2143714367599807232,2200991432412369454,10132818945534659505,8157459255529836720,3616418059723276752,12806064106085600450,139]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_76 : List (List Nat) := [[w5,w1,w3,w377,w13,w30],[w223,w54,w1,w3,w13,w30],[w54,w1,w3,w13,w30],[w223,w5,w1,w221,w3,w13,w30],[w223,w5,w222,w1,w3,w13,w30],[w378,w5,w1,w3,w13,w30],[w379,w5,w1,w3,w239,w13,w30],[w5,w380,w1,w3,w239,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_76 : LevelN true s16_T 6 s16_d_6_76 := levelStep_fast (nl := 236) (nx := s16_x_5) (decHints s16_P 121 [8579895438563943203,11464813015285369729,7377371295089553854,12808995660122292251,2432421746527290034,16149452940071928062,14420272137205915237,1008700098197736561,2428316127854270756,4689541424271792930,4331095751720546776,4070573820566]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_6 : List (List Nat) := ((((((s16_d_6_0 ++ s16_d_6_1) ++ (s16_d_6_2 ++ s16_d_6_3)) ++ ((s16_d_6_4 ++ s16_d_6_5) ++ (s16_d_6_6 ++ (s16_d_6_7 ++ s16_d_6_8)))) ++ (((s16_d_6_9 ++ s16_d_6_10) ++ (s16_d_6_11 ++ (s16_d_6_12 ++ s16_d_6_13))) ++ ((s16_d_6_14 ++ s16_d_6_15) ++ (s16_d_6_16 ++ (s16_d_6_17 ++ s16_d_6_18))))) ++ ((((s16_d_6_19 ++ s16_d_6_20) ++ (s16_d_6_21 ++ s16_d_6_22)) ++ ((s16_d_6_23 ++ s16_d_6_24) ++ (s16_d_6_25 ++ (s16_d_6_26 ++ s16_d_6_27)))) ++ (((s16_d_6_28 ++ s16_d_6_29) ++ (s16_d_6_30 ++ (s16_d_6_31 ++ s16_d_6_32))) ++ ((s16_d_6_33 ++ s16_d_6_34) ++ (s16_d_6_35 ++ (s16_d_6_36 ++ s16_d_6_37)))))) ++ (((((s16_d_6_38 ++ s16_d_6_39) ++ (s16_d_6_40 ++ s16_d_6_41)) ++ ((s16_d_6_42 ++ s16_d_6_43) ++ (s16_d_6_44 ++ (s16_d_6_45 ++ s16_d_6_46)))) ++ (((s16_d_6_47 ++ s16_d_6_48) ++ (s16_d_6_49 ++ (s16_d_6_50 ++ s16_d_6_51))) ++ ((s16_d_6_52 ++ s16_d_6_53) ++ (s16_d_6_54 ++ (s16_d_6_55 ++ s16_d_6_56))))) ++ ((((s16_d_6_57 ++ s16_d_6_58) ++ (s16_d_6_59 ++ (s16_d_6_60 ++ s16_d_6_61))) ++ ((s16_d_6_62 ++ s16_d_6_63) ++ (s16_d_6_64 ++ (s16_d_6_65 ++ s16_d_6_66)))) ++ (((s16_d_6_67 ++ s16_d_6_68) ++ (s16_d_6_69 ++ (s16_d_6_70 ++ s16_d_6_71))) ++ ((s16_d_6_72 ++ s16_d_6_73) ++ (s16_d_6_74 ++ (s16_d_6_75 ++ s16_d_6_76)))))))
set_option maxRecDepth 16384 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 s16_l_6_1) (LevelN_append s16_l_6_2 s16_l_6_3)) (LevelN_append (LevelN_append s16_l_6_4 s16_l_6_5) (LevelN_append s16_l_6_6 (LevelN_append s16_l_6_7 s16_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_9 s16_l_6_10) (LevelN_append s16_l_6_11 (LevelN_append s16_l_6_12 s16_l_6_13))) (LevelN_append (LevelN_append s16_l_6_14 s16_l_6_15) (LevelN_append s16_l_6_16 (LevelN_append s16_l_6_17 s16_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_19 s16_l_6_20) (LevelN_append s16_l_6_21 s16_l_6_22)) (LevelN_append (LevelN_append s16_l_6_23 s16_l_6_24) (LevelN_append s16_l_6_25 (LevelN_append s16_l_6_26 s16_l_6_27)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_28 s16_l_6_29) (LevelN_append s16_l_6_30 (LevelN_append s16_l_6_31 s16_l_6_32))) (LevelN_append (LevelN_append s16_l_6_33 s16_l_6_34) (LevelN_append s16_l_6_35 (LevelN_append s16_l_6_36 s16_l_6_37)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_38 s16_l_6_39) (LevelN_append s16_l_6_40 s16_l_6_41)) (LevelN_append (LevelN_append s16_l_6_42 s16_l_6_43) (LevelN_append s16_l_6_44 (LevelN_append s16_l_6_45 s16_l_6_46)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_47 s16_l_6_48) (LevelN_append s16_l_6_49 (LevelN_append s16_l_6_50 s16_l_6_51))) (LevelN_append (LevelN_append s16_l_6_52 s16_l_6_53) (LevelN_append s16_l_6_54 (LevelN_append s16_l_6_55 s16_l_6_56))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_57 s16_l_6_58) (LevelN_append s16_l_6_59 (LevelN_append s16_l_6_60 s16_l_6_61))) (LevelN_append (LevelN_append s16_l_6_62 s16_l_6_63) (LevelN_append s16_l_6_64 (LevelN_append s16_l_6_65 s16_l_6_66)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_67 s16_l_6_68) (LevelN_append s16_l_6_69 (LevelN_append s16_l_6_70 s16_l_6_71))) (LevelN_append (LevelN_append s16_l_6_72 s16_l_6_73) (LevelN_append s16_l_6_74 (LevelN_append s16_l_6_75 s16_l_6_76)))))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 616 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w8,w5,w1,w3,w13,w30],[w5,w1,w3,w37,w13,w30],[w381,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 214 [1662127402949415697,1382068597313508369,1382919983488440803,1950341289124843491,1230913253447565589,12982500044889063856,1981971823016225649,2173973889853486095,8088515577095722467,3472697527860478064,1519138114526503699,4399789366610625813,5859554214133293843,9660648985376133457,17735444777911328299,12701263723150482208,12982518045946044665,1174450482034]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w7,w1,w2,w3,w13,w30],[w7,w5,w1,w3,w13,w30,w56],[w114,w7,w5,w1,w3,w13,w30],[w8,w1,w2,w3,w13,w30],[w20,w1,w2,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 222 [1098333149301002977,10545495326927826461,8735622837970469,12803734270965779302,2375569692219374337,13236496125104993551,139799034003013873,1519602800746561659,50859786008659461,3535853571812626688,792634702737445666,13816398109690496176,16202544692973243325,1602736307551002977,3595664757641581358,4561638667251168049,6152450483058602997,12956856265417425414,3127151987792027682,1579]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w36,w1,w2,w3,w13,w30],[w1,w2,w3,w13,w30,w44],[w157,w1,w2,w3,w13,w30],[w19,w5,w1,w2,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 204 [3711234245244674578,16797867178289684003,1293294925829512801,16155311153797554914,2387442520386768369,2481427586415206690,9372598313995348046,16365555368142579680,4481132439553651473,11537766931634336562,7090402076213535234,6944597915956568710,12610379342642549038,1252427244931584017,1513509647108018448,247428601638793952,1539436635]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w63,w5,w1,w2,w3,w13,w30],[w5,w1,w382,w3,w13,w30],[w5,w1,w3,w383,w13,w30],[w0,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 261 [12757960045876027665,1231190658877427738,17772926056372725349,5111786161152157393,2522580970133546630,144680475061986050,5765453060377845762,2460836100610174976,9223548509552144448,2318833371339334624,152667091355427022,4789334602896530946,2315696722940142210,1166485149571950607,2256228042670626,2450556340239076159,12682224520229159424,12627537904028433235,428302794754]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w384,w5,w1,w3,w13,w30],[w5,w1,w60,w2,w3,w30],[w5,w1,w60,w3,w30],[w61,w5,w1,w2,w3,w30],[w61,w5,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 194 [2821349191054414562,9808316274632565826,16149452967655927266,2764683084851977829,2500094148865237481,2459002917947317767,16439586825601163814,4805892924516729345,16460128142468534302,3108021533558980357,2332342485493342274,2315384700007491166,2162332699201773602,1293098426754555367,7237097698960090662,6300144]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w5,w1,w3,w13,w30,w385],[w62,w5,w1,w3,w13,w30],[w5,w1,w2,w3,w13,w30,w56],[w5,w1,w2,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 244 [2189287209153200866,2442643017620652626,9666456699261101092,37777254692295202,5077375672938395238,7358928103795745314,12736730610759000674,652747507597917011,8730010746576955,8872129899267294830,17293998530039324512,2449588813979975722,191975103704107008,6944550763569814274,3320051436828201657,1157446970514809571,2170772541865859353,7071357586903298628,509993090]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_6 : List (List Nat) := [[w5,w1,w3,w32,w13,w30],[w5,w1,w386,w3,w13,w30],[w5,w1,w3,w13,w30,w64]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_6 : LevelN true s16_T 7 s16_d_7_6 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 191 [4413302324661057763,1954580174520561758,7418837014156588369,17305955687208071989,8193220905148619520,18320392045992195883,1360964684605243210,73466082173652963,11935994021555490818,4900040050986726197,3315408952988049536,4084260939655930554,3121756962703996977,6344769808446084453,964007467101053621,18063943595417333931,3130762789394757274,53703348]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_7 : List (List Nat) := [[w23,w8,w1,w3,w13,w30],[w23,w36,w1,w3,w13,w30],[w23,w1,w3,w13,w30,w44],[w23,w5,w16,w1,w3,w13,w30],[w19,w23,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_7 : LevelN true s16_T 7 s16_d_7_7 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 261 [6188401297106006321,1508864252304249825,3617422887277868640,3868361400219063283,3108384343558001203,2518241125638050347,7147096191671793926,3932405952057770672,3690755638524306211,13054532546117825336,365391031120516690,60246704775147563,13126633230804593263,121338878579880482,5849986459321572865,5764626222805029146,1493243628553830673,4878606376770415,12795026927374758417,1945837708482910482,6246311517332656155,1248674832465330523,20737]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_8 : List (List Nat) := [[w63,w23,w5,w1,w3,w13,w30],[w23,w5,w1,w3,w13,w30,w56],[w114,w23,w5,w1,w3,w13,w30],[w387,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_8 : LevelN true s16_T 7 s16_d_7_8 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 209 [12326654619128239713,8021299171746296065,1752138003147086422,6994461103865418006,1953154896541834671,12613873924371822512,17417587425689450423,5692685901137818595,12900484231432427441,2138943496354148919,196235983724087577,230212355855758080,1154487291355464243,988452776474313807,10209898656610114382,16222271522250940635,7025971789707731202,6776195183678685457,486]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_9 : List (List Nat) := [[w5,w1,w3,w237,w13,w30],[w388,w5,w1,w3,w13,w30],[w5,w389,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_9 : LevelN true s16_T 7 s16_d_7_9 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 255 [3468387585651380257,76580023340900386,7012475503127908369,577594378930749713,17442834225188831237,9313744681693274496,712024084455690593,149220229740881502,144680346181566800,8102046296220958994,9358702187053613120,438279718946537752,2314873736859919966,9665435232524183078,6995798112115708194,967997738556950033,7450165857891649030,1120100]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_10 : List (List Nat) := [[w390,w5,w1,w3,w13,w30],[w145,w8,w5,w1,w3,w13,w30],[w8,w5,w1,w3,w13,w30,w56],[w143,w8,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_10 : LevelN true s16_T 7 s16_d_7_10 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 207 [1662127402949415441,712024093043528721,289444559400855166,12778140626191516433,3098483464215068672,967997119836209632,16144002454743744522,470626989639600050,6485466388748048384,1636534147827953664,13020105216605816085,1253236918105227264,6938893569718563363,7252577666188861622,7392208565836212087,1795187557550891]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_11 : List (List Nat) := [[w5,w1,w240,w3,w13,w30],[w6,w5,w1,w3,w13,w30],[w36,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_11 : LevelN true s16_T 7 s16_d_7_11 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 178 [10377388616252070627,42104228937306117,9604341242169136473,649275399205680473,2167108911460227594,1256804467296428339,1239300791937892673,794007172604107235,3509061341346923184,2603981162528510514,2460698382598350706,2513891375957877560,136887776747324211,124510]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_12 : List (List Nat) := [[w5,w1,w3,w13,w30,w72],[w5,w1,w3,w13,w72],[w20,w1,w3,w34,w13,w30],[w20,w1,w3,w13,w30,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_12 : LevelN true s16_T 7 s16_d_7_12 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 191 [590877570211594035,9197857204539142309,12694245822897956192,7064071981952049154,13198716468267461480,5822652112734464834,12745004781755109295,2174007854913204308,3316869342535295971,3937664685950960130,11529780457040699443,2514124541449153378,16155406020400820963,144685445465985714,444496679576702469,13744538114]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_13 : List (List Nat) := [[w19,w20,w5,w1,w3,w13,w30],[w63,w20,w5,w1,w3,w13,w30],[w36,w1,w3,w34,w13,w30],[w5,w1,w3,w34,w12,w13,w30],[w19,w5,w1,w3,w34,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_13 : LevelN true s16_T 7 s16_d_7_13 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 268 [231126278537674943,480307033784234064,410865552312042768,5971861459192314618,9176842014900113488,3828099812003484947,6103454830467614307,9489278708017877278,17751612312102404005,2173732655867471248,7274124966765954019,3688982959755540015,2189421092381009376,1945590374308983776,1958508424441557008,13875891963766649267,3106158894471121420,2459025848442926619,1306064851830846235,17747308628537449234,72339186287778587,1946030028517929041,6569641282396794939]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_14 : List (List Nat) := [[w5,w77,w1,w3,w34,w13,w30],[w5,w77,w1,w3,w13,w30],[w78,w5,w1,w3,w34,w13,w30],[w78,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_14 : LevelN true s16_T 7 s16_d_7_14 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 243 [2667028447718417187,2449991615133168821,7260048048346436114,1235717069632696838,5909286834157990177,76899710742700210,1237348060088070417,17371438598534926721,9435173092201664871,154004429865006688,2442722666492350515,17573696683980496930,7085021974267061636,5765207947082961506,6369382450297111443,2666739156845435263,6413796993760907040,10833858859716316661,828390767908781909,6896486]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_15 : List (List Nat) := [[w5,w97,w1,w3,w34,w13,w30],[w154,w5,w1,w3,w34,w13,w30],[w5,w1,w3,w34,w13,w30,w247],[w63,w5,w1,w3,w34,w13,w30],[w145,w5,w1,w3,w34,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_15 : LevelN true s16_T 7 s16_d_7_15 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 298 [7129961474448237347,1490974814312803157,13766674980536394315,4327380231821157716,6137046555796935057,10734809610737435829,1953160718009874111,14407213275241203008,6153505843067670751,13784407890174768373,4950218307226931603,12877422252164236407,17732215598196090212,456664933479290471,7266168218965777157,2708394178065630824,7363987193705351974,12763520620579369392,7373714970518273898,12102950527297003114,6968822819172214358,5887103779047966312,2626288199914893083,7928054550693426036,12682219201147404059,740684308319764481,3151]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_16 : List (List Nat) := [[w5,w1,w3,w34,w13,w30,w56],[w5,w1,w3,w245,w34,w13,w30],[w5,w1,w3,w13,w30,w248],[w82,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_16 : LevelN true s16_T 7 s16_d_7_16 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 214 [589725411493754336,16163895953923160048,6919921628026265698,9381476449489489791,3611922097094374584,2701978079251849778,3098511934969564050,7224384177853309554,17429157195532362338,2455058183986375828,2603615085345657362,7521541918479033383,7494943503225808481,11539953023264974692,17303500634299195906,15696943569793182477,6972962680208798969,65408895]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_17 : List (List Nat) := [[w143,w5,w1,w3,w34,w13,w30],[w5,w1,w252,w3,w13,w30],[w5,w38,w1,w3,w13,w30],[w5,w1,w3,w34,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_17 : LevelN true s16_T 7 s16_d_7_17 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 200 [1953167779792892451,1006074314713613888,9796426688533063246,5092634818587572582,3918895314157139572,2203351544012616110,4818886856803308949,9280775342069411952,1374461083391858144,1157724438119256894,1734190524674414353,804840317094650113,16167414907600571179,7290011359727722785,4788014983218934558,2089541575298]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_18 : List (List Nat) := [[w5,w1,w3,w13,w30,w391],[w4,w36,w1,w3,w13,w30],[w4,w19,w5,w1,w3,w13,w30],[w63,w4,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_18 : LevelN true s16_T 7 s16_d_7_18 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 217 [12817388796893136611,288144883002194,3125506946221606145,17306830908468495915,208013521847333655,9009618128741171,7662402754084471298,3458783438170711520,1160521333274125083,6564847135479672833,1946030041765904899,440083987030547243,48153180910918446,12803846106139283713,6129932678837521153,4254506738605445263,7302123516542128376,1113535]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_19 : List (List Nat) := [[w4,w5,w1,w3,w13,w30,w56],[w36,w5,w1,w33,w3,w13,w30],[w5,w1,w33,w3,w13,w30],[w36,w39,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_19 : LevelN true s16_T 7 s16_d_7_19 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 252 [121626876781271808,3603592428098617352,2531897325136642843,367918227619164160,2306601335966271006,3368635492732314974,2464192622502230930,9678253566605618,5901495300319609702,144717248560507170,135765603920269970,3487573256579319184,9676398836208112985,723113271883461977,2670953597699177318,17478226117821341726,2537619090279916088,2190071799414456370,7082176503948440098,26112]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_20 : List (List Nat) := [[w39,w5,w1,w3,w13,w30],[w36,w5,w1,w3,w254,w30],[w5,w1,w3,w254,w30],[w36,w5,w67,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_20 : LevelN true s16_T 7 s16_d_7_20 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 205 [1530681943326138849,10311013410498745105,5909288827009634581,7413209627659477170,14919130383760949424,2453602128811516514,16312638605166293536,7125304968844550833,16599707364394475010,2746758175694463665,5720107009580003366,2443027563693893885,4908961592099941154,3612509388446806706,17488288801830871851,3459711147508638257,2163050201650161186,486]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_21 : List (List Nat) := [[w36,w5,w67,w1,w3,w30],[w5,w67,w1,w3,w30],[w5,w1,w3,w13,w30,w68],[w96,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_21 : LevelN true s16_T 7 s16_d_7_21 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 201 [10313845344620950242,17429601407692046883,7053205337388802609,2163855700928623794,12962518620983656934,17790610930774715170,4278574624270074492,2985717392985843855,9665395666278817824,14324207734371812898,7305232877651162358,7135391072100419169,2838507345123238664,17374361803878965582,2821349191054405661,784227707396432962,136982629736013598,124542]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_22 : List (List Nat) := [[w36,w1,w3,w13,w276,w30],[w29,w36,w1,w3,w13,w30],[w36,w1,w3,w13,w30,w44],[w157,w36,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_22 : LevelN true s16_T 7 s16_d_7_22 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 215 [16303667140575310306,3324187253573297218,2323331704236147167,3685666475994198496,1581576751114813919,17461075034556801763,2245926990096053064,17487685113635808323,12709825922752230721,13141553212688106162,3612477279416021218,9431244489673204275,12879044918550651522,9082862345543665906,3328919758822310882,2513961745759036214,7360682942355875170,12728589140579831595,6929635407087086418,11872]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_23 : List (List Nat) := [[w36,w5,w1,w3,w12,w13,w30],[w19,w36,w5,w1,w3,w13,w30],[w36,w5,w97,w1,w3,w13,w30],[w154,w36,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_23 : LevelN true s16_T 7 s16_d_7_23 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 245 [13835760986810781952,651344107213438204,22606111859286814,6243507695198215685,360344977057907536,5836782379530398539,14932529319932715024,14928872353200907704,7132016666451708427,1287830830218023467,4994941760371313446,6889656082612320043,6454276960971536816,17590826303759275567,7300418459799530424,12980590953489546703,5990362846675856624,13044105606853775906,5879754380601761634,17651230113963387717,5959765680211741327,5416505625622240399]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_24 : List (List Nat) := [[w36,w5,w1,w3,w13,w30,w247],[w63,w36,w5,w1,w3,w13,w30],[w145,w36,w5,w1,w3,w13,w30],[w143,w36,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_24 : LevelN true s16_T 7 s16_d_7_24 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 278 [7876599375220609382,7086803663945481110,6221272733198447970,6225518552144028518,6102834179043821158,17374314152068473525,3694625298833367393,7298975086026596454,7390138047697146214,9828711420865868726,12278543175356134134,2459021128768317014,193973502046057259,130332809927304704,651344109486174272,3113658784956754766,17747351642178760779,3653020056925004885,13141586863937901747,8603048891571052130,7112985458164384871,14610999587665554278,6695786]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_25 : List (List Nat) := [[w5,w1,w45,w3,w13,w30],[w266,w5,w1,w3,w13,w30],[w5,w1,w3,w268,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_25 : LevelN true s16_T 7 s16_d_7_25 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 161 [6436738130554067683,17679254468594094837,5638680659604035937,9908515069774611477,16109971779661081412,3535682235745876513,4688529861002735889,3594295889000218897,1247800966071295537,16473027202017599041,1684066648334073393,3895035215727408411,1946650372552662517,16076587746916712880,16465640307688341281,1]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_26 : List (List Nat) := [[w392,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w119],[w123,w1,w3,w13,w30,w44],[w123,w5,w16,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_26 : LevelN true s16_T 7 s16_d_7_26 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 238 [4914325494545057251,11400862499772621828,6493700143902109236,3117649835516511322,6482987979278005316,14224291038948059637,7053856461593466129,2157255477712936813,17420049931340734307,17501978006747644701,4049642278191751993,3124603896890460115,5920599495704667435,9941362807075418800,7408670658372070752,50440588539097643,1225827660130701587,3619299393340970321,8575979935359873026,2639734647047175,266346654490424661]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_27 : List (List Nat) := [[w19,w123,w5,w1,w3,w13,w30],[w63,w123,w5,w1,w3,w13,w30],[w123,w5,w1,w3,w13,w30,w56],[w114,w123,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_27 : LevelN true s16_T 7 s16_d_7_27 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 271 [5859469116906795313,14446096505238323,13111745953495555225,6184274966759563583,6241807664145346577,689147083410681947,6535058666133622101,7143328262043025887,11273716856532385542,6205772341712622711,7892112349541126421,6126009768276440709,15482354328432712037,6880253513031988150,6876287995752422150,17417587425689450424,13740669909198959133,13993300299347316743,10466245961145833152,8362178894591167596,15781510297741444972,10390405992751383007,12701285056841296368,17509355580938718647,12685989277460169696,3300554290355133]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_28 : List (List Nat) := [[w5,w1,w3,w12,w13,w276,w30],[w19,w5,w1,w3,w13,w276,w30],[w5,w280,w1,w3,w13,w30],[w259,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_28 : LevelN true s16_T 7 s16_d_7_28 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 244 [12961518195275158272,8367125916047966208,7280481146453558599,3513966528575224309,8592880184507179552,7255311193499242516,3314842841414189535,12685265763737600011,2167097909307023109,7089201649845014802,1229501524218953234,1229572716895670547,137190332597022232,811283695971732895,401473335193532273,2157426950198752368,2666739155555735861,10737961385713440,8530021543025049785,2093275017246]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_29 : List (List Nat) := [[w5,w1,w3,w13,w276,w30,w247],[w63,w5,w1,w3,w13,w276,w30],[w5,w1,w393,w3,w13,w30],[w282,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_29 : LevelN true s16_T 7 s16_d_7_29 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 241 [7014288465494185573,1125731296728540817,7387952081146076933,13147825451247646056,51599939064767024,6967474856067680116,12818945924503309131,7666827925565539056,9658929626189471222,298086548740638822,5769146444983443490,4748881593793503248,16681333709127235383,298433994413252099,3981717602819903536,146372141858703159,2314410885424226306,5899708872346689568,2092152645480]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_30 : List (List Nat) := [[w5,w1,w3,w13,w276,w30,w56],[w277,w5,w1,w3,w13,w30],[w5,w1,w90,w3,w13,w30],[w5,w284,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_30 : LevelN true s16_T 7 s16_d_7_30 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 225 [158249149099061248,13353700036337261042,8360851371431627600,1947533385258109044,7522177033443936075,21223185779615329,171813498860812167,2747868568172495403,16581814890847657730,3579855822653496945,6309746537228062510,817685602107438055,812027912103023071,12891423869355734424,8844315264752155315,1386566707888732958,1662127403033303523,1674802573075813393,5899685953784637262,1997247]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_31 : List (List Nat) := [[w5,w1,w3,w260,w13,w30],[w5,w1,w287,w3,w13,w30],[w5,w1,w3,w13,w30,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_31 : LevelN true s16_T 7 s16_d_7_31 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 159 [424206944313932003,17300047942495789535,2194749571189515805,281249805368161757,15289285868707126237,16093083253906283405,1155452794711422561,2193382889547108432,9241472697420175962,2196135959081255072,9719738743081329530,6440674512808674099,14314161415919591911,7054700917393675539,17310848952737849213,13899830235376899613,8612984225080417779,819]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_32 : List (List Nat) := [[w29,w5,w16,w1,w3,w13,w30],[w29,w19,w5,w1,w3,w13,w30],[w29,w5,w97,w1,w3,w30],[w63,w29,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_32 : LevelN true s16_T 7 s16_d_7_32 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 255 [218176023765790731,16069037056188289283,11581114052377444449,4611881594242736931,13114888792542574448,17343362942578130944,3971595088086378269,795752896435794099,49734629814110977,834887721981272543,3678073592171508571,7239267519951080192,3303986819330527,8205292486511341579,16669920578254532790,3337366682107913288,9736206556367574047,815349739240157924,8205387057200844981,798006026861747706,3688642756096417547,792841831187899170,12776911202897934148,7395107821077598384,9802941821997273272,12733095665044497909,16133897109761624928,33566482289]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_33 : List (List Nat) := [[w29,w145,w5,w1,w3,w30],[w29,w5,w1,w3,w13,w30,w56],[w114,w29,w5,w1,w3,w13,w30],[w143,w29,w5,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_33 : LevelN true s16_T 7 s16_d_7_33 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 239 [2193356869621376116,9358319774035027012,3117689967611245633,195096243766035120,4674462024380121131,4043652180519809975,13569872405537754608,13258599165667384823,12936725701156796375,12905966752119880503,3462898710606232231,2158492916952277883,815362028355840935,16962351012912168629,523967727642834045,3593986980661179136,8575979637748998707,5899674888841479175,15815942468603346365,1133624933806354440,6792066454240867886,8278891677247570399,8608765233805620292,17738380077028827832,13645690435148048066,1826827404131171]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_34 : List (List Nat) := [[w292,w1,w3,w13,w30,w44],[w19,w292,w5,w1,w3,w13,w30],[w63,w292,w5,w1,w3,w13,w30],[w292,w5,w1,w3,w13,w30,w56],[w5,w1,w3,w12,w13,w30,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_34 : LevelN true s16_T 7 s16_d_7_34 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 277 [3325947026862123810,16335084200084842536,2189279924704124513,10165771369302880802,10169726317341184688,10961187854839513139,6580568366224793775,650998891818627213,3766722407971886096,4614777303405585186,7570376585428505719,3415429901873218922,1908880873972656,324374051433136236,767476365990660,9358306518398664939,432355506973580796,3617850673695508294,72063357967946242,4469078606824243679,2157321168994088267,14699913050195108088,5]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_35 : List (List Nat) := [[w19,w5,w1,w3,w13,w30,w44],[w5,w97,w1,w3,w13,w30,w44],[w154,w5,w1,w3,w13,w30,w44],[w5,w109,w1,w3,w13,w30,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_35 : LevelN true s16_T 7 s16_d_7_35 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 275 [360344084439769603,109693569080175435,2157251837900694017,6582863659817693225,364809230806476208,12683176552763199967,16078742589651748272,6688608202549015824,3110750579221247275,12487220971721793008,12775331726213091807,2159073459593941540,10486946129620678009,12513565972253237137,14492003469260198367,2537027916282676404,13044070618357903909,4774414513850416258,17678309819533090571,6149037866603427272,10489342986442109227,2161660346652896085,12877095216543772474,3697235564439226180,3040456552576131624,5416470578469266018,16107438458982990648,2305932211962405025,669268205231874]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_36 : List (List Nat) := [[w5,w109,w1,w3,w13,w30],[w151,w5,w1,w3,w13,w30,w44],[w151,w5,w1,w3,w13,w30],[w145,w5,w1,w3,w13,w30,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_36 : LevelN true s16_T 7 s16_d_7_36 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 284 [16222273794889318673,16223696629521318402,1256804467297885683,9358217796736090433,1234251355932024350,16078115076991617793,6206224951544252577,5959702676429613107,2316295109110609995,7320915585928421925,16078572095369634390,2459343800939735616,8739516936726902016,10530970883945023865,2748649107789860898,10644543119318945830,649556701214238105,3108082111617589261,768154352831283,12980537426639633368,15181634528744693508,2158546598457180172,5134180404299366522,177927]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_37 : List (List Nat) := [[w5,w1,w3,w13,w44,w56],[w5,w1,w47,w3,w13,w30],[w294,w5,w1,w3,w13,w30],[w5,w1,w3,w295,w13,w30,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_37 : LevelN true s16_T 7 s16_d_7_37 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 261 [9358631714804527584,12186164310938628232,622023425952541804,16189774218007542302,11664473130590150132,216236762893246316,2524306085438816768,144680345678127624,1007559329651426561,7684893714533113718,3461020741863211554,1054369687015523075,36741289955993118,8088502455970562307,2314991152928931952,2314885530315137536,1004655521776398816,437114212270071572,6993827395077738302,3135212889991938738,5814674148766671586,2801399658551651147,2478794176124690946,640369218]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_38 : List (List Nat) := [[w5,w1,w394,w3,w13,w30],[w5,w395,w1,w3,w13,w30],[w5,w1,w3,w301,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_38 : LevelN true s16_T 7 s16_d_7_38 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 170 [16384908067272361187,16097659807865592152,7522250971378901425,9322003912839423586,11398913357984043313,4688653004915692513,12759093437548028289,9469068211068645554,2157362992768037763,7356071103843474219,3688982812694369814,7351669179981869744,9684463784016901702,486]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_39 : List (List Nat) := [[w5,w1,w302,w3,w13,w30],[w157,w5,w16,w1,w3,w13,w30],[w157,w19,w5,w1,w3,w13,w30],[w5,w1,w396,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_39 : LevelN true s16_T 7 s16_d_7_39 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 250 [1215470742072602675,5958344899028848720,506377894891513131,12154035927123972,3892817827138502662,12816968567800008752,157630044371754498,12817332844108066870,12126868885721521669,12817069801520235904,1536109394601923429,2157314053735652176,2158168717847999819,3119680626233598571,15394804934003673899,2454749114581845432,1239071705039643361,171525262696055090,9386190408454910514,33422907171362]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_40 : List (List Nat) := [[w19,w5,w16,w3,w13,w30],[w19,w5,w1,w3,w13,w30],[w35,w5,w16,w1,w13,w30],[w35,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_40 : LevelN true s16_T 7 s16_d_7_40 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 158 [16162884966539167457,837874443712790809,5972110785215668705,1231085241856258321,2187342801306394136,16551203666953044961,16248425611570257413,833466441870171653,1247500403940196537,6890516243267650561,79340827805490702,16184271925865939216,694933]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_41 : List (List Nat) := [[w5,w16,w1,w3,w13,w14,w30],[w5,w16,w1,w3,w14,w30],[w5,w1,w3,w14,w30],[w305,w5,w16,w1,w3,w13,w30],[w305,w5,w16,w1,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_41 : LevelN true s16_T 7 s16_d_7_41 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 203 [814606248168132609,1160268527389159903,11581582178221300350,16158370174243748363,1230761558893669913,77027253469974810,2162056579604593246,1851506182360052199,2196097119550904080,16244777554410971296,1153215764527914497,12816975288266199520,16148287652768652824,10024433456760097697,1228252044616393073,1225789842506449153,1232365686775419297,480]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_42 : List (List Nat) := [[w305,w5,w1,w3,w30],[w5,w1,w3,w13,w30,w65],[w397,w5,w1,w3,w13,w30],[w5,w16,w1,w3,w12,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_42 : LevelN true s16_T 7 s16_d_7_42 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 197 [93169721624760804,4255923298873920286,17428960721506443425,720751961526293277,16073375734757983136,1878459664205552561,45047034484431009,12079831402288816138,1165890317576968100,135566572174538526,75330541620683166,17658632924570845456,10455583582244166429,1517730674690335035,11574409419279373589,6208996707131]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_43 : List (List Nat) := [[w5,w16,w1,w12,w13,w30],[w5,w16,w3,w12,w13,w30],[w5,w16,w1,w3,w13,w21,w30],[w154,w5,w16,w1,w3,w13,w30],[w5,w16,w1,w3,w13,w30,w247]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_43 : LevelN true s16_T 7 s16_d_7_43 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 229 [361696103412815329,6778091293863006945,4707059095917033,873135042195619329,6773714010551357441,1993583605757713211,10453136967382405610,2026040051528464145,810108191931833841,2157236331987685553,4331883099245449516,13024936860108981515,1203880918185455632,4690341889404375381,12759068675377585940,6202495397629350160,12761249780895667473,1736845437193362931,16235847557451963227,1203880826112069970,1]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_44 : List (List Nat) := [[w5,w16,w3,w13,w30,w247],[w63,w5,w16,w3,w13,w30],[w5,w16,w1,w3,w13,w31,w30],[w145,w5,w16,w1,w3,w13,w30],[w5,w16,w1,w3,w13,w30,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_44 : LevelN true s16_T 7 s16_d_7_44 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 247 [14230345428289804225,12257286693694307415,12090612882774563457,4269031626973366908,1261308618651810645,12699903154832531873,9575111381078962352,13405912760051204833,4902017578480406016,792634333449138352,792634333466767627,4264346696225390768,5867097332182162928,123532461937265429,43358159791157312,795448331607454640,49628322423857846,4663326829536041739,8176015814839810692,16193268037870203057,12685316385827523489,204638206867968]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_45 : List (List Nat) := [[w143,w5,w16,w1,w3,w13,w30],[w398,w5,w1,w3,w13,w30],[w19,w5,w1,w3,w12,w13,w30],[w19,w5,w1,w12,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_45 : LevelN true s16_T 7 s16_d_7_45 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 201 [5242717335379529733,13447935410027174474,2818676905541284016,12287027560386762170,12306871736187071128,2387511576630004491,2605093945618800675,2318831669594957352,16581780901179827502,1856009717141626369,13969912141491279185,16213434013083982362,1989342749106640129,12803928026441826783,1754399839243596213,1289595957009814942,10428530879848898897,11]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_46 : List (List Nat) := [[w35,w5,w3,w12,w13,w30],[w63,w5,w1,w3,w12,w13,w30],[w5,w1,w3,w12,w13,w31,w30],[w40,w5,w1,w3,w12,w13,w30],[w5,w1,w3,w12,w13,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_46 : LevelN true s16_T 7 s16_d_7_46 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 231 [16815883603417781984,1517742325728893265,10489229991336811281,1518023485955335525,9586768580571831793,4251873224235861337,12682148648257783244,1986543466156069811,8377180848818008245,10480289286509066011,13402743260702685764,74610523052514801,11574280736972159744,8399213352793977824,12704654664905517639,2144240775894600193,721057204812225051,9807463310114426395,10989267069676690203,761593808207680795,0]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_47 : List (List Nat) := [[w114,w5,w1,w3,w12,w13,w30],[w5,w1,w3,w13,w30,w156],[w76,w5,w1,w3,w12,w13,w30],[w76,w5,w1,w3,w13,w30],[w5,w1,w3,w12,w13,w30,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_47 : LevelN true s16_T 7 s16_d_7_47 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 282 [4403946146918633952,2158315053161168987,11529421882930495676,6455218098218466235,2968687534001992117,6133504195642598713,11653796429035050329,8739702625263098651,1193823360023624009,11066386318771622320,6683869172933698277,6437220926709504795,3185492795245376341,2158001338542216536,7862712839406395741,17700829947828192183,2158819222784030137,5964272597091460556,15122993247061925797,3126265854663248546,12253063890314511286,765811743247283130,9545163305773019163,8754186222130703419,11144890193622299575,9]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_48 : List (List Nat) := [[w19,w5,w110,w1,w3,w13,w30],[w19,w110,w1,w3,w13,w30],[w5,w110,w1,w3,w13,w30],[w110,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_48 : LevelN true s16_T 7 s16_d_7_48 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 232 [76895551800411361,1932571017106888913,12685243079549247883,4264347963158028040,12739871840483922399,17370402547844636421,1232229137357442333,1233935578917949919,2162257283517571551,2157417933627843039,279510020029722686,13308166592942245345,2459776335193436344,6855076913751333807,2489120758976946730,2464050853411103330,4789334602896519682,5859465696179790466,2417138373778518369,2159161419803663279,10027794395595403902,16275745281153110626,10024135218981625626,2157486033873018352,17428665704348430590,2225]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_49 : List (List Nat) := [[w19,w91,w5,w1,w3,w13,w30],[w19,w91,w1,w3,w13,w30],[w91,w1,w3,w13,w30],[w5,w16,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_49 : LevelN true s16_T 7 s16_d_7_49 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 174 [6044267334629986817,2144046703253852849,12948043220154167358,12805174194081832437,10511217708647176433,17929356855664041040,5409125179157832064,2170102875548414225,6399809365568762293,8006823863924421087,15860282656720549345,2157432861239664411,1519148912377662367,2161096575652533525,1230013478047178671,2166282109436433170,1734196022235750775,11581672750420844801,11]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_50 : List (List Nat) := [[w5,w1,w3,w12,w13,w30],[w19,w5,w1,w3,w13,w27,w30],[w19,w5,w1,w3,w316,w13,w30],[w19,w5,w1,w3,w13,w30,w51],[w5,w1,w3,w13,w30,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_50 : LevelN true s16_T 7 s16_d_7_50 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 285 [10521413697423808769,1360105783732228176,648993408800069913,10976564869097173019,17929140813313944661,1418934234702277917,17424178405329406782,17428667843549148429,1232579679383928349,18383113917379501835,1296225226557690203,12759103127262677835,6368335132962528784,49607850197057712,6573860566834285339,1017244870153157387,1878369509638790929,206915933038100959,1226392545292664336,13092445383717806497,1229680269782790325,9083181828831639615,16093364767000868346,2378708992095795585,12402343906668315359,1441960103457528481,6562173127675155889,13093656126195687336,9236311220073541109,16553265062687245749,5405128217925208496,1120155]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_51 : List (List Nat) := [[w112,w5,w1,w3,w13,w30],[w19,w35,w5,w1,w3,w13,w30],[w19,w35,w5,w1,w13,w30],[w19,w35,w5,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_51 : LevelN true s16_T 7 s16_d_7_51 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 180 [16227346988002124257,1563052609308267202,17343557051857615390,839324995252280074,2139736494948686603,10464975824678359041,4251591635615392161,1564350015510388827,1519143547123400960,17659072225368278293,648889010858617629,5767713772589307145,3310158442330460240,2157241818194768096,11617912588399038575,11587726730166577690,30]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_52 : List (List Nat) := [[w19,w5,w1,w3,w13,w21,w30],[w19,w154,w5,w1,w3,w13,w30],[w19,w5,w1,w3,w13,w30,w247],[w19,w5,w1,w318,w3,w13,w30],[w19,w5,w1,w3,w13,w31,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_52 : LevelN true s16_T 7 s16_d_7_52 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 271 [10453229744527635729,5484804565298671889,49629050426109425,815445173848854801,6573860249172750395,13969896757153423115,1230979253351174417,1441960107991044377,121790775669294428,798563293857536785,2158932016659893009,10464985758876111310,5841455713479038392,4277014128072438033,572484016332125451,10507424597041676331,5932827818620736,49639695937383945,1000325786310975648,8121145762117266187,1663922493943188343,10205355779558163467,12731688288449660171,1359817754641763088,13091964879939570433,1528901104]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_53 : List (List Nat) := [[w40,w19,w5,w1,w3,w13,w30],[w19,w145,w5,w1,w3,w13,w30],[w19,w5,w1,w3,w13,w30,w56],[w114,w19,w5,w1,w3,w13,w30],[w19,w5,w1,w3,w13,w30,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_53 : LevelN true s16_T 7 s16_d_7_53 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 299 [282235689480368,3098673220300725003,723848862078339840,8192401355578728459,2157254025431160599,1966261053586256110,1972627152922851191,17661713743249256890,12805161865855451437,7002523131905618193,7430362911951510299,1948652020675840400,1144440978698343135,12745661981489330971,13187348241290674622,6563181837023741365,121691404805637553,1274829953874043312,1034426817340678581,9308359912074621114,794240681199657004,17334106419755680688,18139104851462766365,2157224795789900795,13092064658426167484,3101679360325759157,826252976032975659,6583013807402039364,12732082377653793160,12685238322597015024,13405827068378980576,16550928422561385216,177]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_54 : List (List Nat) := [[w143,w19,w5,w1,w3,w13,w30],[w5,w399,w1,w3,w13,w30],[w35,w5,w1,w3,w13,w304],[w5,w1,w3,w13,w30,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_54 : LevelN true s16_T 7 s16_d_7_54 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 242 [5409631985779061012,17670740654022702139,12689766066486100269,17752659709408622005,12261942372848770845,9530662962186810521,4299137563009506139,6116551690513263163,2675737885565394978,2821263416312930337,7054077411694094372,12961456347666571294,5782587329880981507,11139056206836211344,5766103203835826266,12728582135116681221,6706668696391465811,11532040813913921701,12297255840952000522,5366684000971526879,122]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_55 : List (List Nat) := [[w5,w1,w3,w13,w304],[w400,w5,w1,w3,w13,w30],[w35,w5,w1,w401,w3,w13],[w35,w5,w3,w13,w30,w247],[w63,w35,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_55 : LevelN true s16_T 7 s16_d_7_55 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 236 [5766020417037665541,16094268256206783199,721614915213745426,2314903688061312938,290208415253594160,6436181541550710688,18014495131912723977,6188010759255220453,16790877404684441312,10777642402591612417,9909424778902086997,16543226793084426585,6520270844347373970,11898117254285727125,1160258636162974997,13047233056284447035,9609857931642384560,1247867706588353816,11161941]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_56 : List (List Nat) := [[w63,w35,w5,w3,w13,w30],[w35,w5,w1,w3,w13,w31,w30],[w35,w5,w1,w3,w13,w30,w317],[w5,w1,w402,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_56 : LevelN true s16_T 7 s16_d_7_56 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 231 [1919001923855426250,6510605346087874987,213258687751019176,7650457377461173,16087717619539407936,6746408815536637633,12290764541649794528,13142262281210466304,8414769522158549922,11567683527016884295,12764009608082651040,11581581507927674355,11550691332396301115,16222548159432862112,7053274883062374434,1445673154731254034,3333262005147932180,16465831087973872195,31727105]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_57 : List (List Nat) := [[w5,w1,w3,w101,w13,w30],[w403,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w83],[w5,w97,w1,w3,w21,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_57 : LevelN true s16_T 7 s16_d_7_57 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 238 [13731223592913646513,16438739931862539060,5424900162982452721,12759736858814402783,4697867887568425297,1005397903829711636,16095374360203697013,7074580119789733712,144961693946421983,424514911217980162,16437576789863172616,11619639986412920321,5420946247924311201,16077373272477136049,13021474287482784113,12919464086281173721,1811255471413375273,1746008225926025540,3310403946830660529,2512923027476028322,16488291736192429557,2184546359099802758,3615813124538623831,10533340215225840353,11177500165945775585,137248751616991967]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_58 : List (List Nat) := [[w5,w97,w1,w3,w13,w30,w56],[w114,w5,w97,w1,w3,w13,w30],[w63,w5,w1,w3,w13,w21,w30],[w145,w5,w1,w3,w21,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_58 : LevelN true s16_T 7 s16_d_7_58 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 222 [2160164174071050363,16938933156259933609,14616445836338508011,12777325608879366528,14897554773890436113,3312884442499298992,3665854730540587811,16073634068175183698,13478060181136585778,16088956405475283217,2160514901128299058,12734845136404200375,13527162774848506811,16112488288223099019,12326656835459928626,18161631985935653553,797441793445926289,795909738508390577,797678588457792223,1460315151054977083,4920238527409833796,3107046924011411755,4292973076443380510,10605406823263400057,536102347354847]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_59 : List (List Nat) := [[w5,w1,w404,w3,w13,w30],[w189,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w21,w30,w56],[w114,w5,w1,w3,w13,w21,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_59 : LevelN true s16_T 7 s16_d_7_59 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 271 [2194343872310555360,1407650034094816,8155583649386176999,1380436859191360,16081001559221534730,3653863764872080178,8154925959527862707,3665791233700623390,9358254484526149117,2194012444759798501,1968551057880208053,16669567005490276181,17384702720647213523,13869687938085495853,17001702081174462150,1807969712746466318,12689928448453246649,4818777848178146993,9130853360062229443,16999831763289386484,8194205975553695724,16139628376345222123,10827461738083734338,14684060110976901013,12701439774237915979,18132668540467542799,12744038179917218527,12748493983038234381,3310421770923879935,3759938075688434452,10290646997568044268]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_60 : List (List Nat) := [[w143,w5,w1,w3,w21,w30],[w158,w5,w1,w3,w13,w30],[w5,w1,w3,w331,w13,w30],[w5,w1,w405,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_60 : LevelN true s16_T 7 s16_d_7_60 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 254 [5495199978836202212,13199535494728533806,4941496879715917426,17058542999941387188,12838414018691972332,16108184358768882978,17594998882372947266,9734380541352817375,13050994892605380471,16092419057771041458,8457414148134231810,14685892325917113374,3106106239928581758,2194017328152351531,1250049686460505643,1232043545529381129,12705462808340198375,17560583347362493553,216454333989459245,1233425440098616066,8174315967170482512,577637729858326929,8569457235984394]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_61 : List (List Nat) := [[w5,w1,w3,w13,w30,w406],[w22,w154,w5,w1,w3,w30],[w22,w5,w1,w3,w13,w30,w56],[w114,w22,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_61 : LevelN true s16_T 7 s16_d_7_61 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 212 [3107046923742943633,8183481576136545070,1770223691772442391,11182705123113466001,8237892113065021499,3311322304364378190,4688593756154683874,1577700323832894766,11188399372362554206,122072234452516987,13338000644829146091,7848486255457932209,3314296067996799759,12902691511198280501,18119234806902763001,4293710412761092831,16074927743965311120,11173858582984365906,990428335606035611,1130494624398032304,13815311905305721851,5971662859538399163,10170613]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_62 : List (List Nat) := [[w5,w407,w1,w3,w13,w30],[w5,w1,w3,w262,w13,w30],[w5,w408,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_62 : LevelN true s16_T 7 s16_d_7_62 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 181 [4486115202678268996,153687615536763618,7071357388211897378,16149417770403094658,17415900294294478401,2977687703883822584,1948752820716917220,797338392197419189,13098407601539587655,13284515970785029617,15361211336901340656,16149961178554976267,16433758666930265669,576471781861491729,4922633452072730704,19221954837996548]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_63 : List (List Nat) := [[w5,w1,w3,w13,w30,w93],[w63,w154,w5,w1,w3,w13,w30],[w154,w5,w1,w3,w31,w30],[w154,w5,w1,w3,w13,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_63 : LevelN true s16_T 7 s16_d_7_63 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 236 [16431934804272567563,14054363016750038097,13065138113166510881,5119326925097055568,14253838200991407134,2017818597665735119,4920254372246409951,12802345147977089201,821441924762636570,9586898140545110283,3311184443255861585,8377454950175472646,3110592192302023396,12732206875267705611,12948050240005714099,1598211966571398064,3310682103342064351,1949705384839591734,5971768761546489883,16076455708501000398,3034857292040981330,16936989461841114620,10450090562067583711,3311781527786020753,7124540734640643158,24257407131632758]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_64 : List (List Nat) := [[w114,w154,w5,w1,w3,w13,w30],[w154,w5,w1,w3,w30,w317],[w409,w5,w1,w3,w13,w30],[w63,w5,w1,w3,w13,w247]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_64 : LevelN true s16_T 7 s16_d_7_64 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 201 [604290540341425216,12175871778904322059,8818856511108389141,986505346837429111,845078998080535984,16121685499995274171,16094944940969931858,3111507679589156194,8379022183995688772,12819318403297389323,8336360481773106096,3347810389303170929,9404098635409089247,8246726444596732434,16308064773967348290,7340900798418518634,16221550111539454238,16238174380133785169,10777308219203248466,2103563908501]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_65 : List (List Nat) := [[w5,w1,w3,w13,w31,w30,w247],[w40,w5,w1,w3,w13,w30,w247],[w5,w1,w410,w3,w13,w30,w247],[w5,w1,w410,w3,w13,w30],[w197,w5,w1,w3,w13,w30,w247]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_65 : LevelN true s16_T 7 s16_d_7_65 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 283 [12250547636832390459,13337927264303659835,691769966788741971,6727682158625927195,10644143259182675160,11030835359062113141,6460316404456073617,3099249924957251479,12293325099778951104,5814348635758529033,9334409587187865174,11065878257694506117,6531826647214627387,16166299049658454105,1188982050564087858,6508745151488524416,11565314694751314010,13051044694776119312,9825470468473413481,1565163270633529768,6582949398700164520,6031891485880935861,13618793264053]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_66 : List (List Nat) := [[w197,w5,w1,w3,w13,w30],[w63,w5,w71,w1,w3,w13,w30],[w5,w71,w1,w3,w13,w30],[w63,w94,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_66 : LevelN true s16_T 7 s16_d_7_66 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 240 [16078539922158252827,6571674543975412594,5886673679253091761,4879398912531579317,1958600036101503067,6219998102038887807,11913627519701375803,13574657548322321723,1602744792687188901,1923506601519550774,7674442068067819030,7383420638857687775,1923466298850991883,1234599922413467153,2887690441089212930,8584549476610351648,5836948251552678466,1324373196918579537,12766326919096309265,6517517180102317332,5843509406146956122,8277441367136851039,219]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_67 : List (List Nat) := [[w63,w5,w1,w3,w140,w13,w30],[w5,w1,w3,w140,w13,w30],[w63,w5,w1,w350,w3,w13,w30],[w5,w1,w350,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_67 : LevelN true s16_T 7 s16_d_7_67 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 259 [12326529913940810417,1774947553766021809,8277354023614027800,809289129143431884,1766188156769024779,16658245591047973803,2590404512415687091,12358404967495061983,9343299187298151468,12802354998152378412,11653657364374039578,12972669242750675995,5888636950562398065,1160288424311860268,12817703109608411563,1736164480127183642,12734510279826727338,12144621680801252272,2319371407431577082,1155196428958572592,1880845144762093825,18014539523734650897,2207292291134120165]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_68 : List (List Nat) := [[w63,w5,w1,w3,w13,w351,w30],[w63,w5,w1,w3,w353,w13,w30],[w63,w5,w1,w318,w3,w13,w30],[w63,w5,w1,w3,w13,w31,w30],[w63,w40,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_68 : LevelN true s16_T 7 s16_d_7_68 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 282 [16261120227350878897,1588474597991977139,16072146532641018283,3311415520498787202,10286424872851729496,12802355713532435121,6968855459066351984,795909752138859441,9304373620563970875,12261894596120511755,5339606159066837313,1609572411022289412,4296628359999956245,12734641162354031272,12685245054731366048,12773347050749427889,3310340002276641552,6968846229157120920,797331795127351819,16193432297226297099,795832804787139504,3310340002277609656,3098489149545558472,11580011658833038091,837864191679620619,9273120002551101451,837863843836960952,658346]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_69 : List (List Nat) := [[w63,w145,w5,w1,w3,w13,w30],[w63,w5,w1,w3,w13,w56],[w5,w1,w3,w411,w13,w30],[w5,w1,w3,w359,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_69 : LevelN true s16_T 7 s16_d_7_69 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 271 [1419170641658687809,12803920842277471291,10683584463724475393,16092407070564170585,1420068942683771026,17561852432191893681,13450451341313500957,3312041089059195808,7748596484375228567,16115776617670192624,3312034149676286594,16115767573780392808,13668409436150934802,5899651718102024102,10583367323152227833,13673455850857508340,7124531277959969446,12275241741042296496,18052822673644028639,16285828411876665645,1306626761980800577,3635023314958804050,9386684922432717284,4470104456868028962,22608038371860533,8095600372229342608,4920344080519884889,17679308339640836256,4920907030480918829]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_70 : List (List Nat) := [[w412,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w355],[w5,w1,w318,w3,w31,w30],[w5,w1,w318,w3,w30,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_70 : LevelN true s16_T 7 s16_d_7_70 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 218 [8147385427545891089,1230522291902824721,338302264547541272,5345231995807862859,16162016849840611358,237283727494553154,2207296026675524786,16454493162848158431,5235162605361864705,2180270278498863214,3311344056863416384,4908538657893532809,8205644607562675271,12818454188248496670,16666743927132277826,14602011691017172033,9530888346279550628,4920796645662443332]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_71 : List (List Nat) := [[w5,w166,w1,w3,w13,w30],[w179,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w31,w30,w56],[w114,w5,w1,w3,w13,w31,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_71 : LevelN true s16_T 7 s16_d_7_71 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 231 [2173851808922935569,1244085441773073079,16075620989373899009,16279419674365598866,16650121607854823283,8772610614283336113,10914245765468207390,10461427013297717424,5816411399809527992,801167836806428057,10426932172565711705,16117009199336911029,13169061507472683170,12689739329985775550,17415909672524066302,800246244461644333,63526071237806602,13295108903520181056,1979477732842512817,793676835802323783,16148513944230130688,13816642193935171507,52648671188758015,2326266016]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_72 : List (List Nat) := [[w174,w5,w1,w3,w13,w30],[w5,w1,w413,w3,w13,w30],[w5,w414,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_72 : LevelN true s16_T 7 s16_d_7_72 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 185 [11736154894760063787,9949512924180855827,8611700006812628028,11665081591267713719,16081925602309886431,12258369901720085346,10379458442105627359,2193780922508128432,16645316935989789957,4616389265466298547,3310345390745904919,2196078779299236186,8205626772697454395,4688620912947243806,7651036879417078033,16667284632775000337,511314433]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_73 : List (List Nat) := [[w5,w1,w3,w13,w30,w357],[w40,w145,w5,w1,w3,w30],[w143,w40,w5,w1,w3,w30],[w5,w180,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_73 : LevelN true s16_T 7 s16_d_7_73 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 220 [12682895107096227883,12250357420159840258,11649361077990989424,4656733010328396197,16683434757321277578,13218116014612367170,4934225686211884915,8377223204256629834,4284941117681870820,12406158545962420087,12442367888976686123,4920935392253488298,153687683059819186,7080793438876328994,3608036557763797538,2612972009800495730,2189281711515640360,8122139108]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_74 : List (List Nat) := [[w180,w1,w3,w13,w30],[w181,w1,w3,w13,w30],[w5,w1,w182,w3,w13,w30],[w5,w103,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_74 : LevelN true s16_T 7 s16_d_7_74 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 180 [2157756523116540491,221484776230642696,136356496609599972,2161133115371135711,17725356991195247964,17916128545860815149,10616560273609038381,4908450684083524498,10754113573219555668,681584052160094037,12262727125236454116,3313421031702652041,16226787289798811594,2180060937554425011,13022899252907573727,2167390375027097113,1418941819222327620,17992412748317791358,8525332426512941]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_75 : List (List Nat) := [[w5,w1,w3,w13,w30,w69],[w145,w5,w1,w3,w13,w30,w56],[w114,w145,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w56,w248],[w358,w5,w1,w3,w13,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_75 : LevelN true s16_T 7 s16_d_7_75 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 283 [5448217233254464331,5457601072461717066,2432870891678282938,9452479793215697850,1280072041008702532,11665540954658305339,18125508188604070564,4937146437653874855,8870692287143850420,16076648001320821471,3312990712482610594,5123821511678565147,12683123770593408027,11585847450209884930,721051555287175903,8194096394543176458,12889030751829078016,842982486915366914,16121701589948408543,17293975023262613154,16193549779486077229,17726203457854169250,266521213532784941,1080969876006972912,6921663194752293793,16076578651530590192,12805535200992933298,3459241367631348158,13427814318459585307,1953237766470914481,43]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_76 : List (List Nat) := [[w136,w5,w1,w3,w13,w30],[w5,w274,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w56,w156],[w112,w5,w1,w3,w13,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_76 : LevelN true s16_T 7 s16_d_7_76 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 215 [9404134025369620962,9386665398367306290,207947275002061410,2162399495103312610,16593000415012926175,4472938719433088513,12502519279082795498,1689378731824767262,1878424432314237982,810261663869639278,13410342392177750202,11786729060345846535,13410342711371872795,912290729264787937,15122836455173069595,8876014439826044338,12806578774967038384,17704125956344623809,6618635540933341229,12784412139207111098,6564941330936109841,481245476731406]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_77 : List (List Nat) := [[w415,w5,w1,w3,w13,w30],[w114,w5,w1,w3,w13,w56],[w5,w1,w3,w13,w30,w56,w339],[w290,w5,w1,w3,w13,w30,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_77 : LevelN true s16_T 7 s16_d_7_77 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 202 [10975436502278415673,11914436193012715864,6426172217025928799,6437102482791523733,764083523595901525,2198284970163888014,17528818041866956768,728206161892824365,14895315035351451678,12689744870946581414,1948766909963316734,12889050464207632907,11653835060223730107,17418264890240513819,16069320332541635117,17419275606651767986,15110068999772957485,1953184747678835125,5453755654397096135,3312973962853096219,2169504536842705529,486678751560116]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_78 : List (List Nat) := [[w5,w185,w1,w3,w13,w30],[w114,w5,w1,w219,w3,w13,w30],[w5,w1,w219,w3,w13,w30],[w114,w5,w117,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_78 : LevelN true s16_T 7 s16_d_7_78 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 211 [2675737560300520930,2821263446377703457,3665681642051217444,9079791856446462419,3311747452020589030,723111151646277900,624440338609790846,624465154016000091,257271772339329536,6430582837049105922,10575957539736099072,5294396193539185024,11569812350722988421,5819459057355045280,411428455225094416,11181863586835066891,3315989489694667488,6596576909423303432,13281923941148919899,1532690661]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_79 : List (List Nat) := [[w5,w117,w1,w3,w13,w30],[w114,w5,w1,w3,w13,w340,w30],[w114,w5,w1,w3,w193,w13,w30],[w5,w416,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_79 : LevelN true s16_T 7 s16_d_7_79 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 206 [16226805204370137361,12685244453938611443,1231753280382439909,16249288013473124631,1250644003261452546,16094557934351026945,126909128263449010,721907499282980875,18116905954428582718,11664464322263965691,3310307219213953536,2165022234927693868,11253924559729671690,11808579560562417595,16226787292151982080,3107046923742941875,16213259564713500958,9300286728895469697,2193553929274881249,2094260923803]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_80 : List (List Nat) := [[w417,w5,w1,w3,w13,w30],[w5,w1,w418,w3,w13,w30],[w223,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_80 : LevelN true s16_T 7 s16_d_7_80 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 196 [12724770323196676921,8679685575902244336,5816411327995351416,801167836806428057,11511400280657203385,16149474849201701351,16149472720247070770,8208406753865388050,289365091352605726,3580897166090059384,2431313637634400043,13108903128935377707,9833400772312883025,9962441885248432007,13198690528626683435,16690817106939944562,16692499504627592690,8569300943969187]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_81 : List (List Nat) := [[w5,w419,w1,w3,w13,w30],[w5,w1,w172,w3,w13,w30],[w5,w104,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_81 : LevelN true s16_T 7 s16_d_7_81 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 195 [4909737361827308612,2315172511960162786,9525750140577652770,16581763310541763202,3844267714124193345,4748234650498185513,6045128204708320580,949684859140228441,8464943776941769737,2183065831968203913,5457224426903904529,1102053156941873823,9295730052012029107,9300339506645177361,4688593632475822865,136404523266579230]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_82 : List (List Nat) := [[w5,w1,w3,w239,w13,w30],[w5,w1,w420,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_82 : LevelN true s16_T 7 s16_d_7_82 := levelStep_fast (nl := 616) (nx := s16_x_6) (decHints s16_P 128 [11651292440988171083,4764014502983349067,12271004187621449502,1968549319740627739,13421936639568270257,11948536090394404307,12124996711039114077,3315182046497501624,3315181618255299075,16437753691613758721,16465283866161243265,129922801667]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_7 : List (List Nat) := ((((((s16_d_7_0 ++ s16_d_7_1) ++ (s16_d_7_2 ++ (s16_d_7_3 ++ s16_d_7_4))) ++ ((s16_d_7_5 ++ s16_d_7_6) ++ (s16_d_7_7 ++ (s16_d_7_8 ++ s16_d_7_9)))) ++ (((s16_d_7_10 ++ s16_d_7_11) ++ (s16_d_7_12 ++ (s16_d_7_13 ++ s16_d_7_14))) ++ ((s16_d_7_15 ++ s16_d_7_16) ++ (s16_d_7_17 ++ (s16_d_7_18 ++ s16_d_7_19))))) ++ ((((s16_d_7_20 ++ s16_d_7_21) ++ (s16_d_7_22 ++ (s16_d_7_23 ++ s16_d_7_24))) ++ ((s16_d_7_25 ++ s16_d_7_26) ++ (s16_d_7_27 ++ (s16_d_7_28 ++ s16_d_7_29)))) ++ (((s16_d_7_30 ++ s16_d_7_31) ++ (s16_d_7_32 ++ (s16_d_7_33 ++ s16_d_7_34))) ++ ((s16_d_7_35 ++ (s16_d_7_36 ++ s16_d_7_37)) ++ (s16_d_7_38 ++ (s16_d_7_39 ++ s16_d_7_40)))))) ++ (((((s16_d_7_41 ++ s16_d_7_42) ++ (s16_d_7_43 ++ (s16_d_7_44 ++ s16_d_7_45))) ++ ((s16_d_7_46 ++ s16_d_7_47) ++ (s16_d_7_48 ++ (s16_d_7_49 ++ s16_d_7_50)))) ++ (((s16_d_7_51 ++ s16_d_7_52) ++ (s16_d_7_53 ++ (s16_d_7_54 ++ s16_d_7_55))) ++ ((s16_d_7_56 ++ (s16_d_7_57 ++ s16_d_7_58)) ++ (s16_d_7_59 ++ (s16_d_7_60 ++ s16_d_7_61))))) ++ ((((s16_d_7_62 ++ s16_d_7_63) ++ (s16_d_7_64 ++ (s16_d_7_65 ++ s16_d_7_66))) ++ ((s16_d_7_67 ++ s16_d_7_68) ++ (s16_d_7_69 ++ (s16_d_7_70 ++ s16_d_7_71)))) ++ (((s16_d_7_72 ++ s16_d_7_73) ++ (s16_d_7_74 ++ (s16_d_7_75 ++ s16_d_7_76))) ++ ((s16_d_7_77 ++ (s16_d_7_78 ++ s16_d_7_79)) ++ (s16_d_7_80 ++ (s16_d_7_81 ++ s16_d_7_82)))))))
set_option maxRecDepth 16384 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_0 s16_l_7_1) (LevelN_append s16_l_7_2 (LevelN_append s16_l_7_3 s16_l_7_4))) (LevelN_append (LevelN_append s16_l_7_5 s16_l_7_6) (LevelN_append s16_l_7_7 (LevelN_append s16_l_7_8 s16_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_10 s16_l_7_11) (LevelN_append s16_l_7_12 (LevelN_append s16_l_7_13 s16_l_7_14))) (LevelN_append (LevelN_append s16_l_7_15 s16_l_7_16) (LevelN_append s16_l_7_17 (LevelN_append s16_l_7_18 s16_l_7_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_20 s16_l_7_21) (LevelN_append s16_l_7_22 (LevelN_append s16_l_7_23 s16_l_7_24))) (LevelN_append (LevelN_append s16_l_7_25 s16_l_7_26) (LevelN_append s16_l_7_27 (LevelN_append s16_l_7_28 s16_l_7_29)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_30 s16_l_7_31) (LevelN_append s16_l_7_32 (LevelN_append s16_l_7_33 s16_l_7_34))) (LevelN_append (LevelN_append s16_l_7_35 (LevelN_append s16_l_7_36 s16_l_7_37)) (LevelN_append s16_l_7_38 (LevelN_append s16_l_7_39 s16_l_7_40)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_41 s16_l_7_42) (LevelN_append s16_l_7_43 (LevelN_append s16_l_7_44 s16_l_7_45))) (LevelN_append (LevelN_append s16_l_7_46 s16_l_7_47) (LevelN_append s16_l_7_48 (LevelN_append s16_l_7_49 s16_l_7_50)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_51 s16_l_7_52) (LevelN_append s16_l_7_53 (LevelN_append s16_l_7_54 s16_l_7_55))) (LevelN_append (LevelN_append s16_l_7_56 (LevelN_append s16_l_7_57 s16_l_7_58)) (LevelN_append s16_l_7_59 (LevelN_append s16_l_7_60 s16_l_7_61))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_62 s16_l_7_63) (LevelN_append s16_l_7_64 (LevelN_append s16_l_7_65 s16_l_7_66))) (LevelN_append (LevelN_append s16_l_7_67 s16_l_7_68) (LevelN_append s16_l_7_69 (LevelN_append s16_l_7_70 s16_l_7_71)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_72 s16_l_7_73) (LevelN_append s16_l_7_74 (LevelN_append s16_l_7_75 s16_l_7_76))) (LevelN_append (LevelN_append s16_l_7_77 (LevelN_append s16_l_7_78 s16_l_7_79)) (LevelN_append s16_l_7_80 (LevelN_append s16_l_7_81 s16_l_7_82)))))))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 339 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := [[w7,w5,w1,w3,w13,w30],[w5,w1,w2,w3,w13,w30],[w23,w5,w1,w3,w13,w30],[w8,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelN true s16_T 8 s16_d_8_0 := levelStep_fast (nl := 339) (nx := s16_x_7) (decHints s16_P 271 [3580629096628163379,17546379502877262067,16362480210572161488,16335986403648541978,16335135583125840113,4679909556150661937,3616424736652736015,5779018082988519986,7646925605526243135,12822353901612335344,10660784651427229499,15129493245576492791,13141752134565539970,17434334962297037746,9458460212289860403,16373667553743153907,6265407727521219570,8021145318394811381,957857417526127446,17380257855553281579,4713843924145991923,10011918645770678645,3617427560913318278,1517736242319602226,11164428905811940629,26121254496]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := [[w20,w5,w1,w3,w13,w30],[w5,w1,w3,w34,w13,w30],[w4,w5,w1,w3,w13,w30],[w36,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelN true s16_T 8 s16_d_8_1 := levelStep_fast (nl := 339) (nx := s16_x_7) (decHints s16_P 274 [8012878948938216419,10877099321878590264,3330727705604665903,3689278102266851919,17700601544594093315,16337381604901717300,11597388224224440881,158244128215238386,2246363531588336239,3164619245526003489,3947983370593783595,17727627242957353011,17794432697644819686,3893347268565863926,17524826522689449790,861176278407131927,17655767674978009907,5185069191166865463,12758423205781187333,3455371523916767714,16937465557831283958,2015355395596624691,1005477055212609394,9680472332521865788,11597388255564144419,3619754095594864435,9797632676993394674,18050261826430272752,6962579377429874359,105640630]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_2 : List (List Nat) := [[w123,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w276,w30],[w29,w5,w1,w3,w13,w30],[w292,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_2 : LevelN true s16_T 8 s16_d_8_2 := levelStep_fast (nl := 339) (nx := s16_x_7) (decHints s16_P 262 [17524514347288359907,16084663466156307307,5710059094265771728,12818470835760083770,4918691955110931778,4912095055868051309,3687307017219879476,3451991673107530548,14191660032852456458,13544372969672800246,3701968721893257959,4070338683079182147,3692317496215396158,17546995229858676415,4891819551819510779,8326950278243611107,17615676374013957239,5148877905980259672,12989554797496792015,9526013386637919298,3617008642005680820,156276676328895555,7390190805162217275,33286048907748]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_3 : List (List Nat) := [[w5,w1,w3,w13,w30,w44],[w157,w5,w1,w3,w13,w30],[w5,w16,w1,w3,w13,w30],[w5,w1,w3,w12,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_3 : LevelN true s16_T 8 s16_d_8_3 := levelStep_fast (nl := 339) (nx := s16_x_7) (decHints s16_P 279 [3617220778609700643,16739020214358992882,17338592439790921777,17856524644109724536,11310948291082056332,614909542459703984,16070390687046173151,3117179512893113089,3691420294738098311,3690420477801923039,3711955873387723471,9811987029051716927,5959866447600060472,222338972894790955,96528459027909583,98808715415203614,4738619271479771633,18270947338409802639,6998024829322261557,2292311310207740145,1197710725298979871,788444331126886879,6893333179623474271,6354397032808589813,6809253105370210131,18361137141064201531,14048384156190978044,2440760530115477039,2158268891338190680,3415402814885715858,9422752233247978191,9651809928735585781,3039497936699]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_4 : List (List Nat) := [[w19,w5,w1,w3,w13,w30],[w35,w5,w1,w3,w13,w30],[w5,w97,w1,w3,w13,w30],[w5,w1,w3,w13,w21,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_4 : LevelN true s16_T 8 s16_d_8_4 := levelStep_fast (nl := 339) (nx := s16_x_7) (decHints s16_P 290 [4836292739135217457,2158177626812781297,2293168053367730547,11489098479016442358,17425304352232276296,4823869734759455491,18027826812766649199,13488174291304140584,16112179758438293269,17417092828950294593,14263532600348225811,13094954325039756095,16069694201505233397,8790515556389162305,8103018101859111408,16137556335622882363,6377750043442479185,2233873721050980432,10804207934678904661,16857907849912890683,721614313649889183,2158404700642336682,12622202943618233477,17488665864558670526,5899508903555443576,17618438303241946137,17598681622029382941,4877744829646554397,12530454512065817886,8392249776509178340,10316430309493798771,5148957006435606367,5149661617993411630,16081915984561070559,14150836927699272289,9760815378999834494,581533824887]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_5 : List (List Nat) := [[w22,w5,w1,w3,w13,w30],[w154,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w247],[w63,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_5 : LevelN true s16_T 8 s16_d_8_5 := levelStep_fast (nl := 339) (nx := s16_x_7) (decHints s16_P 269 [17830107250129286961,1690967648364492317,3110606867435478904,2173909822288814769,11969992177653322673,16082623062414015252,5136147635066764129,4932641452512632643,16498407219883548148,17502540954557346945,18185059558514750788,11969990447220084895,8205352162685837252,5124519621432198210,17502470591899190524,2198801119669908820,16097868332065223989,3827484724400094481,12891789168309679419,2198804941819551219,17687313278398263775,12819732863099461593,3591049537596519747,16107953060906430943,1737824921780236417,16084638986841260511,2159220213574538369,1616688850080334952,9203093193242833743,16073884082539310077,2278797159952154385,6883894356510462431,16107157016163616909,5659760153781270913]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_6 : List (List Nat) := [[w5,w1,w318,w3,w13,w30],[w5,w1,w3,w13,w31,w30],[w40,w5,w1,w3,w13,w30],[w145,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_6 : LevelN true s16_T 8 s16_d_8_6 := levelStep_fast (nl := 339) (nx := s16_x_7) (decHints s16_P 266 [3803322819996201003,4900673043770236996,12701532064451141108,2158273285531639283,17878714934451522168,721389618141103172,5035785537925805130,16336587158477829931,5899473589800748530,10511245888708900678,9736208258479107698,8593028477158457823,15389326906829951716,2159325970005522293,8607354647418996585,4920342981870326239,3136607165003301351,193702369868776112,18034510829321330160,17615623962302060317,2158481281296673053,10511341185795311545,2158425889437851213,2181787354727204089,12948614481942011720,940674792618132722,13631258020411929060,16088048863192097247,4877591067555545185,17483501232521862958,8132573725]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_7 : List (List Nat) := [[w5,w1,w3,w13,w30,w56],[w114,w5,w1,w3,w13,w30],[w5,w1,w3,w13,w30,w317],[w143,w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_7 : LevelN true s16_T 8 s16_d_8_7 := levelStep_fast (nl := 339) (nx := s16_x_7) (decHints s16_P 245 [5979261872071900687,3598885214668957263,17627615858996645768,18044267817492144118,2160973417266929509,17431242959648579382,9952383026172835869,11664217754941912927,2198497550021025706,8980704642728698335,838196782928077279,10305086415618301699,18275326576859684350,16087007963878726429,2159551552072741809,10084369128099150010,765597574794063088,18186062262542684639,16070411232337217309,3120585119170593697,8590368368521032798,13398263726716663607,9615712177449554399,7718592411862955806,6877533499609914868,5657680604332764798,4918850301326213956,4921222590313968095,2201611365335740895,572715056215305092,17431256914582617899,2158424597255371561,13339083633408099414,2290372228]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := (((s16_d_8_0 ++ s16_d_8_1) ++ (s16_d_8_2 ++ s16_d_8_3)) ++ ((s16_d_8_4 ++ s16_d_8_5) ++ (s16_d_8_6 ++ s16_d_8_7)))
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := (LevelN_append (LevelN_append (LevelN_append s16_l_8_0 s16_l_8_1) (LevelN_append s16_l_8_2 s16_l_8_3)) (LevelN_append (LevelN_append s16_l_8_4 s16_l_8_5) (LevelN_append s16_l_8_6 s16_l_8_7)))
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 32 = s16_d_8.length := rfl
def s16_d_9 : List (List Nat) := [[w5,w1,w3,w13,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 32) (nx := s16_x_8) (decHints s16_P 40 [17658562444956595215,7998948326352633824,17874657313751061489,4576767383245582097,18311509777449498361,9488850187553021766,2183119864]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def stop_T : Nat := 3616389330247810798
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,11,27),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,8,[4,5,2,3,1],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,10,[5,3,1,2,0],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,8,[4,5,2,3,1],false),(18446462603027742720,10,[5,3,1,2,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[1,2,11,12,19,22,23,25,26,32,37,38,42,44,50,51],[0,8,27,36,40,54,55,58])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,2048,4096,524288,4194304,8388608,33554432,67108864,4294967296,137438953472,274877906944,4398046511104,17592186044416,1125899906842624,2251799813685248]
def stop_QM : List Nat := [1,256,134217728,68719476736,1099511627776,18014398509481984,36028797018963968,288230376151711744]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 255 16 8 256 (ofL [72340172838076673,4521260802379792,1]) (ofL [1152921504606846975,1152921504606846975,255]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0]]
def stop_d_10 : List (List Nat) := [[w5,w1,w3,w13,w30,w421]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 21 [72340172838076673,436076801]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3616389330247810798
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 36) (p2 := 37) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127637__k13

theorem PEqualNP.Outside.V_meta_127637__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616389330247810798 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616389330247810798 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127637__k13.upper, PEqualNP.Outside.V_meta_127637__k13.lower⟩
