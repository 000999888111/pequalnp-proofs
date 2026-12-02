import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130089__k13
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
def full : Nat := 0xffffffffffffffff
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
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
  | 0 => 0x2222222222222222 | 1 => 0xc0c0c0c0c0c0c0c | 2 => 0xf000f000f000f0
  | 3 => 0xff000000ff00 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 0x4444444444444444 | 1 => 0x3030303030303030 | 2 => 0xf000f000f000f00
  | 3 => 0xff000000ff0000 | _ => 0xffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999 | 1 => 0xc3c3c3c3c3c3c3c3 | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff | _ => 0xffff00000000ffff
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
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
def SignedPair (w : Sig) (flip : Bool) (p n : Row) : Prop :=
  if flip then bit p w = false ∧ bit n w = true else bit p w = true ∧ bit n w = false
def HasSignedCover (T : Sig) (S : Finset Sig) : Prop :=
  ∃ sign : Sig → Bool, ∀ p n, bit p T = true → bit n T = false →
    ∃ w ∈ S, SignedPair w (sign w) p n
theorem signedGatePair {u d} (hd : allowed u d) (a b : Sig) (flip : Bool) (p n : Row)
    (h : SignedPair (bin d a b) flip p n) :
    SignedPair a (flip ^^ (d == 3)) p n ∨ SignedPair b (flip ^^ (d == 2)) p n := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases flip <;> cases hpa : bit p a <;> cases hpb : bit p b <;>
    cases hna : bit n a <;> cases hnb : bit n b <;>
    simp_all [SignedPair, bit_bin]
theorem signedTight {u T k S} (run : Live u T k S) (tight : S.card = k + 1) :
    HasSignedCover T S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact ⟨fun _ => false, fun p n hp hn => ⟨T, Finset.mem_singleton_self _, hp, hn⟩⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfr, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨sg, covers⟩ := ih tail eq
    let fa := sg (bin d a b) ^^ (d == 3)
    let fb := sg (bin d a b) ^^ (d == 2)
    let s' := fun v : Sig => if v = a then fa else if v = b then fb else sg v
    refine ⟨s', ?_⟩
    intro p n hp hn
    obtain ⟨v, hv, cut⟩ := covers p n hp hn
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rcases signedGatePair hd a b (sg (bin d a b)) p n cut with ca | cb
      · exact ⟨a, Finset.mem_insert_self _ _, by simpa [s', fa] using ca⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by simpa [s', fb, Ne.symm hab] using cb⟩
    · have nva : v ≠ a := fun e => ha (e ▸ hu)
      have nvb : v ≠ b := fun e => hb (e ▸ hu)
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [s', nva, nvb] using cut⟩
def signedPairBits (w : Nat) (flip : Bool) (pair : Nat × Nat) : Bool :=
  if flip then !(w.testBit pair.1) && w.testBit pair.2
  else w.testBit pair.1 && !(w.testBit pair.2)
def blockedSigns : List Nat → List (Nat × Nat) → Bool
  | [], ps => !ps.isEmpty
  | w :: ws, ps =>
    if ps.isEmpty then false else
    let a := ps.filter fun q => !(signedPairBits w false q)
    let b := ps.filter fun q => !(signedPairBits w true q)
    if ps.all (fun q => !(signedPairBits w false q)) then blockedSigns ws b
    else if ps.all (fun q => !(signedPairBits w true q)) then blockedSigns ws a
    else blockedSigns ws a && blockedSigns ws b
theorem blockedSigns_sound (sign : Sig → Bool) {ws : List Nat} {pairs : List (Nat × Nat)}
    (h : blockedSigns ws pairs = true) :
    ∃ q ∈ pairs, ∀ w ∈ ws, signedPairBits w (sign (W w)) q = false := by
  induction ws generalizing pairs with
  | nil =>
    cases pairs with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons q qs => exact ⟨q, List.mem_cons_self .., fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    have extend (b : Bool) (hp : blockedSigns ws (pairs.filter fun q => !(signedPairBits w b q)) = true)
        (ok : ∀ q ∈ pairs, signedPairBits w b q = false → signedPairBits w (sign (W w)) q = false) :
        ∃ q ∈ pairs, ∀ v ∈ w :: ws, signedPairBits v (sign (W v)) q = false := by
      obtain ⟨q,hq,tail⟩ := ih hp
      obtain ⟨hm,miss⟩ := List.mem_filter.mp hq
      refine ⟨q, hm, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ok _ hm (by simpa using miss)
      · exact tail _ hv
    simp only [blockedSigns] at h
    split at h
    · exact False.elim (Bool.noConfusion h)
    · split at h
      next ha =>
        apply extend true h
        intro q hq hq'
        cases he : sign (W w)
        · simpa using (List.all_eq_true.mp ha q hq)
        · exact hq'
      next =>
        split at h
        next hb =>
          apply extend false h
          intro q hq hq'
          cases he : sign (W w)
          · exact hq'
          · simpa using (List.all_eq_true.mp hb q hq)
        next =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨ha,hb⟩ := h
          cases he : sign (W w)
          · exact extend false ha (fun _ _ miss => by simpa [he] using miss)
          · exact extend true hb (fun _ _ miss => by simpa [he] using miss)
def signedHint (T k : Nat) (ws : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  Nat.beq ws.length (k + 1) &&
  pairs.all (fun q => decide (q.1 < 64) && decide (q.2 < 64) && T.testBit q.1 && !(T.testBit q.2)) &&
  blockedSigns ws pairs
theorem signedHint_sound {T k : Nat} {ws : List Nat} {pairs : List (Nat × Nat)}
    (nd : (ws.map W).Nodup) (ok : signedHint T k ws pairs = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  simp only [signedHint, Bool.and_eq_true] at ok
  have len := Nat.eq_of_beq_eq_true ok.1.1
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, len]
  obtain ⟨sign, cover⟩ := signedTight run tight
  obtain ⟨⟨a, b⟩, member, missing⟩ := blockedSigns_sound sign ok.2
  have valid := List.all_eq_true.mp ok.1.2 (a,b) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
  let p : Row := ⟨a, valid.1.1.1⟩
  let n : Row := ⟨b, valid.1.1.2⟩
  have hp : bit p (W T) = true := (bit_W p T).trans valid.1.2
  have hn : bit n (W T) = false := (bit_W n T).trans valid.2
  obtain ⟨w, hw, cut⟩ := cover p n hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have miss := missing v hv
  cases eq : sign (W v) <;>
    simp [SignedPair, signedPairBits, eq, bit_W, p, n] at cut miss <;>
    simp [cut.1, cut.2] at miss
abbrev SignedD := Nat × List (Nat × Nat)
abbrev SignedM := SignedD
def mkSignedM (q : SignedD) : SignedM := q
def signedCfgOK (T : Nat) (q : SignedD) := Nat.beq q.1 T
abbrev Tabs := List CutV × List SignedD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List SignedD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if u then
      match get16 kwms (Nat.sub i n0) with
      | some q => signedHint q.1 k (kidRaw rest a b z ka kb) q.2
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
def suffEx : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, kw) :: ws => match suffEx ws with
    | [] => [(kw, 0)]
    | (so, sd) :: sfs => (Nat.lor kw so, Nat.lor sd (Nat.land kw so)) :: (so, sd) :: sfs
def hasTwoPair1 (only uw kw : Nat) : Bool :=
  let own := Nat.land only kw
  let yes := Nat.land own uw
  !(Nat.beq yes 0) && !(Nat.beq own yes)
def hasTwoPairWI (only : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (_, uw, _, kw) :: ws =>
    let own := Nat.land only kw
    let yes := Nat.land own uw
    if !(Nat.beq yes 0) && !(Nat.beq own yes) then true
    else hasTwoPairWI only ws
def fastAuto (u : Bool) (k rlen o d uz kz ua kaM ub kbM : Nat) (ja jb : Bool)
    (prefWI bsWI : List (Nat × Nat × Nat × Nat)) : Bool :=
  if !u || !(Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))) then false else
  let only := Nat.xor o d
  hasTwoPair1 only uz kz ||
  (ja && hasTwoPair1 only ua kaM) ||
  (jb && hasTwoPair1 only ub kbM) ||
  hasTwoPairWI only prefWI ||
  hasTwoPairWI only bsWI
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat))
    (a b z uz kz ua kaM ub kbM : Nat) (ka kb : Bool) (o d : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq o allM) then some hs
  else if fastAuto u k rlen o d uz kz ua kaM ub kbM ka kb prefWI bsWI then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a ua kaM b ub kbM z uz kz oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  let o0 := Nat.lor oR kz
  let d0 := Nat.lor dR (Nat.land oR kz)
  let oA := Nat.lor o0 kaM
  let dA := Nat.lor d0 (Nat.land o0 kaM)
  let oAB := Nat.lor oA kbM
  let dAB := Nat.lor dA (Nat.land oA kbM)
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM true true oAB dAB hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM true false oA dA hs1 with
  | none => none
  | some hs2 =>
  let oB := Nat.lor o0 kbM
  let dB := Nat.lor d0 (Nat.land o0 kbM)
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM false true oB dB hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM false false o0 d0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else
        let uz0 := Nat.land ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else
        let uz1 := Nat.lor ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else
        let uz2 := Nat.sub ua (Nat.land ua ub)
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z2 uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else
      let uz3 := Nat.sub ub (Nat.land ub ua)
      chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z3 uz3 (Nat.xor uz3 (Nat.sub vb (Nat.land vb va))) oR dR prefWs bsWs prefWI bsWI hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 0 (Nat.land (Nat.lor ua ub) (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefO, prefD, hs =>
    let sf := match sfs with | x :: _ => x | [] => (0, 0)
    let oR := Nat.lor prefO sf.1
    let dR := Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) ((b, ub, vb, kbM) :: prefWI) bs bsWs sfs (Nat.lor prefO kbM) (Nat.lor prefD (Nat.land prefO kbM)) hs'
  | _, _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefO, prefD, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI as asWs sfs prefO prefD hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) ((a, ua, va, kaM) :: prefWI) as asWs sfs (Nat.lor prefO kaM) (Nat.lor prefD (Nat.land prefO kaM)) hs'
  | _, _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] [] winfo s (suffEx winfo) 0 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (signedCfgOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (signedCfgOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
      cases hu : u with
      | false => simp [hu] at hi
      | true =>
        simp only [hu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkSignedM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hcfg : signedCfgOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          have eqT : q.1 = T := Nat.eq_of_beq_eq_true hcfg
          rw [← kidRaw_fin]
          apply signedHint_sound (kidRaw_nd nk)
          simpa only [mkSignedM, eqT] using hi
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
def ExCov (u : Bool) (P Q : List Nat) (o d : Nat) (l : List (Nat × Nat × Nat × Nat)) : Prop :=
  (∀ x ∈ l, WInv u P Q x) ∧
  o < 2 ^ (P.length * Q.length) ∧
  d < 2 ^ (P.length * Q.length) ∧
  (∀ e < P.length * Q.length,
    (o.testBit e = false → ∀ x ∈ l, x.2.2.2.testBit e = false) ∧
    (o.testBit e = true → d.testBit e = false →
      ∀ x ∈ l, ∀ y ∈ l, x.2.2.2.testBit e = true → y.2.2.2.testBit e = true → x.1 = y.1))
theorem exCov_nil (u : Bool) (P Q : List Nat) : ExCov u P Q 0 0 [] :=
  ⟨fun _ h => (by cases h), Nat.two_pow_pos _, Nat.two_pow_pos _,
   fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
theorem exCov_single {u P Q x} (hx : WInv u P Q x) : ExCov u P Q x.2.2.2 0 [x] := by
  refine ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, hx.2.2.1, Nat.two_pow_pos _, fun e _ => ⟨?_, ?_⟩⟩
  · intro ho y hy; rw [List.mem_singleton.mp hy]; exact ho
  · intro _ _ y hy z hz _ _; rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]
theorem exCov_merge {u P Q o1 d1 o2 d2 l1 l2}
    (h1 : ExCov u P Q o1 d1 l1) (h2 : ExCov u P Q o2 d2 l2) :
    ExCov u P Q (Nat.lor o1 o2) (Nat.lor (Nat.lor d1 d2) (Nat.land o1 o2)) (l1 ++ l2) := by
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (h1.1 x) (h2.1 x),
    Nat.or_lt_two_pow h1.2.1 h2.2.1,
    Nat.or_lt_two_pow (Nat.or_lt_two_pow h1.2.2.1 h2.2.2.1) (Nat.and_lt_two_pow _ h2.2.1),
    fun e he => ⟨?_, ?_⟩⟩
  · intro ho x hx
    rw [tb_lor, Bool.or_eq_false_iff] at ho
    rcases List.mem_append.mp hx with hx | hx
    · exact (h1.2.2.2 e he).1 ho.1 x hx
    · exact (h2.2.2.2 e he).1 ho.2 x hx
  · intro ho hd x hx y hy hxb hyb
    rw [tb_lor, Bool.or_eq_true] at ho
    rw [tb_lor, tb_lor, tb_land, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨hd1, hd2⟩, hdisj⟩ := hd
    rcases ho with ho1 | ho2
    · have ho2f : o2.testBit e = false := hdisj.resolve_left (by rw [ho1]; decide)
      have hx1 : x ∈ l1 := (List.mem_append.mp hx).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f x h).symm.trans hxb)
      have hy1 : y ∈ l1 := (List.mem_append.mp hy).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f y h).symm.trans hyb)
      exact (h1.2.2.2 e he).2 ho1 hd1 x hx1 y hy1 hxb hyb
    · have ho1f : o1.testBit e = false := hdisj.resolve_right (by rw [ho2]; decide)
      have hx2 : x ∈ l2 := (List.mem_append.mp hx).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f x h).symm.trans hxb)
      have hy2 : y ∈ l2 := (List.mem_append.mp hy).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f y h).symm.trans hyb)
      exact (h2.2.2.2 e he).2 ho2 hd2 x hx2 y hy2 hxb hyb
theorem exCov_snoc {u P Q o d l x} (hl : ExCov u P Q o d l) (hx : WInv u P Q x) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (l ++ [x]) := by
  have hm := exCov_merge hl (exCov_single hx)
  have hd0 : Nat.lor d 0 = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
  rwa [hd0] at hm
theorem exCov_cons {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor x.2.2.2 o) (Nat.lor d (Nat.land x.2.2.2 o)) (x :: l) := by
  have hm := exCov_merge (exCov_single hx) hl
  have hd0 : Nat.lor 0 d = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.false_or]
  rw [hd0, List.singleton_append] at hm; exact hm
theorem exCov_cons_comm {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (x :: l) := by
  have hm := exCov_cons hx hl
  rwa [show Nat.lor x.2.2.2 o = Nat.lor o x.2.2.2 from Nat.or_comm _ _,
       show Nat.land x.2.2.2 o = Nat.land o x.2.2.2 from Nat.and_comm _ _] at hm
theorem exCov_kmCov {u P Q o d l} (h : ExCov u P Q o d l) : KMaskCov u P Q o (l.map Prod.fst) := by
  refine ⟨h.2.1, fun i j hi hj w hw hm => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  have hlt : i * Q.length + j < P.length * Q.length := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  have h0 := (h.2.2.2 (i * Q.length + j) hlt).1 hm x hx
  have htb := ((h.1 x hx).2.2.2.2 i j hi hj).2.2
  rw [h0] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
theorem suffEx_ne_nil : ∀ l : List (Nat × Nat × Nat × Nat), suffEx l ≠ []
  | [] => by decide
  | _ :: tl => by unfold suffEx; cases suffEx tl <;> exact List.cons_ne_nil _ _
theorem suffEx_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    ExCov u P Q ((suffEx ws).headD (0, 0)).1 ((suffEx ws).headD (0, 0)).2 ws
  | [], _ => exCov_nil u P Q
  | x :: xs, hxs => by
    have ih := suffEx_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := hxs x (List.mem_cons_self ..)
    unfold suffEx
    cases hs : suffEx xs with
    | nil => exact False.elim (suffEx_ne_nil xs hs)
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      exact exCov_cons hx ih
theorem exists_tb_of_ne_zero {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m 0 = false) :
    ∃ e < K, m.testBit e = true := by
  by_contra h
  have hm0 : m = 0 := Nat.eq_of_testBit_eq fun e => by
    rw [Nat.zero_testBit]
    by_cases he : e < K
    · cases hb : m.testBit e
      · rfl
      · exact False.elim (h ⟨e, he, hb⟩)
    · exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm0, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem exists_tb_of_and_ne {K own uw : Nat} (ho : own < 2 ^ K)
    (hne : Nat.beq own (Nat.land own uw) = false) :
    ∃ e < K, own.testBit e = true ∧ uw.testBit e = false := by
  by_contra h
  have heq : own = Nat.land own uw := Nat.eq_of_testBit_eq fun e => by
    rw [tb_land]
    by_cases he : e < K
    · cases hb : own.testBit e
      · rfl
      · cases hu : uw.testBit e
        · exact False.elim (h ⟨e, he, hb, hu⟩)
        · rfl
    · have h0 : own.testBit e = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.false_and]
  rw [← heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem hasTwoPair1_sound {T k o d : Nat} {P Q ws : List Nat} {l : List (Nat × Nat × Nat × Nat)} {x : Nat × Nat × Nat × Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hex : ExCov true P Q o d l) (hx : x ∈ l)
    (hnd : (ws.map W).Nodup) (hlen : ws.length = k + 1)
    (hfin : ((l.map Prod.fst).map W).toFinset = (ws.map W).toFinset)
    (hit : hasTwoPair1 (Nat.xor o d) x.2.1 x.2.2.2 = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  unfold hasTwoPair1 at hit
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
  obtain ⟨hyes_ne, hown_ne⟩ := hit
  have hxinv := hex.1 x hx
  set K := P.length * Q.length
  set own := Nat.land (Nat.xor o d) x.2.2.2
  have hown_lt : own < 2 ^ K := Nat.and_lt_two_pow _ hxinv.2.2.1
  have hyes_lt : Nat.land own x.2.1 < 2 ^ K := Nat.and_lt_two_pow _ hxinv.1
  obtain ⟨e1, he1, hyes1⟩ := exists_tb_of_ne_zero hyes_lt hyes_ne
  rw [tb_land, Bool.and_eq_true] at hyes1
  obtain ⟨e2, he2, hown2, huw2⟩ := exists_tb_of_and_ne hown_lt hown_ne
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  obtain ⟨sg, cover⟩ := signedTight run tight
  have forced : ∀ e, e < K → own.testBit e = true → sg (W x.1) = !(x.2.1.testBit e) := by
    intro e he hown
    have hown' := hown
    dsimp only [own] at hown'
    rw [tb_land, Bool.and_eq_true] at hown'
    obtain ⟨hxd, hkw⟩ := hown'
    have ho_t : o.testBit e = true := by
      cases ho0 : o.testBit e
      · exact False.elim (Bool.noConfusion (((hex.2.2.2 e he).1 ho0 x hx).symm.trans hkw))
      · rfl
    have hd_f : d.testBit e = false := by
      rw [tb_xor, ho_t] at hxd
      cases hd0 : d.testBit e
      · rfl
      · rw [hd0] at hxd; exact False.elim (Bool.noConfusion hxd)
    have hQpos : 0 < Q.length := by
      by_contra hq0
      have he0 : Q.length = 0 := by omega
      dsimp only [K] at he; rw [he0, Nat.mul_zero] at he; omega
    let i := e / Q.length
    let j := e % Q.length
    have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    have hj : j < Q.length := Nat.mod_lt e hQpos
    have eidx : i * Q.length + j = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod e Q.length
    have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
    have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
    let p : Row := ⟨P[i], hpi.1⟩
    let n : Row := ⟨Q[j], hqj.1⟩
    obtain ⟨v, hv, cut⟩ := cover p n ((bit_W p T).trans hpi.2) ((bit_W n T).trans hqj.2)
    rw [← hfin, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w1, hw1, rfl⟩ := hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw1
    have hyinv := hex.1 y hy
    have hy_kw : y.2.2.2.testBit e = true := by
      rw [← eidx, (hyinv.2.2.2.2 i j hi hj).2.2]
      simp only [↓reduceIte]
      cases hs : sg (W y.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1, cut.2] <;> rfl
    have hyx : y.1 = x.1 := (hex.2.2.2 e he).2 ho_t hd_f y hy x hx hy_kw hkw
    rw [hyx] at cut
    have hxu : x.2.1.testBit e = x.1.testBit P[i] := by rw [← eidx]; exact (hxinv.2.2.2.2 i j hi hj).1
    rw [hxu]
    cases hs : sg (W x.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1] <;> rfl
  have f1 := forced e1 he1 hyes1.1
  have f2 := forced e2 he2 hown2
  rw [hyes1.2] at f1
  rw [huw2] at f2
  exact Bool.noConfusion (f1.symm.trans f2)
theorem hasTwoPairWI_mem {only : Nat} : ∀ {ws : List (Nat × Nat × Nat × Nat)},
    hasTwoPairWI only ws = true → ∃ x ∈ ws, hasTwoPair1 only x.2.1 x.2.2.2 = true
  | [], h => by cases h
  | x :: xs, h => by
    unfold hasTwoPairWI at h
    cases hc : !(Nat.beq (Nat.land (Nat.land only x.2.2.2) x.2.1) 0) && !(Nat.beq (Nat.land only x.2.2.2) (Nat.land (Nat.land only x.2.2.2) x.2.1))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨y, hy, hit⟩ := hasTwoPairWI_mem h
      exact ⟨y, List.mem_cons_of_mem _ hy, hit⟩
    · exact ⟨x, List.mem_cons_self .., hc⟩
theorem fastAuto_sound {u : Bool} {R : List Nat} {t : Tabs} {T k rlen o d a b z uz kz ua kaM ub kbM : Nat} {ja jb : Bool}
    {prefWs bsWs : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t)
    (nd : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup)
    (rlen_eq : rlen = (prefWs ++ bsWs).length)
    (hex : u = true → ExCov true t.mts t.xts o d kidWI)
    (hfin : ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b z ja jb).toFinset)
    (hz_m : ∃ vz, (z, uz, vz, kz) ∈ kidWI)
    (ha_m : ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : ∀ x ∈ bsWI, x ∈ kidWI)
    (h : fastAuto u k rlen o d uz kz ua kaM ub kbM ja jb prefWI bsWI = true) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
  cases hu : u with
  | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at h; cases h
  | true =>
    subst hu
    simp only [fastAuto, Bool.not_true, Bool.false_or] at h
    cases hlen_b : Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))
    · simp only [hlen_b, Bool.not_false, ↓reduceIte] at h; cases h
    · simp only [hlen_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hkeq : k = (prefWs ++ bsWs).length + (bl ja + bl jb) := by
        have e := Nat.eq_of_beq_eq_true hlen_b; rw [← rlen_eq]; exact e
      have hkid_len : (kidRaw (prefWs ++ bsWs) a b z ja jb).length = k + 1 := by
        cases ja <;> cases jb <;>
          simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons] at hkeq ⊢ <;> omega
      have hfin' : ((kidWI.map Prod.fst).map W).toFinset = ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset := by
        rw [hfin, kidRaw_fin]
      rw [← kidRaw_fin]
      have run1 : ∀ x ∈ kidWI, hasTwoPair1 (Nat.xor o d) x.2.1 x.2.2.2 = true →
          Impossible true (W T) k ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset :=
        fun x hx hit => hasTwoPair1_sound ht.2.2.2.1 ht.2.2.2.2 (hex rfl) hx (kidRaw_nd nd) hkid_len hfin' hit
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((hz | ⟨hja, ha⟩) | ⟨hjb, hb⟩) | hp) | hs
      · obtain ⟨vz, hzm⟩ := hz_m; exact run1 _ hzm hz
      · obtain ⟨va, ham⟩ := ha_m hja; exact run1 _ ham ha
      · obtain ⟨vb, hbm⟩ := hb_m hjb; exact run1 _ hbm hb
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hp; exact run1 x (hp_m x hx) hit
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hs; exact run1 x (hs_m x hx) hit
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o uz kz ua kaM ub kbM oM dM : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts oM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hex : u = true → ExCov true t.mts t.xts oM dM kidWI)
    (hfinWI : u = true → ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hz_m : u = true → ∃ vz, (nb o a b, uz, vz, kz) ∈ kidWI)
    (ha_m : u = true → ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : u = true → jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : u = true → ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : u = true → ∀ x ∈ bsWI, x ∈ kidWI)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      prefWs bsWs prefWI bsWI a b (nb o a b) uz kz ua kaM ub kbM ja jb oM dM hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq oM (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hauto : fastAuto u k (s.length - 2) oM dM uz kz ua kaM ub kbM ja jb prefWI bsWI with
    | true =>
      cases hu : u with
      | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at hauto; cases hauto
      | true =>
        subst hu
        exact fastAuto_sound ht nk rlen_eq hex (hfinWI rfl) (hz_m rfl) (ha_m rfl) (hb_m rfl) (hp_m rfl) (hs_m rfl) hauto
    | false =>
      simp only [hauto, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM o uz kz oR dR : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_w : WInv u t.mts t.xts (a, ua, va, kaM)) (hb_w : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hfresh : W (nb o a b) ∉ s.map W)
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hwz : u = true → ∃ vz, WInv true t.mts t.xts (nb o a b, uz, vz, kz))
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      a ua kaM b ub kbM (nb o a b) uz kz oR dR prefWs bsWs prefWI bsWI hs = some hs') :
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
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_w.2.2.2.1
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_w.2.2.2.1 hb_w.2.2.2.1 | exact Nat.xor_lt_two_pow ha_w.2.2.2.1 la | exact Nat.xor_lt_two_pow hb_w.2.2.2.1 la
    · exact ha_w.2.2.2.1
    · exact hb_w.2.2.2.1
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  have hkR : KMaskCov u t.mts t.xts oR (prefWs ++ bsWs) := by
    have h := exCov_kmCov hexR; rwa [List.map_append, ← hpWs, ← hbWs] at h
  have hka := kmCov_single ha_w
  have hkb := kmCov_single hb_w
  have hfstR : (prefWI ++ bsWI).map Prod.fst = prefWs ++ bsWs := by rw [List.map_append, hpWs, hbWs]
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkSignedM)
  set nx := toC16 next
  set o0 := Nat.lor oR kz
  set d0 := Nat.lor dR (Nat.land oR kz)
  set oA := Nat.lor o0 kaM
  set dA := Nat.lor d0 (Nat.land o0 kaM)
  set oAB := Nat.lor oA kbM
  set dAB := Nat.lor dA (Nat.land oA kbM)
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM true true oAB dAB hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM true false oA dA hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      set oB := Nat.lor o0 kbM
      set dB := Nat.lor d0 (Nat.land o0 kbM)
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM false true oB dB hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        have mkFin : ∀ (ex : List (Nat × Nat × Nat × Nat)),
            (((prefWI ++ bsWI) ++ ex).map Prod.fst).map W = ((prefWs ++ bsWs) ++ ex.map Prod.fst).map W := by
          intro ex; rw [List.map_append, hfstR]
        cases ja <;> cases jb
        · cases hu : u
          · subst hu
            exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) hchk
          · subst hu
            obtain ⟨vz, hvz⟩ := hwz rfl
            let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
            exact chkBr_ok (kidWI := (prefWI ++ bsWI) ++ [zWI]) ht hn opk nk sub rlen_eq hfit
              (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
              (fun _ => exCov_snoc hexR hvz)
              (fun _ => by rw [mkFin [zWI]]; exact kidW_append_fin (prefWs ++ bsWs) a b z false false)
              (fun _ => ⟨vz, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
              (fun _ hh => Bool.noConfusion hh) (fun _ hh => Bool.noConfusion hh)
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ hx))
              (fun _ x hx => List.mem_append_left _ (List.mem_append_right _ hx)) hchk
        · cases hu : u
          · subst hu
            exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z false true)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) h3
          · subst hu
            obtain ⟨vz, hvz⟩ := hwz rfl
            let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
            let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
            exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [bWI]) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z false true)
              (fun _ => exCov_snoc (exCov_snoc hexR hvz) hb_w)
              (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [bWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z false true)
              (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
              (fun _ hh => Bool.noConfusion hh)
              (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h3
        · cases hu : u
          · subst hu
            exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z true false)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) h2
          · subst hu
            obtain ⟨vz, hvz⟩ := hwz rfl
            let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
            let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
            exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z true false)
              (fun _ => exCov_snoc (exCov_snoc hexR hvz) ha_w)
              (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [aWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z true false)
              (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
              (fun _ _ => ⟨va, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
              (fun _ hh => Bool.noConfusion hh)
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h2
        · cases hu : u
          · subst hu
            exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z true true)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) h1
          · subst hu
            obtain ⟨vz, hvz⟩ := hwz rfl
            let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
            let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
            let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
            exact chkBr_ok (kidWI := (((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ++ [bWI]) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z true true)
              (fun _ => exCov_snoc (exCov_snoc (exCov_snoc hexR hvz) ha_w) hb_w)
              (fun _ => by rw [List.append_assoc, List.append_assoc, mkFin ([zWI] ++ ([aWI] ++ [bWI]))]; exact kidW_append_fin (prefWs ++ bsWs) a b z true true)
              (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))⟩)
              (fun _ _ => ⟨va, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
              (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) h1
theorem wInv_true_mk {P Q : List Nat} {z uz vz : Nat}
    (hz_lt : z < 2 ^ 64)
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    WInv true P Q (z, uz, vz, Nat.xor uz vz) := by
  refine ⟨hu_lt, hv_lt, Nat.xor_lt_two_pow hu_lt hv_lt, hz_lt, fun i j hi hj => ?_⟩
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  refine ⟨eu, by simp only [↓reduceIte]; exact ev, by simp only [↓reduceIte, tb_xor, eu, ev]⟩
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM oR dR o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bsWI hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 uz kz hkz hwz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha hb hfresh hpWs hbWs hexR (uz := uz) (kz := kz) hkz hwz (hs := hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          a ua kaM b ub kbM (Nat.land a b) 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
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
          exact chk1 hs hs1 0 _ hkz (fun hh => Bool.noConfusion hh) hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out 0 _ hkz (fun hh => Bool.noConfusion hh) hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else
          let uz0 := Nat.land ua ub
          chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
            a ua kaM b ub kbM (Nat.land a b) uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else
            let uz1 := Nat.lor ua ub
            chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
              a ua kaM b ub kbM (Nat.lor a b) uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else
              let uz2 := Nat.sub ua (Nat.land ua ub)
              chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
                t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
                a ua kaM b ub kbM (Nat.xor a (Nat.land a b)) uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.land ua ub).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.mts[i] ∧
                (Nat.land va vb).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_land, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) hbit
            exact chk1 hs hs1 (Nat.land ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.land va vb, hw⟩) hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.lor ua ub).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.mts[i] ∧
                (Nat.lor va vb).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_lor, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.or_lt_two_pow ha.2.2.2.1 hb.2.2.2.1) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) hbit
            exact chk1 hs1 hs2 (Nat.lor ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.lor va vb, hw⟩) hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ua (Nat.land ua ub)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.mts[i] ∧
                (Nat.sub va (Nat.land va vb)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow ha.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) hbit
            exact chk1 hs2 hs3 (Nat.sub ua (Nat.land ua ub)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub va (Nat.land va vb), hw⟩) hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ub (Nat.land ub ua)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.mts[i] ∧
                (Nat.sub vb (Nat.land vb va)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow hb.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) hbit
            exact chk1 hs3 hs_out (Nat.sub ub (Nat.land ub ua)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub vb (Nat.land vb va), hw⟩) hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
      ExCov u P Q oR dR (pWI ++ bWI) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffEx_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ExCov u P Q sf.1 sf.2 tl := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hexR := exCov_merge hexP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
            (Nat.lor prefO sf.1) (Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)) prefWs tlWs prefWI tl hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, prefWI, tl, Nat.lor prefO sf.1, Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1), hs, hs1, ?_, hpWs, htlWs, hexR, hpk_eq⟩
            rw [htlWs, List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ :=
              ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo'' w hw
            refine ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (sf :: sfs) prefO prefD hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (suffEx tl) prefO prefD hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk y hy'
            refine Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk x hx'
            refine Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩
            · exact Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
            · exact Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs = some hs_out) :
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
        s [] [] winfo s (suffEx winfo) 0 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] [] 0 0 hs hs_out hfst.symm rfl hwinfo (exCov_nil u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        pW = pWI.map Prod.fst → bW = bWI.map Prod.fst →
        ExCov u t.mts t.xts oR dR (pWI ++ bWI) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 oR dR pW bW pWI bWI hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb hp1 hp2 hperm hp1w hb1w hexR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hp1w hb1w hexR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hp1w hb1w hexR hpk hd (W_nb d a c) fits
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
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hp1w hb1w hexR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs with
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
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List SignedM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkSignedM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) := by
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
def onMap (m : Nat → Nat) (i : Nat) (f : Nat → Bool) : Bool :=
  (List.range 64).all (fun r => (xN i).testBit (m r % 64) == f r)
def axesOnMap (u : Bool) (m : Nat → Nat) (R' : List Nat) (i : Nat) : Bool :=
  onMap m i (fun _ => false) || onMap m i (fun _ => true) ||
  R'.any (fun j => onMap m i (fun r => (xN j).testBit r) ||
    (u && onMap m i (fun r => !((xN j).testBit r))))
def sliceMapChk (u : Bool) (m : Nat → Nat) (R : List Nat) (T : Nat) (R' : List Nat)
    (G d : Nat) (vs : List Nat) (flip : Bool) : Bool :=
  (!flip || u) && vs.all (fun v => R.contains v) && R.all (axesOnMap u m R') &&
  (List.range 64).all (fun r => d.testBit (m r % 64) && ((T.testBit (m r % 64) ^^ flip) == G.testBit r))
def mappedRow (m : Nat → Nat) (r : Row) : Row := ⟨m r.val % 64, Nat.mod_lt _ (by decide)⟩
theorem onMap_eq {m i g} (h : onMap m i g = true) :
    restrictRows (mappedRow m) (observe (W (xN i))) = fun r => g r.val := by
  funext r
  have e := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  change bit (mappedRow m r) (W (xN i)) = g r.val
  rw [bit_W]
  exact beq_iff_eq.mp e
theorem mapAvail {m i u R'} (h : axesOnMap u m R' i = true) :
    Available u ((rootsW R').map observe) (restrictRows (mappedRow m) (observe (W (xN i)))) := by
  simp only [axesOnMap, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨j,hj,hjv⟩
  · exact Or.inr (Or.inl ⟨false,onMap_eq h⟩)
  · exact Or.inr (Or.inl ⟨true,onMap_eq h⟩)
  · have hav : Available u ((rootsW R').map observe) (observe (W (xN j))) :=
      Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
    rcases hjv with pos | ⟨hu,neg⟩
    · have e : (fun r : Row => (xN j).testBit r.val) = observe (W (xN j)) := by
        funext r; exact (bit_W r _).symm
      rw [onMap_eq pos,e]; exact hav
    · have e : (fun r : Row => !((xN j).testBit r.val)) = inv (observe (W (xN j))) := by
        funext r; exact congrArg Bool.not (bit_W r _).symm
      rw [onMap_eq neg,e]; exact avail_inv hu hav
theorem mkMapSlice {u R T R' E' G d L vs flip} (m : Nat → Nat)
    (hB' : baseOK G R' E' = true) (hL : LowN u R' G L)
    (h : sliceMapChk u m R T R' G d vs flip = true) : SliceProp u R T (d,L,vs,flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceMapChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hvs⟩, haxes⟩, hr⟩ := h
  let f := mappedRow m
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (m r.val % 64) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact mapAvail (haxes i hi)
  refine ⟨⟨f,rootsW R',hdom,hav,?_,?_⟩,hvs⟩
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
def tieRow (vs : List Nat) (d j : Nat) (inv : Bool) (r : Nat) : Nat :=
  let w := rowOf vs 0 r
  Nat.lor w (if w.testBit j ^^ inv then 2^d else 0)
namespace Packed
abbrev BitStream := Nat × Nat × List Nat
def refill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1+63, ws)
def advance (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n,s.2.1-n,s.2.2)
def readHints (code : Nat → Nat × Nat) : Nat → Nat → BitStream → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | n+1, fresh, input, acc =>
    let s := refill input
    let a := code s.1
    let bits := s.1 >>> a.2
    if a.1 = 8192 then readHints code n fresh (advance s (a.2+13)) ((bits &&& 8191)::acc)
    else if a.1 = 8193 then readHints code n (fresh+1) (advance s a.2) (fresh::acc)
    else if a.1 = 8194 then readHints code n fresh (advance s (a.2+4)) (pushRep (acc.headD 0) ((bits &&& 15)+4) acc)
    else readHints code n fresh (advance s a.2) (a.1::acc)
def hints (code : Nat → Nat × Nat) (ops fresh : Nat) (data : List Nat) : List Nat :=
  readHints code ops fresh (0,0,data) []
def readState (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse,st)
  | n+1, st, acc =>
    let s := refill st
    let word := get16D words (s.1 &&& ((1 <<< width)-1))
    readState words width n (advance s width) (word::acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def readStates (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let used := maskWords roots s.1
    let p := readState words width ((s.1 >>> nw) &&& 15) (advance s (nw+4)) []
    mergeWords used p.1 :: readStates roots words width nw n p.2
def states (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  readStates roots words width roots.length n (0,0,data)
def readWords (palette : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let m := (1 <<< width)-1
    let p := get16D palette (s.1 &&& m)
    let q := get16D palette ((s.1 >>> width) &&& m)
    let t := refill (advance s (2*width))
    let r := get16D palette (t.1 &&& m)
    let v := get16D palette ((t.1 >>> width) &&& m)
    (p + (q <<< 16) + (r <<< 32) + (v <<< 48)) :: readWords palette width n (advance t (2*width))
def words (palette : List (List Nat)) (w n : Nat) (data : List Nat) : List Nat :=
  readWords palette w n (0,0,data)
def readCuts : Nat → BitStream → List (Nat × List (Nat × Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let v := s.1
    let j := v &&& 63
    let len := (v >>> 6) &&& 3
    let a := ((v >>> 8) &&& 3, (v >>> 10) &&& 7, (v >>> 13) &&& 7)
    let b := ((v >>> 16) &&& 3, (v >>> 18) &&& 7, (v >>> 21) &&& 7)
    (j, if len = 0 then [] else if len = 1 then [a] else [a,b]) :: readCuts n (advance s (8 + 8*len))
def readPairs : Nat → BitStream → List (Nat × Nat) × BitStream
  | 0, s => ([],s)
  | n+1, st =>
    let s := refill st
    let tail := readPairs n (advance s 12)
    ((s.1 &&& 63,(s.1 >>> 6) &&& 63)::tail.1,tail.2)
def readCores : Nat → BitStream → List (List (Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let t := readPairs (s.1 &&& 15) (advance s 4)
    t.1 :: readCores n t.2
end Packed
theorem weakenMapLower {u R T h l} (bound : l ≤ h) (proof : LowN u R T h) : LowN u R T l :=
  fun p b hr ha => Nat.le_trans bound (proof p b hr ha)

def wBank : List (List Nat) := [[0xc0c0c0c0c0c0c0c0,0xaa00aa00aa00aa00,0xffccffccffccffcc,0xffffffffff00ff00,0xff00ff00,0xff00ff00000000,0xcc00cc00cc00cc,0xffff000000000000,0x3300330033003300,0xffff0000,0xff00ff00ff00,0xff00ff0000000000,0xc0c0c0c0c0c0c0c,0xffffff00ffffff00,0xffff00ff00000000,0xaaaaaaaaaaaa],[0xff000000ff000000,0x3f3f00003f3f0000,0xffffc0c0ffffc0c0,0xff000000ff00,0xffff000000ff0000,0xff000000ff0000,0xcc00cc00cc00cc00,0x3f0c3f0c3f0c3f0c,0xff00550055005500,0xf0c0f0c0f0c0f0c0,0xc0f0c0f0c0f0c0f0,0xaa00aa00aaaaaaaa,0x2a2a2a2a2a2a2a2a,0xffffffffffff0000,0xaaaaaaaaaa00aa00,0x8888888888888888],[0x3333000033330000,0xffff00ffffff0000,0xff000000ffff0000,0xf000f000f000f000,0x3030303030303030,0xffff0000ffffff00,0xffffffffcccccccc,0xffff00000000,0xffffccccffffcccc,0x3f003f003f003f00,0xf000f000f000f0,0xff00ffff00ff00,0xf000f000f000f00,0xf0f0f0f0f000f000,0xffc0ffc0ffc0ffc0,0x3333333333330000],[0xaa88aa88aa88aa88,0xaaaaaa00aaaaaa00,0xffffffff0000ff00,0xaa00aaaaaa00aaaa,0xf0f0f0f0c0c0c0c0,0x3333333300000000,0xeecceecceecceecc,0xccccccccffccffcc,0xfcfcfcfcfcfcfcfc,0xeac0eac0eac0eac0,0xff00ffffff00,0xf0f00000f0f00000,0x3f3f3f3f3f003f00,0xffccffcc,0xffffffff00ff0000,0xff00ff00ff0000],[0x3f3f3f3f00000000,0xffccffcccccccccc,0xcccccccc,0xf3f3f3f3f300f300,0xffffffffc0c0c0c0,0xc0c0c0c0f0f0f0f0,0xff00ff00cc00cc,0x4444444444444444,0xffccccccffcccccc,0xccffccccccffcccc,0x3333333333003300,0xcccccccc00000000,0xf0f00000f0f0000,0xf0ff0000f0ff0000,0xffcc0000ffcc0000,0xff33ff33ff33ff00],[0x3333330033333300,0xffffff00,0xffccffcc00000000,0xffffff00ff00ff00,0xff33ff00ff33ff00,0xffffffff33003300,0xff33ff33ff00ff00,0xccffccffcccccccc,0xf0f0f0f000000000,0x7700770077007700,0xf0c0f0c0f0c0f0c,0xc0c0eaeaeaeaeaea,0xaa00aaaaaaaa,0xccccffccccccffcc,0xf0f0f0f0f000f00,0xff00cc00ff00cc],[0xffffffff33330000,0xff00ff00cc00cc00,0xcc00cc00ff00ff00,0xcccc0000cccc,0xff0f0000ff0f0000,0xfff0fff0fff0fff0,0xccfcccfcccfcccfc,0x5500550055005500,0xffffffff3f3f0000,0xaa00aa00aa00,0xcccccccc00cc00cc,0xccffccff00000000,0xfffff0f0fffff0f0,0xf0f0f000f0f0f0,0xf3f0f3f0f3f0f3f0,0xc0c0f0f0c0c0f0f0],[0xcc00ff00cc00ff00,0xcccc0000cccc0000,0xc0c0c0c0ffffc0c0,0xcccc00cc00cc00cc,0xc0c0ffff00000000,0x2a082a082a082a08,0xffff000000330000,0x33cc33cc33cc33cc,0xffffff00000000,0xffffffffff000000,0xf00ff000f00ff00,0x88ff888888ff8888,0xbb00bb00bb00bb00,0xccff0000ccff0000,0x3f00ff00ff00,0xffffc0c0c0c0c0c0],[0x2a002a002a002a00,0xaa80aa80aa80aa80,0xffffc0c000000000,0xffffc0c0,0xc0f0c0f0c0c0c0c0,0xffff00ccffff00cc,0xff330000ff330000,0xf0f0c0c0f0f0c0c0,0xffccffccff00ff00,0xf0f0f0f0c0c0c0c,0xffff000033330000,0xcc00cc00cccccccc,0xf0f00000f0f0,0xf0000000f0000000,0xf000ff00f000ff00,0xcf00cf00cf00cf00],[0xaaaa0000aaaa0000,0x5555000055550000,0xc0c0eac0eac0eac0,0xeac0eac0eaeaeaea,0xeaeaeaeaeaeaeaea,0xffff00ff33330000,0xffff0000ffff00,0xffffff00ff0000,0x55ff55ff55005500,0xffff0000ffffffcc,0xff00ff00330000,0x33ff33ff00000000,0xaa00aa00aa22aa22,0xffff00ffffff00cc,0xfff0fff00000000,0xffff00ff00ff0000],[0xc0c0c0c0ccc0ccc,0xc0c0c0c0c0ccc0cc,0xc0c0c0c0f0c0f0c0,0x44cc44cc44cc44cc,0xffffffffaa00aa00,0x55ff55ff00000000,0xffffffffcc00cc00,0xffffffff00cc00cc,0xffccff00ffccff00,0xff00cc00ff00cc00,0xff00ffccff00ffcc,0x33003300ff00ff00,0xff00ff00ffccffcc,0xfffffffff000f000,0xffffffff00f000f0,0xff00fff0ff00fff0],[0xfff0fff0ff00ff00,0xff00ff00ff000000,0xff00ffffff00ff00,0xff000000ff00ff00,0xffcc0000ffcc,0xffffcccc00000000,0xffffff0000000000,0xff00ff000000ff00,0xaa22aa22aa22aa22,0xf3f3f3f3f0f0f0f0,0xaa0aaa0aaa0aaa0a,0xf0f0f0f000f000f0,0xfcccfcccfcccfccc,0xfff00000fff0000,0xfcfcccccfcfccccc,0xcfcccfcccfcccfcc],[0xcfcf0000cfcf0000,0xf3f3f0f0f3f3f0f0,0xcfcfcccccfcfcccc,0xc0c0eac0eaeaeaea,0xc000ea00ea00ea00,0xffcc55cc55cc55cc,0xea00ea00ea00ea00,0x2a2aaaaaaaaa,0xff330033ff330000,0xffccddccddccddcc,0xcc88cc88cc88cc,0xffaaff00000000,0xffff55ffffff0000,0xaa000000ffff0000,0xf3c0f3c0f3c0f3c0,0x3f3f0c0c3f3f0c0c],[0xf3f3f3f3c0c0c0c0,0xffffaa00aa00aa00,0xffffc0c000ff00c0,0x3fff00ff3f3f0000,0xeac0eaeaeac0eaea,0xffffc0c0c0ffc0c0,0xffffffffc000ff00,0x3fff00ff00000000,0xff00ff003f0000,0xccffcc00ccffcc,0xffcc00ccffcc00cc,0xcc00ccffccffcc,0xffccffcc00cc00cc,0xffccffccffcc0000,0xff33ff33ff330000,0xc0c0c0c0c000c000],[0xccccffccffccffcc,0xffffffff0000,0xff000000ff330000,0xc0c0c0c0c0f0c0f0,0xe0c0e0c0e0c0e0c0,0xffffaa00ffffaa00,0x55ff000055ff0000,0xffffffffffccffcc,0x33003300,0x3300ff003300ff00,0xffffffffcccc0000,0xff003300ff003300,0xff00ff0033003300,0xffff0000ffffcccc,0xff000f00ff000f00,0xf000f00ff00ff00],[0xffffcccccccccccc,0xccccffffcccccccc,0xff00ff00c000c000,0xff00ff00c000c0,0xff3fff3fff00ff00,0xc000c000ff00ff00,0xffc0c0c0ffc0c0c0,0xc0ffc0c0c0ffc0c0,0xffc0ffc0c0c0c0c0,0xc0c0c0c0ffc0ffc0,0xc0ffc0ffc0c0c0c0,0xff00c000ff00c000,0xff00c000ff00c0,0xff3fff00ff3fff00,0xc000ff00c000ff00,0xffffcccc],[0xccccffff00000000,0xff00ffff00000000,0xcc00cccccccccc,0xff00ff00ffffff00,0xff33ff3300000000,0xffff3300ffff3300,0xffff333300000000,0xff0fff0f00000000,0xffff0f0f00000000,0xcccccccccc00cc00,0xf0f0f0f0,0x7474747474747474,0x7770777077707770,0x88f888f888f888f8,0xbbb0bbb0bbb0bbb0,0x44f444f444f444f4],[0xfcff0000fcff0000,0xfc00ff00fc00ff00,0xf0f30000f0f30000,0xff00ff00ff00ff0,0x88a888a888a888a8,0x4454445444544454,0xccfcfcfcccfcfcfc,0xfc00fc00fc00fc00,0x300030003000300,0xfcfc0000fcfc0000,0x303000003030000,0x3000300030003000,0x3030000030300000,0x3300000033000000,0x3330333033303330,0xfff00000fff00000],[0xf0000000f000000,0xffff0f00ffff0f00,0xfff0f0f0fff0f0f0,0xf0fff0f0f0fff0f0,0xf000f0f0f000f0f0,0xea00ea00ea00,0xffc0554055405540,0x3f00150015001500,0xff00d50055005500,0xeac8eac8eac8eac8,0xaaccaaccaaccaacc,0x550055005500,0xffc0d5c0d5c0d5c0,0xaa00aa2aaa00aa2a,0xff00c000ffffc0c0,0xaa2aaa00aa2aaa00],[0x3f3f0000ff3fff00,0x1504150415041504,0x3f0c0c0c3f0c0c0c,0xeaeaeaeaeac0eac0,0x2a2a2a2a2a002a00,0xc0c0c0c3f0c3f0c,0x3f3f00003f3f3f00,0x3f3f003f3f3f0000,0xffc0c0c0ffffc0c0,0xffcc554455445544,0xffff00cc00ff00cc,0xffff00ffff330000,0xccaaeeaaeeaaee,0xaaffaaffaaeeaaee,0xf0aafaaafaaafa,0xf0f0c0f0c0c0c0c0],[0xffff00ffffffff00,0xff00000000ff0000,0xe0c0e0c0e0c0e0c,0xffffffffeecceecc,0xeecceecc,0xffff44ccffff44cc,0xbb330000bb330000,0xffffffff44cc44cc,0xddffddffcccccccc,0x55ff55ff44cc44cc,0xaa00aa00eecceecc,0xffc0ffc000000000,0xffffffffffc0ffc0,0xffc0ffc0,0x3f003f00000000,0x3f003f0000000000],[0xffffffff3f003f00,0x3f003f00,0xc0ffc0ff00000000,0x3f3f3f3f0c0c0c0c,0x3f3f3f003f3f3f00,0xc0c0ffc0c0c0ffc0,0x3f3f3f3f3f3f0000,0xc0c0ffffc0c0c0c0,0x33ff330033ff3300,0xccffcc00ccffcc00,0x33ff33ff33003300,0xccffccffcc00cc00,0xffffcc00cc00cc00,0x33ff33ff33ff0000,0xffccffccffcc,0xffff00cc00cc00cc],[0xffff330033003300,0xccffccffccff0000,0xaa88aa00aa88aa00,0xff00ff00cc000000,0xff00ff00cc0000,0xffccff00cccc0000,0xccff00ffcccc0000,0xaa00aa22aa00aa22,0xffffccccff00cc00,0xffffcccc00ff00cc,0xffffffccff00ff00,0x3300ff00ff00,0xaa00aa88aa00aa88,0xffffff33ff00ff00,0xcc00ff00ff00,0xffff3333ff003300],[0xccccff00ffcc,0xaa22aa00aa22aa00,0xff00ff0033000000,0xff33ff0033330000,0x33ff00ff33330000,0xaa88aa88aa00aa00,0x33333333cccccccc,0xffccccccff000000,0xccffcccc00ff0000,0x33333333ff00ff00,0xccccccccff00ff00,0xffffff00cccccc00,0xffff00ffcccc00cc,0xff00ffcccccccc,0xff00ff00cccccccc,0xaa00aa00aa88aa88],[0xffffff0033333300,0xff00ccccffcc,0xaa22aa22aa00aa00,0xff333333ff000000,0x33ff333300ff0000,0xfffff000f000f000,0xffff00f000f000f0,0xaa00aaa0aa00aaa0,0xffffff0fff00ff00,0xf000ff00ff00,0xffff0f0fff000f00,0xf0f0ff00fff0,0xaaa0aaa0aa00aa00,0xfff0f0f0ff000000,0xf0fff0f000ff0000,0xffff00ffff000000],[0xffffff0000ff0000,0xffffccffcccccccc,0xcc00cccccccc,0xf0c0f0c0c0c0c0c0,0xff33000033330000,0xff00cc00cc00cc00,0xff00cc00cc00cc,0xaaaaaa00aa00aa00,0xcc00cc00cc00ff00,0xaa00aa00aa00aaaa,0xcc00cc00ff00cc00,0xcc00cc00ff00cc,0xcc00ff00cc00cc00,0xcc00ff00cc00cc,0x50f050f050f050f0,0x33003300000000],[0x3300330000000000,0x3333ffff00000000,0xffffffff0000cccc,0xffffffff0000f0f0,0xff00ff00fff0fff0,0xff00ff000f000f00,0xccccccccffffcccc]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[(n0_T,[])],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 1 3 2 2 4 (mkRep 2 2) (2^(2*2)-1) n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := Packed.states n0_I wBank 9 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1818181818181818
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[(n1_T,[])],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,0x10]
def n1_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d4_0 := Packed.states n1_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l4_0 : LevelN true n1_T 4 n1_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 3) rfl rfl (by decide +kernel)
def n1_d4 : List (List Nat) := n1_d4_0
theorem n1_l4 : LevelN true n1_T 4 n1_d4 := n1_l4_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 5 := lowSearch n1_B n1_l4 (by decide +kernel)

def n2_T : Nat := 0x1a1a1a1a1a1a1a1a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[(n2_T,[])],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,0x10]
def n2_QM : List Nat := [1,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := Packed.states n2_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n5_T : Nat := 0x7e7e7e7e7e7e7e7e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[(n5_T,[])],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x10,0x20,0x40]
def n5_QM : List Nat := [1,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 1 3 6 2 4 (mkRep 2 6) (2^(6*2)-1) n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d4_0 := Packed.states n5_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4_0 : LevelN true n5_T 4 n5_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_d4 : List (List Nat) := n5_d4_0
theorem n5_l4 : LevelN true n5_T 4 n5_d4 := n5_l4_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 := lowSearch n5_B n5_l4 (by decide +kernel)

def n6_T : Nat := 0x9898989898989898
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[(n6_T,[])],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [8,0x10,0x80]
def n6_QM : List Nat := [1,2,4,0x20,0x40]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := Packed.states n6_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n8_T : Nat := 0x24e024e024e024e
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[(n8_T,[])],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,0x40,0x200]
def n8_QM : List Nat := [1,0x10,0x20,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n8_d4_0 := Packed.states n8_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4_0 : LevelN true n8_T 4 n8_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_d4 : List (List Nat) := n8_d4_0
theorem n8_l4 : LevelN true n8_T 4 n8_d4 := n8_l4_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 := lowSearch n8_B n8_l4 (by decide +kernel)

def n9_T : Nat := 0x3c403c403c403c4
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n9_B n1_B n1_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[(n9_T,[])],[[]],[2,6,7,8,9],[0,1,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,0x40,0x80,0x100,0x200]
def n9_QM : List Nat := [1,2,8,0x10,0x20,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 2 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d5_0 := Packed.states n9_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5_0 : LevelN true n9_T 5 n9_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0x3e0]) n9_cfg (LevelN_nil true n9_T 4) rfl rfl (by decide +kernel)
def n9_d5 : List (List Nat) := n9_d5_0
theorem n9_l5 : LevelN true n9_T 5 n9_d5 := n9_l5_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 := lowSearch n9_B n9_l5 (by decide +kernel)

def n11_T : Nat := 0x8b808b808b808b8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[(n11_T,[])],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n11_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d4_0 := Packed.states n11_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 0 []) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_d4 : List (List Nat) := n11_d4_0
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := n11_l4_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 := lowSearch n11_B n11_l4 (by decide +kernel)

def n12_T : Nat := 0x18b818b818b818b8
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n12_B n1_B n1_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[(n12_T,[])],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x1000]
def n12_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 2 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d5_0 := Packed.states n12_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5_0 : LevelN true n12_T 5 n12_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 2 [0x1e0]) n12_cfg (LevelN_nil true n12_T 4) rfl rfl (by decide +kernel)
def n12_d5 : List (List Nat) := n12_d5_0
theorem n12_l5 : LevelN true n12_T 5 n12_d5 := n12_l5_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 6 := lowSearch n12_B n12_l5 (by decide +kernel)

def n13_T : Nat := 0x1afa1afa1afa1afa
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[(n13_T,[])],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000]
def n13_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 1 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d4_0 := Packed.states n13_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 3) rfl rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 5 := lowSearch n13_B n13_l4 (by decide +kernel)

def n14_T : Nat := 0x1bba1bba1bba1bba
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0x3333333333333333,5,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n14_B n5_B n5_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[(n14_T,[])],[[],[2]],[1,3,4,5,7,8,9,11,12],[0,2,6,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,0x10,0x20,0x80,0x100,0x200,0x800,0x1000]
def n14_QM : List Nat := [1,4,0x40,0x400,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 2 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d5_0 := Packed.states n14_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 2 [0]) n14_cfg (LevelN_nil true n14_T 4) rfl rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 := lowSearch n14_B n14_l5 (by decide +kernel)

def n15_T : Nat := 0x2afc2afc2afc2afc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n15_B n5_B n5_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[(n15_T,[])],[[],[1]],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800,0x2000]
def n15_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 2 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d5_0 := Packed.states n15_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0]) n15_cfg (LevelN_nil true n15_T 4) rfl rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 := lowSearch n15_B n15_l5 (by decide +kernel)

def n16_T : Nat := 0x8380838083808380
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[(n16_T,[])],[[],[1]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [0x80,0x100,0x200,0x8000]
def n16_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 1 4095 4 12 4096 (mkRep 12 4) (2^(4*12)-1) n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d4_0 := Packed.states n16_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 0 []) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 := lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0x88b088b088b088b0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[(n17_T,[])],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [0x10,0x20,0x80,0x800,0x8000]
def n17_QM : List Nat := [1,2,4,8,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d4_0 := Packed.states n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 := lowSearch n17_B n17_l4 (by decide +kernel)

def n19_T : Nat := 0x88fa88fa88fa88fa
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[(n19_T,[])],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x800,0x8000]
def n19_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d3_0 := Packed.states n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 0 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 := lowSearch n19_B n19_l3 (by decide +kernel)

def n21_T : Nat := 0xaad8aad8aad8aad8
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[(n21_T,[])],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,0x10,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,4,0x20,0x100,0x400,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d4_0 := Packed.states n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 0 []) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 := lowSearch n21_B n21_l4 (by decide +kernel)

def n22_T : Nat := 0xaadcaadcaadcaadc
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[(n22_T,[])],[[]],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,0x10,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,2,0x20,0x100,0x400,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 1 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d4_0 := Packed.states n22_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 0 []) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 := lowSearch n22_B n22_l4 (by decide +kernel)

def n25_T : Nat := 0xbdfcbdfcbdfcbdfc
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0xff00ff00ff00ff00,5,[1,2,0],true)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n25_B n1_B n1_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[(n25_T,[])],[[],[1]],[2,3,4,5,6,7,8,10,11,12,13,15],[0,1,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x100,0x400,0x800,0x1000,0x2000,0x8000]
def n25_QM : List Nat := [1,2,0x200,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 2 15 12 4 16 (mkRep 4 12) (2^(12*4)-1) n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d5_0 := Packed.states n25_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 2 [0x2e0]) n25_cfg (LevelN_nil true n25_T 4) rfl rfl (by decide +kernel)
def n25_d5 : List (List Nat) := n25_d5_0
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := n25_l5_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 := lowSearch n25_B n25_l5 (by decide +kernel)

def n26_T : Nat := 0xeac8eac8eac8eac8
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[(n26_T,[])],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n26_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d3_0 := Packed.states n26_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 0 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 := lowSearch n26_B n26_l3 (by decide +kernel)

def n31_T : Nat := 0x8888b3b08888b3b0
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xff00ff00ff00ff00,5,[4,2,1,0],true),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xffff0000ffff,4,[2,0,3,1],false),(0xf0f0f0f0f0f0f0f,5,[0,4,1,3],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n31_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 8) n31_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n16_B n16_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[(n31_T,[])],[[]],[4,5,7,8,9,12,13,15,19,23,27,31],[0,1,2,3,6,10,11,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [0x10,0x20,0x80,0x100,0x200,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n31_QM : List Nat := [1,2,4,8,0x40,0x400,0x800,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 5 6 1048575 12 20 1048576 (mkRep 20 12) (2^(12*20)-1) n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[6,7,8,9,3,1,2,0,4]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d3_0 := Packed.states n31_I wBank 9 1 [0x360a03e68]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
def n31_d4_0 := Packed.states n31_I wBank 9 4 [0x1683e632e0a03e5c,0x6c1412cd81f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 1) (nx := n31_x3) (decHints n31_P 3 [0]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxHeartbeats 0 in
theorem n31_len4 : 4 = n31_d4.length := by decide +kernel
def n31_d5_0 := Packed.states n31_I wBank 9 4 [0xecc63f140fc3e3e,0x6c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 := levelStep_fast (nl := 4) (nx := n31_x4) (decHints n31_P 9 [0x432130210]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
def n31_x5 := toC16 n31_d5
set_option maxHeartbeats 0 in
theorem n31_len5 : 4 = n31_d5.length := by decide +kernel
def n31_d6_0 := Packed.states n31_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := levelStep_fast (nl := 4) (nx := n31_x5) (decHints n31_P 14 [0x65836542146570]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 := lowSearch n31_B n31_l6 (by decide +kernel)

def n32_T : Nat := 0x8bf3fbf08bf3fbf0
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0x5555555555555555,6,[2,1,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x1111111111111111,5,[2,3,4],false),(0xffff0000ffff0000,6,[3,2,1,0],true),(0xaaaa0000aaaa0000,5,[2,3,1],true),(0xff00ff00ff00ff00,5,[4,2,1,0],true),(0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false),(0x2222222222222222,5,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n32_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 1) n32_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 17) n32_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 1) n32_B n5_B n5_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[(n32_T,[])],[[]],[4,5,6,7,8,9,11,12,13,14,15,16,17,20,21,22,23,24,25,27,31],[0,1,2,3,10,18,19,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000]
def n32_QM : List Nat := [1,2,4,8,0x400,0x40000,0x80000,0x4000000,0x10000000,0x20000000,0x40000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 8 9 2047 21 11 2048 (mkRep 11 21) (2^(21*11)-1) n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[2,0,1,5,3,4,7,10,11,12,13,18,56,9,14,15],[16,25,31,17,22,23,24,26,29,30,37,40,42,51,52,53],[62,19,20,21,27,28,33,35,38,39,57,60,86,32,34,41],[43,44,45,46,47,48,49,54,55,58,59,61,64,77,36,6],[50,63,66,68,72,75,82,83,87,90,65,67,69,70,71,73],[74,76,78,79,80,81,84,85,88,89,91,92,93,94,95,96]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d4_0 := Packed.states n32_I wBank 9 6 [0xe03e6d3c164f456,0x138f62c2b0e0f65c,0x643e118767b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 0 []) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxHeartbeats 0 in
theorem n32_len4 : 6 = n32_d4.length := by decide +kernel
def n32_d5_0 := Packed.states n32_I wBank 9 54 [0x158ca592b0e0b25c,0x130bc3b2c978b22c,0xe03e7c1c42cb859,0x7cb8380f854f810,0x7d7a5e4687cbcbc,0x1983e5c868fa183e,0x1d89a1f271903e4e,0x7c58153b0403e2c,0x1b83e7a2f2f83e5c,0x403e4c370ec3e15,0x1f0ac7b1f07cda5e,0xfa1c3e3e0a8ac23,0x1908e4e3311cb90f,0x1389a47272fc8e5c,0x19c9c8e009589a01,0x1b4b7111bc405e4d,0x23c2a570823cae38,0xec971217841804f,0x805867468809ec1,0x80da4f101e89e10,0x19a285c898dc9a2f,0x13cc82c2399a2a5c,0x8b0f420c2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 := levelStep_fast (nl := 6) (nx := n32_x4) (decHints n32_P 14 [0xb3b0a987a2b9872b,0x73]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxHeartbeats 0 in
theorem n32_len5 : 54 = n32_d5.length := by decide +kernel
def n32_d6_0 := Packed.states n32_I wBank 9 88 [0x7cbc380f970b23e,0x7c545e3287cbc23,0x178761f2f07c585e,0x54bc100f9783e4c,0x17846472f1f07c1f,0xb0bc4715178ca47,0x4585e11804bc47,0x178024c2f0ec025e,0xb0bc23339782001,0xe0105d1c090ba67,0x4607f171f8e0405d,0x40705f8d0fe323f,0x23c7f1b1f8e02a5f,0x40485f600fe383f,0x1687e191f8902a5f,0xfc343f370fc9c3f,0xfc40082e9f47f1d,0x80be701f9bc7ec1,0xec404f100b0be23,0xb0aebc1f840404f,0x2f47e8d1f8b07e23,0x40af1e1f9944657,0x1987a661fc7c7e65,0x15cc82f320fc463f,0x13e403f5f8fc582a,0x1347e4d1613e422c,0x54ae101615c9a2f,0x1309e7a1faf87e2c,0xfd843f1d8549e3b,0xfc903f081309e8e,0x48c7e491f9b47f22,0x2483f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 54) (nx := n32_x5) (decHints n32_P 223 [0x3b0a9870002b1122,0xc0b08b5b4b1e02b0,0xb5ab509b18c7c176,0xdbac0b09c9cb6b8b,0x12deb6b7b0b4beba,0xbc50002211dbcb5b,0xfb230fcc2bc553d,0xc34d50c50ec3ddc5,0x22154030105d5351,0x25b8d4b7d3126d41,0xfbd9dbd12ad9d211,0x2c5412350f4ad40,0xcd3c52c04c3c214,0x1b41218b4cdd3c53,0x21fb9b12fc6c3c0b,0xc0d333dcab33fded,0xcbb41b1b21ec0df,0x219ccb44c6b45d4d,0xf21db1b1cdac1b,0x405c1221eb300f1c,0x41b21dd40f8d7b3]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
def n32_x6 := toC16 n32_d6
set_option maxHeartbeats 0 in
theorem n32_len6 : 88 = n32_d6.length := by decide +kernel
def n32_d7_0 := Packed.states n32_I wBank 9 17 [0xf8023e238f83e3e,0x87e241f8e07e67,0xfc463f100fc103f,0xec7e2c1f8a87e65,0x2a3f080fc983f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 := levelStep_fast (nl := 88) (nx := n32_x6) (decHints n32_P 492 [0xe07003e12b6e1211,0x558b5b554b3ba988,0xae01e26c6e21110b,0x2e15e5ab9b8c7c5,0x6b33bb9e01e123e1,0x202e2355ac9c55cb,0x603060601e21111e,0x7005e5eb33db5050,0xb000602621210100,0x333d00bc02d07b07,0x261ecdcfb4430fcc,0x4d330c0007b11022,0xd007b060005d441c,0x2321210130007d6,0x4ad009d338d30300,0xbd0c031102226134,0x3c442c0050fcc,0x222514c0003002d6,0x32cddfbcd1c04110,0xc00bc005053e01b3,0x840d4fdedfc00404,0xc000f0dbbb21217c,0xf4410f60f5c33fc0,0x31338c95c3370ff0,0x370f01f030232121,0x411f380f33360f33,0xf21f301132223134,0x4441e390f3003331,0xa0f1e39ba51f41f3,0x5c330cc61f012213,0xf81f44471f20f90f,0xcedeb6bab3ba1f91,0x154bc0fb0f3a0f35,0xfd41c0b1f05cb212,0xd1e41dc1f3310f44,0xfbd1f01221d0f41,0x55b41de1f3320f44,0x158b4e0f4441d59c,0xc0f1f06ddc5ac212,0x20f12f02f10f0d42,0x1e4344e0f4b0f80f,0x30322f0113222513,0x5350b434442f332f,0x44434d0fc0f37dec]) n32_cfg n32_l6 n32_len6 rfl (by decide +kernel)
def n32_d7 : List (List Nat) := n32_d7_0
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := n32_l7_0
def n32_x7 := toC16 n32_d7
set_option maxHeartbeats 0 in
theorem n32_len7 : 17 = n32_d7.length := by decide +kernel
def n32_d8_0 := Packed.states n32_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l8_0 : LevelN true n32_T 8 n32_d8_0 := levelStep_fast (nl := 17) (nx := n32_x7) (decHints n32_P 44 [0x21281212172122b1,0x5b04b03b0a021219,0x49b8c7c6c0b8b040,0x6b44bbab4]) n32_cfg n32_l7 n32_len7 rfl (by decide +kernel)
def n32_d8 : List (List Nat) := n32_d8_0
theorem n32_l8 : LevelN true n32_T 8 n32_d8 := n32_l8_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 9 := lowSearch n32_B n32_l8 (by decide +kernel)

def n34_T : Nat := 0xaac8eac8aac8eac8
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,14,30)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0xffff0000ffff,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n34_B n26_B n26_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[(n34_T,[])],[[]],[3,6,7,9,11,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,8,10,12,16,17,18,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n34_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 1 2 131071 15 17 131072 (mkRep 17 15) (2^(15*17)-1) n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[0]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d5_0 := Packed.states n34_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 1 [0]) n34_cfg (LevelN_nil true n34_T 4) rfl rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 := lowSearch n34_B n34_l5 (by decide +kernel)

def n35_T : Nat := 0xaeeef5f0aeeef5f0
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,0,8),(4,1,17)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0xcccccccccccccccc,6,[0,4,2,3],false),(0x5555555555555555,6,[1,2,3,4],false),(0xff00ff00ff00ff00,6,[1,4,2,0],true),(0xf0f0f0f0f0f0f0f,5,[4,1,3,0],false),(0x3333333333333333,5,[0,2,3,4],false),(0x4444444444444444,5,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n35_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 2) n35_B n5_B n5_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[(n35_T,[])],[[]],[4,5,6,7,8,10,12,13,14,15,17,18,19,21,22,23,25,26,27,29,31],[0,1,2,3,9,11,16,20,24,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def n35_QM : List Nat := [1,2,4,8,0x200,0x800,0x10000,0x100000,0x1000000,0x10000000,0x40000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 6 7 2047 21 11 2048 (mkRep 11 21) (2^(21*11)-1) n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[0,1,2,5,7,3,4,8,9]]
def n35_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n35_d5_0 := Packed.states n35_I wBank 9 1 [0x11c37]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 0 []) n35_cfg (LevelN_nil true n35_T 4) rfl rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
def n35_d6_0 := Packed.states n35_I wBank 9 3 [0x983f360fce23d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := levelStep_fast (nl := 1) (nx := n35_x5) (decHints n35_P 8 [0x4206001e3]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
def n35_x6 := toC16 n35_d6
set_option maxHeartbeats 0 in
theorem n35_len6 : 3 = n35_d6.length := by decide +kernel
def n35_d7_0 := Packed.states n35_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_0 : LevelN true n35_T 7 n35_d7_0 := levelStep_fast (nl := 3) (nx := n35_x6) (decHints n35_P 17 [0x1e21e046e0ce12e0,0x1e28575]) n35_cfg n35_l6 n35_len6 rfl (by decide +kernel)
def n35_d7 : List (List Nat) := n35_d7_0
theorem n35_l7 : LevelN true n35_T 7 n35_d7 := n35_l7_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 8 := lowSearch n35_B n35_l7 (by decide +kernel)

def n36_T : Nat := 0xeac8f3c0eac8f3c0
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,4,3,1],false),(0xff00ff00ff00ff00,5,[4,1,0,2],true),(0xffff0000ffff0000,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n36_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 8) n36_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 16) n36_B n26_B n26_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[(n36_T,[])],[[]],[6,7,8,9,12,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,10,11,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [0x40,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n36_QM : List Nat := [1,2,4,8,0x10,0x20,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 3 4 65535 16 16 65536 (mkRep 16 16) (2^(16*16)-1) n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[2,4,5,6,7,0,1]]
def n36_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n36_d4_0 := Packed.states n36_I wBank 9 4 [0x16920082b240185a,0x9104159220c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 0 []) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxHeartbeats 0 in
theorem n36_len4 : 4 = n36_d4.length := by decide +kernel
def n36_d5_0 := Packed.states n36_I wBank 9 4 [0xdc183b488f9203e,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 := levelStep_fast (nl := 4) (nx := n36_x4) (decHints n36_P 10 [0x4231043021]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5 : List (List Nat) := n36_d5_0
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := n36_l5_0
def n36_x5 := toC16 n36_d5
set_option maxHeartbeats 0 in
theorem n36_len5 : 4 = n36_d5.length := by decide +kernel
def n36_d6_0 := Packed.states n36_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_0 : LevelN true n36_T 6 n36_d6_0 := levelStep_fast (nl := 4) (nx := n36_x5) (decHints n36_P 8 [0x463521]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6 : List (List Nat) := n36_d6_0
theorem n36_l6 : LevelN true n36_T 6 n36_d6 := n36_l6_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 := lowSearch n36_B n36_l6 (by decide +kernel)

def n37_T : Nat := 0xc0f3eaf3ea33ea00
def n37_R : List Nat := [0,1,2,3,4,5]
def n37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,0,16),(5,0,32)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,9,[2,1,3,5,4],false),(0xf0f0f0f0f0f0f0f0,8,[1,0,5,4,3],false),(0xa0a00000a0a00000,5,[3,5,1],true),(0x5555555555555555,7,[2,1,5,4,3],false),(0x202020202020202,5,[3,4,5],false),(0xa0a0a0a0a0a0a0a,6,[3,1,4,5],false),(0xffff0000ffff,7,[2,3,0,5,1],false),(0x50505050,4,[1,3,4],false),(0xffff00000000,5,[3,1,0,2],true),(0x50500000,3,[1,3],true),(0xaaaaaaaa00000000,5,[4,3,1,2],true),(0x555500005555,5,[2,1,5,3],false),(0xcccccccccccccccc,6,[2,3,0,5,4],false),(0xcccc0000cccc,4,[2,3,0,5],false),(0x2020202020202020,5,[3,4,5],false),(0x5050505050505050,5,[1,5,4,3],false),(0x5050000050500000,4,[3,5,1],true),(0x55005500550055,4,[5,2,4,1],false)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n37_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n35_B n35_L (by decide +kernel)
  · exact mkSlice (w := 21) n37_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 1) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n37_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 32) n37_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 20) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 33) n37_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 2) n37_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 2) n37_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 5) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 20) n37_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n19_B n19_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(3,[(0,0,1)]),(6,[(0,0,4)]),(1,[(0,1,4)]),(0,[(0,0,1),(1,2,3)]),(0,[(3,3,4)]),(6,[(3,1,3)]),(0,[(3,3,4),(3,2,3)]),(0,[(3,3,4),(3,2,3),(0,0,1)]),(6,[(3,1,3),(0,0,4)]),(3,[(1,2,4)]),(0,[(3,3,4),(3,1,2)]),(0,[(3,3,4),(1,1,2)]),(0,[(3,3,4),(1,1,2),(0,0,1)]),(14,[]),(15,[]),(6,[(3,0,4)]),(0,[(3,3,4),(0,0,1)]),(0,[(3,3,4),(0,0,1),(1,5,6)]),(0,[(3,3,4),(2,2,5)]),(0,[(3,3,4),(1,2,5)]),(0,[(3,3,4),(1,1,5)]),(16,[]),(0,[(0,3,4)]),(0,[(0,3,4),(3,2,3)]),(0,[(2,2,3),(2,4,5),(3,2,3)]),(17,[]),(0,[(3,2,3),(0,0,1),(0,3,4)]),(0,[(0,3,4),(1,2,3)]),(3,[(1,1,4),(1,2,4)]),(3,[(0,0,1),(1,1,4),(1,2,4)]),(3,[(0,0,1),(1,2,4)]),(0,[(0,3,4),(2,2,5)]),(3,[(2,1,4)]),(3,[(2,1,4),(0,0,1)]),(0,[(0,3,4),(2,2,5),(1,1,2)]),(3,[(1,1,4)]),(3,[(0,0,1),(1,1,4)]),(0,[(0,3,4),(2,2,5),(0,0,1)]),(6,[(2,1,2),(0,0,4)]),(6,[(2,1,2)]),(0,[(0,3,4),(1,2,5)]),(0,[(0,3,4),(1,1,5)]),(0,[(3,1,2),(0,3,4)]),(0,[(1,1,2),(0,3,4)]),(0,[(1,1,2),(0,3,4),(0,0,1)]),(6,[(3,0,4),(2,1,2)]),(0,[(0,3,4),(0,0,1)]),(0,[(0,3,4),(0,2,5),(0,0,1)]),(0,[(0,3,4),(0,2,5)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(0,[(0,2,3)]),(0,[(0,0,1),(3,2,3)]),(0,[(3,2,3),(2,2,3)]),(0,[(1,2,3),(0,2,3),(2,5,6)]),(0,[(0,2,3),(1,2,3)]),(0,[(0,2,3),(3,2,3)]),(0,[(3,2,3),(2,4,5),(0,0,1)]),(1,[(1,2,4)]),(0,[(1,1,3),(3,2,5)]),(0,[(1,1,2),(2,3,5)]),(0,[(3,0,1),(3,2,3)]),(0,[(3,2,3),(2,4,5),(3,0,1)]),(0,[(3,2,3),(1,1,5),(3,0,1)]),(0,[(0,2,3),(0,0,1)]),(0,[(0,0,1),(2,3,5),(3,2,3)]),(0,[(3,2,3),(2,4,5)]),(0,[(3,2,3),(1,4,5)]),(0,[(3,1,3),(1,2,5)]),(0,[(3,2,3),(1,1,5)]),(1,[(3,2,4)]),(0,[(2,2,3)]),(1,[(3,2,4),(2,3,5)]),(0,[(3,1,3),(2,2,5)]),(0,[(0,0,1),(2,2,3)]),(0,[(2,2,3),(3,0,1)]),(0,[(2,2,3),(2,4,5),(3,0,1)]),(0,[(2,2,3),(2,4,5),(0,0,1)]),(0,[(2,2,3),(1,1,5),(0,0,1)]),(0,[(2,2,3),(0,0,1),(1,5,6)]),(0,[(2,2,3),(2,4,5)]),(0,[(1,1,3),(0,2,5)]),(0,[(2,2,3),(1,1,5)]),(0,[(1,2,3),(0,0,1),(2,5,6)]),(0,[(1,2,3),(3,1,5)]),(0,[(3,0,1),(1,2,3)]),(0,[(1,2,3),(3,0,1),(2,5,6)]),(0,[(0,0,1),(2,3,5),(1,2,3)]),(0,[(0,2,3),(3,1,5)]),(0,[(0,2,3),(1,1,5)]),(0,[(0,2,3),(1,1,5),(0,0,1)]),(0,[(3,0,1),(0,2,3)]),(0,[(3,2,4)]),(0,[(1,1,2),(2,4,5)]),(0,[(0,0,1),(3,2,4)]),(0,[(3,2,4),(2,3,5)]),(0,[(3,2,4),(1,1,5)]),(0,[(0,2,4)]),(0,[(0,2,4),(2,3,5)]),(0,[(0,2,4),(2,3,5),(0,0,1)]),(0,[(0,2,4),(1,1,5)]),(0,[(0,2,4),(1,1,5),(0,0,1)]),(0,[(0,2,4),(0,0,1)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(3,1,4)]),(6,[(3,1,3),(3,0,4)]),(0,[(3,1,4),(2,3,5)]),(0,[(3,1,4),(2,2,5)]),(0,[(3,1,4),(1,2,5)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2),(1,1,2)]),(0,[(0,0,1),(1,1,2)]),(0,[(3,1,2),(2,3,5)]),(0,[(1,1,2),(0,3,5)]),(0,[(1,1,2),(0,4,5)]),(0,[(0,0,1),(2,3,5),(1,1,2)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,1),(2,3,5)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[(n37_T,[])],[[]],[9,11,13,14,15,16,17,20,21,25,27,29,30,31,32,33,36,37,38,39,41,43,45,46,47,48,49,52,53,54,55,62,63],[0,1,2,3,4,5,6,7,8,10,12,18,19,22,23,24,26,28,34,35,40,42,44,50,51,56,57,58,59,60,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x4000000000000000,0x8000000000000000]
def n37_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x400000000,0x800000000,0x10000000000,0x40000000000,0x100000000000,0x4000000000000,0x8000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 135 136 2147483647 33 31 2147483648 (mkRep 31 33) (2^(33*31)-1) n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[4,2,5,7,1,3,10,11,0,9,12,13,16,6,8,15],[28,14,27,39,35,17,19,29,127,72,66,64,84,23,125,136],[86,50,148,137,149,65,138,140,141,146,169,187,124,85,142,145],[147,170,171,172,173,176,184,189,190,191,196,214,49,53,97,132],[139,150,151,156,159,160,162,175,178,182,207,209,218,220,222,71],[43,143,144,152,155,157,158,161,164,165,166,168,174,179,181,185],[188,192,193,195,197,200,201,208,211,212,213,217,108,297,478,480],[38,153,154,163,167,177,183,186,194,206,221,223,224,232,234,298],[299,308,363,381,465,479,503,117,44,42,22,204,205,210,215,216],[219,225,226,73,67,228,237,261,280,300,311,314,315,322,323,345],[362,367,379,383,397,434,436,453,457,463,464,473,475,476,63,180],[199,202,203,227,229,233,235,236,238,243,252,266,277,295,296,301],[302,305,306,307,316,317,318,319,320,325,330,331,332,336,340,342],[346,354,355,360,361,364,366,369,370,371,376,390,398,403,404,411],[414,421,440,443,445,455,456,466,467,468,474,477,484,509,540,106],[82,198,52,230,231,239,240,242,247,248,249,250,253,263,265,270],[272,281,282,283,289,291,293,294,303,304,310]]
def n37_d3_0 := Packed.states xRoots6 wBank 9 1 [0x4f0c000e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 0 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
def n37_d4_0 := Packed.states xRoots6 wBank 9 15 [0x7a80120116ce8,0x4001d2020306808,0x21e00e0130cd8018,0x1248147800800c,0x1253c18a00051e,0x324002631c8f001,0x1800019100686000,0x3ce80c0005e7400c,0x298e6922e09e000,0x13c3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 := levelStep_fast (nl := 1) (nx := n37_x3) (decHints n37_P 4 [0xe4c1e51f]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxHeartbeats 0 in
theorem n37_len4 : 15 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 15) (nx := n37_x4) hs n37_cfg n37_l4 n37_len4 rfl
def n37_d5_0 := Packed.states xRoots6 wBank 9 48 [0x39089d0361c844e8,0x442e740e42e5c008,0x181c040000aa0010,0x1808000104aa00,0xb65e00800010526,0x2e804000e0293001,0x4e5d498005d0b8b6,0x424020003d28004,0x3f1e21201000149,0x75048b6550080,0x48040063a50120c,0x3a82402001f921,0x5ce93405cb9094a0,0x41d022173a4d0110,0x2173a9d0300885ce,0x4a42e5c24c225504,0x17079f0026305cf0,0x5c14789fc2e5c800,0x60b9532a0b970000,0x30681c0400504e,0x292106808000f4a,0x100074748340400,0x388c00c1c0200222,0x8000a4441c02001,0x1808001304a820e0,0x48880c040007a300,0xa0f46006020002,0x3e0045b001f00200,0x20003d280106000,0x20019c1498074]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 := n37_g5 (decHints n37_P 21 [0xc8c5e0b0e4c51f00,0xbc51f50f51fbc8cb,0xbcc4c51f8c51f]) (by decide +kernel)
def n37_d5_1 := Packed.states xRoots6 wBank 9 43 [0x2b4c00400051a530,0x280005260020002a,0x603a020002921012,0x303d2801250e47,0x5180001874748340,0x320005480c000607,0x18001d41800018f8,0x1603068001e850a0,0x6860007500c003a3,0x418001b40e619340,0x14da01860006d03,0x2e800c42e83000,0x28f864860007c4b0,0x506000cb36830006,0x2f079d01d0c000e,0x28ba000fc1e7500,0xa3a4e600349f092,0x52001f828e3000bc,0x5050864581c9e003,0x60d0103d062183c9,0x28b601808746380,0x63581a18031ccc5,0x1c03040e8c701860,0x72b830502b92a5c2,0x13c1e570605]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_1 : LevelN true n37_T 5 n37_d5_1 := n37_g5 (decHints n37_P 41 [0xd71f0b61f51f3ddc,0xf4dbc8cec4d6cec4,0xb7c5d5dccecd4f50,0xb0b9cdcd4f9c0b0,0xe4f4d3de4fbc8c7c,0x7c60f5d60fec]) (by decide +kernel)
def n37_d5 : List (List Nat) := (n37_d5_0 ++ n37_d5_1)
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := (LevelN_append n37_l5_0 n37_l5_1)
def n37_x5 := toC16 n37_d5
set_option maxHeartbeats 0 in
theorem n37_len5 : 91 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 91) (nx := n37_x5) hs n37_cfg n37_l5 n37_len5 rfl
def n37_d6_0 := Packed.states xRoots6 wBank 9 48 [0xa50361c800f8,0x6c000084528090d8,0x4ea1b068027c0,0x27500002cd3a9980,0x1743914974390084,0x402e872112a87211,0xf8010e4007c0e4,0x404802113a804004,0x2114a02402000052,0x1f0010b974020000,0x10042e7c0000217,0x89800c040000a60,0x800014e00400008,0x4008000104a70070,0x4094e00e00008193,0x174ce00974000081,0x13e1a0012e802cf,0x345d00004f824000,0x7000026d0c800013,0x23c2e88200009f00,0x2340303800028d00,0x4f8018000209,0x27509400013a86e,0x284200009d414000,0x268800ba11000027,0x22f3e00001051f,0x830ea21804ba00,0x34013e002772f028,0x10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 := n37_g6 (decHints n37_P 35 [0xc08c04c0000e4c5b,0xc1b050f08c1e08cb,0xcc3d6cdccc0050fb,0x3ddcccd4ff20dfdc,0]) (by decide +kernel)
def n37_d6_1 := Packed.states xRoots6 wBank 9 48 [0x945806070100516,0x401051ec0301004,0x4a2c0303804108b0,0x600880ce01804100,0x2972b802962b81,0x8ac9e070042a67,0x1c982f1742d4c174,0x20040a6700c28013,0x1e7e34c6f690de1,0x1f80400051ea0200,0x6c7e498fcd51bda8,0x2001d4f80c000be2,0x389c0082e1c3e00,0x38094e00e0200,0x1c3e090000e1f002,0x343200070da2e800,0x800387c038001c3,0x6000e1f03c0e1744,0x70ea1280038750d,0x75084001c3a82800,0x1c051f42200070,0x204f8000bc387c0,0xf3e85c172e4040,0x1a62e00028f31700,0xa41e7d00c8029,0x64292ec0029051e6,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_1 : LevelN true n37_T 6 n37_d6_1 := n37_g6 (decHints n37_P 25 [0x653f18b3ddccce4f,0xf6c08b61f8b8b61f,0x5d0b6cec4d071f71,0xb6c]) (by decide +kernel)
def n37_d6_2 := Packed.states xRoots6 wBank 9 48 [0x2002521201044e9,0x240200025290901c,0x20cf941008007c8,0x67504890003a4040,0x42400079d412000c,0x1f8bb090001475,0x2e74848040018250,0x4904020025212010,0x53a824020020d290,0x41220800e9090025,0x487855848001e3a,0x5200156121b800e9,0x380055848001b3a9,0x3f1d6120031cea9,0x1ae4db58004d8480,0x6c1766801000f900,0x2e5c808e8003e400,0x9d20018844ea088,0x3190002265974001,0x222f3a41c000899,0x89960097844ea00,0x290035c2265b5800,0x45b0759a0040008a,0x4008e80008a52000,0x2173a40400180452,0x44e90885ca90104,0x558003c113a88200,0x4c0ab1e044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_2 : LevelN true n37_T 6 n37_d6_2 := n37_g6 (decHints n37_P 40 [0xc81f70f60f6c9c7c,0x70f73f63f060f9c7,0x4f0b80f73f63f91f,0xa1f0b1110b0b80ff,0xa0f090f90fb1ff4f,0x50fb1f0ba1f0b0]) (by decide +kernel)
def n37_d6_3 := Packed.states xRoots6 wBank 9 48 [0x699563700044e9,0x102e5c80036113a8,0x1805cf80b9d4ba2,0x4ea7c00928173e00,0x3e40e000b9f2000b,0x20b9d4f80005c12,0x1c2e7c0082f313e0,0x71e9724e0b972023,0x783e400d92e42,0x26202000c4f801,0x200011310183404,0x720d038080094834,0x4b68005c80800513,0x402001f23201000d,0x4d3107008006c83,0x4c089880c0400,0x780100026094a404,0x7804003e40400199,0x200078f80036cb91,0x40400464043c2e40,0xc040004a320303,0x2501000e96e000b9,0x367c05004003a4,0x3a44202001d2020,0x6020001519010880,0x1f20200014128c81,0x4c80800749489c00,0xf3e0ec02001d2,0x10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_3 : LevelN true n37_T 6 n37_d6_3 := n37_g6 (decHints n37_P 69 [0x83f90fb0f0b0bc1f,0xbe1fd1fa0fb0fb0f,0x93fb0f83f00bf1f0,0xc7d6d0bfc02f0b0b,0xf9d12f9d0b6c8df,0xa3fccad8d0bad9dc,0x22f0e0baddcfcd0f,0x6c6c47f0e0b02f0b,0xb7c0bd1f0b6c32f,0xf0b0b22fa3f0b6d,0xbe]) (by decide +kernel)
def n37_d6_4 := Packed.states xRoots6 wBank 9 48 [0x2001e27f01000f9,0x28f101000147c94c,0x681c04004a404000,0x472001f2dd001721,0x1929000c40c7c00,0x18a27c8340e00,0x63646400031b2,0x6000060982529070,0xf018f8000cc0c7,0x4000646478062e40,0xc000604a320303,0x31d22500018e9,0x18e90006c0c7c050,0x408800063a442000,0x6051f2000303cf,0x1e75378005c80,0x1a2ec5000051d628,0x48b9070004065801,0x179d2004b156009,0x400858012e558400,0x34000f3a8060d03,0x1d1560d00028eb,0x126580c1c0036c,0x532c1c002e1b40e0,0x60e00028db070002,0xba01800260942,0x159660015936d4,0x1be1e2e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_4 : LevelN true n37_T 6 n37_d6_4 := n37_g6 (decHints n37_P 68 [0xb7db3f3d6ce1f6c,0xfd0f0b7d42fbdd0f,0xbf1f0b0b71fc3fc0,0xde0f0b0d0e0b9c0,0xfedddddcd0b52f0b,0xedcd6c72ff20df62,0xb0bcbd3f0bf20df,0x6d92ffdfc82f1f4f,0xd4ffddd8d7d82fcd,0xfd4f12f57f6bf9d,0xadfdc]) (by decide +kernel)
def n37_d6_5 := Packed.states xRoots6 wBank 9 48 [0x3a99800ba0f0f0ba,0x680614001963c9a1,0x300028db018001e6,0x400748946e003a40,0x1d2009a972141b,0x2b0a1a80074894d4,0x2996d500156009b1,0x2108003675050000,0x526002e844000d9d,0x6d4e000558026e55,0x745b00174000283c,0x5074000f3a830002,0x51f200051a4f,0x28eb39800147cb8,0x7581c002f3a43a00,0x72007095607000fc,0x326c189a2ec9e002,0x43c5d030564d82c8,0x390c9b218109b21,0x614061964304936,0x6014cb018301e6d0,0x242f8300c2e8280,0xc0ee5e051364786,0x2b4c864ab0b0e8af,0x760c9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_5 : LevelN true n37_T 6 n37_d6_5 := n37_g6 (decHints n37_P 68 [0x4f82feda3fa2fd4f,0x4f22fb2f1c1fd0fd,0x7f47f5d67f70f4df,0xf15f05f7bf81f5d7,0xd30df7bfd3f72f32,0xbf92fe3fd30df7bf,0xf0f7bff0fb2fa2f7,0xf7bf25f01fc2fe0f,0xd0bd2f0bbdd4fd2,0x2fc2f0b00ff2fe2f,0x70df00ff2f01f0be,0xf6b45f35f45f35f8,0x6bb30d]) (by decide +kernel)
def n37_d6_6 := Packed.states xRoots6 wBank 9 48 [0x1b190649b0c8c4ba,0x717419199740e0c9,0x192ac4a192ac321,0x843255864365d05,0x2b0c83cba11064ab,0xc1a070120e762d1,0x2051ce0d0103cee0,0x46b80874578340,0x35c1c022e1bc0307,0x209825070700814,0x28d7018081e6f00c,0x7378423d23c06020,0x47e01060be010141,0x349ec1d0103cee9c,0x6f0e808147380814,0x68181e774ec6f9d0,0x606079bc061d15e0,0x317d3c1f9903780,0x641a26c34312e830,0x5068665d038344d8,0xab12868ab0d078b,0xd1561a0d974140d,0x340f2e8441a2ac42,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_6 : LevelN true n37_T 6 n37_d6_6 := n37_g6 (decHints n37_P 43 [0xd7d03f6d11ffc03f,0xfe4f12f9de4f11f8,0x3fa3fe4fad11fc0,0xb32f22fbbd0fe4f,0xb0dbde4f55f0be0f,0x62fedf3fddcd21f0,0x8b8bf3f21f72f10f]) (by decide +kernel)
def n37_d6_7 := Packed.states xRoots6 wBank 9 48 [0xd03821070a1ac8f,0x38106b820745780c,0x700c101304a0e030,0x208051ce1d0403ce,0xa01e6717c1e5707,0xe2a11e280c15c03,0x711e951bcc00e23c,0x5d038405c3392a0,0xc4ba4e8d0ab1a27,0x340d9740e1a13634,0x2dc53d2b842342ac,0x43f0513c478508a5,0x1401e570b4625d4f,0x30683cce28028af,0x3c1a182b8063a23c,0x42d26c7c0e23d3e3,0x54b867038304f03,0xe2491e0e9f9360e,0x6c3c2b2793e0e23c,0x647978564d8b4564,0x78baa08ac8fa00a,0x210f1741e50174e3,0x94a02e5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_7 : LevelN true n37_T 6 n37_d6_7 := n37_g6 (decHints n37_P 27 [0xb0b31f8b31f31f8b,0x1614f04f04f7d3f0,0x31f11ffd8b03f82f,0x157f714f21f8b92f]) (by decide +kernel)
def n37_d6_8 := Packed.states xRoots6 wBank 9 27 [0x2b1686cba50928b9,0x1156030c13c21169,0x22b23c28a22ac4aa,0x6c0a67050564789,0x1b1593c9f0291e14,0x68442b23c422b23c,0x558850855a10365,0x60be0c0149e1121,0x186593c186517cc9,0x385e0f2b83a182b8,0x4579ccd25f0fc1e5,0x13caf1f828a71782,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_8 : LevelN true n37_T 6 n37_d6_8 := n37_g6 (decHints n37_P 28 [0x5fb2f13f3f8ba2f,0xf65f65ff0fe3f15f,0x601f0e0bc2f70b75,0xff2f0e0be2f0bd2f,0xf75]) (by decide +kernel)
def n37_d6 : List (List Nat) := (((n37_d6_0 ++ n37_d6_1) ++ (n37_d6_2 ++ n37_d6_3)) ++ ((n37_d6_4 ++ n37_d6_5) ++ (n37_d6_6 ++ (n37_d6_7 ++ n37_d6_8))))
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := (LevelN_append (LevelN_append (LevelN_append n37_l6_0 n37_l6_1) (LevelN_append n37_l6_2 n37_l6_3)) (LevelN_append (LevelN_append n37_l6_4 n37_l6_5) (LevelN_append n37_l6_6 (LevelN_append n37_l6_7 n37_l6_8))))
def n37_x6 := toC16 n37_d6
set_option maxHeartbeats 0 in
theorem n37_len6 : 411 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 411) (nx := n37_x6) hs n37_cfg n37_l6 n37_len6 rfl
def n37_d7_0 := Packed.states xRoots6 wBank 9 48 [0x9f83600004fa,0x30fa1b000027c0d8,0x60d802243f06c010,0x401041f8360b004f,0x4ba1b390027d0d,0x12f86c01a11f4e4,0x140257006885f50c,0xa3804bea3004aea,0x546083f00001519f,0x731f4e500004fa00,0x5e52000027d00002,0x3a90012f94801021,0x27d0059a57330025,0x2a5021bc0000a9,0x12f8723f0e4025f,0x480257004525f0b8,0x422004be00844ae0,0x400013e80400009f,0x200ba1c800ba1c,0x2293e85c00009f4,0x9d41200004fa000,0x200004227d048000,0x13e80001089d,0x9f40000900fa22,0x7801000027c00800,0x1031]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_0 : LevelN true n37_T 7 n37_d7_0 := n37_g7 (decHints n37_P 222 [0x6b6b4c1b77b55b0,0x6b0dbbc8c5b5b06b,0x1e21b6b50f86b56b,0x2e07151b226b1b1b,0xb1b6b01b251e0101,0x2871e06b6b1e0db1,0xc20f3111cc33111b,0xb20226b72cdccc3d,0x85227b27b27b2886,0x27b0727b1201e21b,0x3d04c6b1b000201e,0x22261f26b2021b6b,0x2205d04cec24d71f,0x7c2202226b6b26b,0x61f1bdb221bdb02,0xf9c2022208c229c,0x24d23d29c9c71f06,0xf0ec070f02220bc2,0x3f63f4e07c5d0081,0xf80f91f0070f60f7,0xb01b1bdbdb0b1fa1,0xa0f90f7e0d]) (by decide +kernel)
def n37_d7_1 := Packed.states xRoots6 wBank 9 48 [0x9f40000820fa,0x4fa00004407d0a0,0x500002353e84c000,0x200009f41000004f,0x54fa00004267d03,0x7d02c00013e80001,0x1021f40300004,0x4fa000040a7d0,0x27d07400013e80e0,0x1139f4000082,0x4030fa01004187d,0x187d004400c3e802,0x682001061f426008,0x300830fa008302a7,0x4487e00418043e80,0x9f8a60097c0200,0x7e03858027f0082c,0x802083f02c01049,0x100974020c804fa0,0x27b008025a3e83,0x2f80401021ec0301,0x27f0047a5f39c02,0x380401049fc07010,0x25f2180257214025,0x1fc0104018fc5380,0x818127f01c0206,0x2083e8dc01041f4,0xd0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_1 : LevelN true n37_T 7 n37_d7_1 := n37_g7 (decHints n37_P 103 [0xd1f83f31b0fdbc1f,0xf193ff1f0e1f13f0,0xd7d6d91ffc2fb002,0xdc0fab80f12f9d08,0xdd0f90fa1f6ba3fa,0xfdb7da0fb1f22f06,0xf1b183fb0f81f0c1,0x1bdb32f1b40df47,0xb008b3f8be0f01b2,0x91f02db1b1b221bd,0xb285f80f42fbd000,0x1fbdc3fa1f10f711,0xe70dfe0f5e042fb,0x3f1b2a0f90fe20df,0xb]) (by decide +kernel)
def n37_d7_2 := Packed.states xRoots6 wBank 9 48 [0x3e2a804be0d004ba,0x580601041ec01741,0x700820fe00820087,0x25f00410093f80,0x75004be00ba4be54,0x5010009dc8700974,0x7004be5f2a4025f0,0x4ba75804be55004b,0x97c540097c6f00,0x40133b8c0012f8e0,0x97c011009cee008,0x2ab2f910012d9100,0x6925f005565b00,0x3400974261a004fa,0x4025f09802893e8,0x6a5004be00918be3,0x15cec0097cac0097,0x12e914012b9da01,0x8025f158025f114,0x657004be56804be3,0x17cee0097caf0097,0x12f802ef2f96001,0x1e4025f120]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_2 : LevelN true n37_T 7 n37_d7_2 := n37_g7 (decHints n37_P 82 [0xb3f1b1b22050f22,0x8b8b052f0d07121b,0x1221b1b22052f0d,0x7020f221b1b22070,0x38832e01b20cd0,0x71621b1b221b710,0x2a40df1b1b22036e,0x1b2d1f1e]) (by decide +kernel)
def n37_d7_3 := Packed.states xRoots6 wBank 9 48 [0x10009dc0d08004ee,0x74025f004a05f074,0x6070049e190049e2,0x92012f80215099d,0x8544e770f8025f,0x60b009bc410097c,0x5004945f00d305f0,0x42d009740316804f,0x4086f00c025e3e,0x93780607009bc03,0x10ee1b804be01804,0x43b84a012b84a010,0xde0a004ae0a0040,0x2b8ae012f8020502,0x223f088025708402,0x714c025f3c0025f3,0x4be008bcbe00828b,0x97c011f97cb100,0x66012f964012f9e2,0x7070085f00c385f2,0xb7018b8b717204b,0x1497a294017c2e02,0x52042dc06292dc04,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_3 : LevelN true n37_T 7 n37_d7_3 := n37_g7 (decHints n37_P 141 [0xb2e1f121beddd20f,0x193f3331e1f1f111,0x2162fdd3162f1cd1,0x40df1b202f1ed71b,0x1b95f82fd3f872f6,0x82f20002221bd3f2,0xd6d520df2c95f8fd,0x2f42f7d410df10db,0x7fd119d1171b28d5,0x2ffd32f12f1e720f,0xf111b23692f72f9,0x83a3f3ad20f3111c,0x3fd0f178520f1b28,0x111b21122f21b8bc,0x402028228715b225,0x22]) (by decide +kernel)
def n37_d7_4 := Packed.states xRoots6 wBank 9 48 [0x2f14824bf038a4bf,0x95e120215e03091,0x527c22052bc161,0x7a0fef31fde43f91,0x40fc019009f7a8fe,0x3f404172f404001,0x60200024fd038080,0x1997c480017af61f,0xbd7c0fef71fc00,0x71e0fe000f17c410,0xaf1b800bd7c8f,0x2f7d0fe000d97c14,0x78fe000797c22001,0x4000e1f0000517e7,0x70fa08000387d00,0x7d00038133e81a00,0x16000e1f4000e054,0x6010fa01800387d0,0x7d00038053e8001,0x3a000e1f4070007,0xe09cfa00070127d,0x25d0b800813e800,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_4 : LevelN true n37_T 7 n37_d7_4 := n37_g7 (decHints n37_P 152 [0x57f6bf11229b8b8b,0xb227148571582727,0x67f4722b2fa2f005,0x79b564222585b715,0x77f764671224855b,0x12585b79b505f5c7,0xe3f515f379341f37,0xf8b2258a2f5b718b,0xc2f00f0f07c00b2,0xf26b0d2f25f01f1e,0x35f6b200ff2f0e2,0x5f11f003f45f226b,0x1f6b2f3f21f6b25,0x14f0225f04f031f,0x14f220221b6b6b22,0]) (by decide +kernel)
def n37_d7_5 := Packed.states xRoots6 wBank 9 48 [0x217000f9170a4bb,0x87980c5c003cc,0x4001774b001762e0,0x4014e2ec014d2ee9,0x24fb038b8007d,0x527c80052803e85c,0x17600a797602000,0x4002ec01512eea00,0x5279900525dd4,0x293ec0029021e603,0x560014824fb03800,0x584804003e424112,0x4000a9d61208000e,0x1f85dbec005d84,0x49d61203800eb,0x1065da08005d848,0x3001d61201000e90,0xeb09001f875849f,0xc24003ac240b00,0x29d61200010eb,0xceb092080075848,0x62edfa002ec24004,0x5d9a0005d801f,0x89d60200044f93a,0x6b00044267583400,0x3a00089]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_5 : LevelN true n37_T 7 n37_d7_5 := n37_g7 (decHints n37_P 173 [0xa024065f014f040,0x16b24b10a30f26b2,0x61f20b87f0b75f4b,0xf26b4a0407c007c2,0xf4b126b24b14a30,0x7f0b022a5fa5f023,0x29c22000b9bf8bf9,0xf34fa7f24f00024f,0x4bd7f20b5fc7fb7,0xfbbfa7fabf226b22,0x2121f0dfb7f6b234,0x7f00cbf060f00c7f,0xf0df4f0df0024f0e,0xf0dbf6f0df20b5f5,0xf0df100cffbf22eb,0xfef0df21cf1f7f2b,0xb5f0df1ff0df4f0d,0x101df001df201226,0x224b301df10201df,0xdf0b201df0b401df,0x1df0b0b24fc5f401,0x3cf801df02cf260,0x8f]) (by decide +kernel)
def n37_d7_6 := Packed.states xRoots6 wBank 9 48 [0x89d6000889ceb,0x44eb003f82275bf4,0x49d000113acd0000,0x600089d60200044e,0x10eb01800227582,0x5d80022053ac0011,0x364401000f922100,0x20000a6d80c88003,0x60079976f2001764,0x3e400f52ede8002e,0x300100db0100080,0x605d000800536c,0x25d948005d85c7b0,0x1f202000c0f8000f,0x5c8002e5c8080017,0x720208000f90105c,0x1000267c83404003,0x6003e404000a9f20,0x1f20301000f90102,0x10000a7c8080004,0xb43e4044e001f2,0x69f20229000f9010,0x103808007c808003,0x93e43a02001f,0x31f2020009cf901,0x79068000c7c84000,0x6099]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_6 : LevelN true n37_T 7 n37_d7_6 := n37_g7 (decHints n37_P 282 [0xfc01df02cf2b01df,0x1df08f04cf4bd01d,0xb4cf0b024f5cff0,0x111df070f005cf,0x11df00311df211df,0x11df611df2218f04,0x7cf24b6cf0d5f4b7,0x6b220a220b0b8cf4,0xb24b10a30f26b4b1,0xa5f560df380df0b0,0x21b0e6b0f40df22,0xf40a40c11df0db1e,0xa0b0b0aa000a0081,0xdf000dbf0fdb4b1a,0xb00111dfcbfad11,0xdfc2fe11df0f0f0b,0x1df0211dfe7f0d11,0x65f063f00440a0f1,0xf08cf311dfc5f1e0,0xacf221df9cf021d,0xbcf00aa421df73f0,0x8f0b28f0b0bccfaa,0xe5f54f44f023f0b3,0xf68fecfdcf58f48f,0xcf531df064f88f78,0x1df91f0b0bf5f0bf,0xf78f44f931df0083,0xb8f0ba8f98f16f06,0xd8fc8f088f54f80f,0xbbcf36f26f141df,0xfa441df2e0b441df,0x30dfccf641df0be8,0xb0ba30dfa1f01fa,0xdf741df0b6c00b6c,0xba7f0b841df0b021,0x9f0bf8f941df0e0,0xf3e0b26f06f0be5f,0xf0b19fad41df0b19,0x25fa10df0e0be41d,0x10df0e0ba10dfb1f,0x64f0b0b34f0b9cfa,0x1df58f1e0b36f16f,0xdf28f151df29f0f4,0x39f351df251]) (by decide +kernel)
def n37_d7_7 := Packed.states xRoots6 wBank 9 48 [0x31f2000a818f9,0x10f9018000c7c82c,0x48000a063e400060,0x200031f20700018f,0x9cf900018127c87,0x5500176ce1ec0006,0x1d6cf1ecd6002ec,0x65daa4005d8a0200,0x1762803800eb0017,0x2ec00ff2ed6a00,0x5d9c0005d950,0x1004ceb80000bb3,0x6a63d80040273ac0,0x3d8008c5d984005d,0x8005d958005db40,0x324000b97b000bb3,0x1d6003c176790017,0x5840007d8342000,0x20003ac2000029f6,0x550bb000c4ba0e8,0x43ec060d001f60,0x1760d03800eb0680,0x2ec00512ed6c00,0x174005cd54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_7 : LevelN true n37_T 7 n37_d7_7 := n37_g7 (decHints n37_P 166 [0xdf0049f98f551df0,0x9ff5f46f851df751,0x51dfc51df0b51df5,0x51df090f0be51dfd,0xf0851df29f061dff,0xf46f39fa0f0b161d,0xe0b0f004400440c1,0x6b204b0cb1cb1cb2,0xba079f0bcb69fa00,0x461df1a014b00a26,0x34411561df004b,0x4083fa4b106b20a0,0x244b4b0a0a26b004,0x370dfd1fd2f370df,0xf4b004bb5fa661df,0xff4f761df38f170d,0x15b5b21b6b199f89,0x26bf41df23f601df,0x4f54f4b56f44f112,0x1df56fa9f29fe5f7,0x24111151df48f1d6,0x2cf1e1e1fe2f1]) (by decide +kernel)
def n37_d7_8 := Packed.states xRoots6 wBank 9 48 [0x3b190009b19000bb,0x19d60e001360e001,0x301800267d8002a1,0x26093ac0013021f,0x7b800bb000ccba00,0x7701001763e00176,0x142a7d82c00153,0x2ec0015139d60,0xb92082c007cbe,0x43cc1600811f241,0x360b00014db05800,0x182c007980c16003,0x1e2e806000f1f40,0x785d80dbe5d80,0x86d8f07b018f0bb,0x6c0600029e603000,0x300024db0181c006,0x400043e5f2002ec0,0x10f91b800b91b,0x5589400043acd4,0x1561400010eb128,0x798000a0436c280,0x1b029f4000281,0x75be8005d800365d,0x21001562100014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_8 : LevelN true n37_T 7 n37_d7_8 := n37_g7 (decHints n37_P 219 [0xf801df1e1f1ff2f1,0xf4becf6b2251dfdc,0x1193f00f166f11b9,0xdf68f3cf111071df,0xb9fc9f1561df1351,0xfc9f761df66f1d9f,0x1df88f4be9f78fb9,0xdfe9f39f64f66fd6,0xbd7f5b5b21b6b471,0x4b6b2551df531df4,0x4a99ff4f4ba0fcf2,0x60df02f35f860df0,0x44a00411dfdbf338,0x771df2671df571df,0xb5b21b6b971dff9f,0xf49f831df18febf5,0x5f30f26b30f2771d,0x30ff9f2611dffbf4,0xf30ffc4430fa71df,0x6d4476f751df931d,0x84f851df06fc71df,0xfe9f46f16f7d156f,0xfe71df04b14ad50d,0x50df8d03fc50df86,0xa00d5f0cfa081dfc,0xfe71df281df181df,0xf1e19d11f14b181d,0x1df86f59fa8f381d,0x2f55fb50df76f128,0xdfcb5c4b4bb50df1,0xb4bb51dfb8f4b481,0xdf571df581df76f4,0x81df0af2671df581,0xf5b5b21b6b881df7,0x6b2c51dfc8f7cff7,0xf21f14b0af14b13,0x51dfd8f981df1e1c,0x1e1d]) (by decide +kernel)
def n37_d7_9 := Packed.states xRoots6 wBank 9 48 [0x22001562200014eb,0x14126d81c000536c,0x7001760007974000,0x4000a2eca6002ecf,0x558bb0e81c0075,0x76b1001760017972,0x2ece4002ec003f2,0x41275adc005dc0c0,0x17757001760013,0x600c2e966002ed64,0x5954185d8307a5d8,0xbb38030bb2a030b,0x2317661061766006,0x440c2ecac0c2ec18,0x58cc185d1e4185d9,0x60305830db1f030b,0x61f4431ec06432e,0x86d878185d00c3c,0x6c0607061b603060,0x506010eb01830126,0x185585018043ac4,0x61740c02810db0a,0x440c2acae0c2e436,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_9 : LevelN true n37_T 7 n37_d7_9 := n37_g7 (decHints n37_P 220 [0xdf3f41f1781df41f,0x1df4ba81df3341fa,0x1df820df1e51df14,0x6f510df1f4f26fb8,0x96f1e6bc81dff4f3,0xb4babf97f75f5b5b,0x69f0bf51df741df0,0x81dfc71df4b74f4b,0x841df4b6b24b1afb,0x6bf81df941df26b2,0x91dfa091df2330df,0x1d9f84f4b4ba9f01,0x330dfd0f31f330df,0xf8f0b4bbbf8bf87f,0xf4b79f0b061df09f,0xaf4b291df84f4ba9,0xf3af291df2af19f1,0xa691df1e1214591d,0x89f08f1e122f04f1,0x3af1a06b20a12af1,0xe41df24b9bff10df,0xb21591df10a4b26b,0x5bcb121b6b010a26,0x20cb791dfacb01a2,0x21b6b5b25bcb135b,0x91df991df891dfcb,0xdf47f4af4460dfa,0xdf4af891df220e46,0x2a91df5bd91dfc91,0xdf4af45af21b6b5b,0xcbd91df1f91dfc91,0xf32f5c5c4b5c5af1,0xa1df5afcbcba50d,0x1b6b5b0a1df991df,0xdf34b3d40df3a32,0xc4]) (by decide +kernel)
def n37_d7_10 := Packed.states xRoots6 wBank 9 48 [0x3b29830bb0603cba,0x217c331217c0c051,0x6242f828242bc3c2,0x901e5f088485786,0x1f5302c9f12028bf,0x740416181f89b021,0x162f4ee3e808ee5,0x3beb03f858625f12,0x3d0b144bf0681c2c,0x313e320b13e5d0b1,0x65f05826093bc1c1,0x1042c5ed647f0b0c,0x2c6fd687f0b078be,0x740616049be03038,0x4578942c578dc2c5,0x56c7f0b06cbe0a05,0x3e11058af10858af,0x6d747fae0fe16079,0xba0c8c0ba0b0bcb,0x1817c301e97c302d,0x41a2e460042f806,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_10 : LevelN true n37_T 7 n37_d7_10 := n37_g7 (decHints n37_P 92 [0xb1e5b6b5b1a1df5b,0x13f91dfcb1cb10b0,0xb0b4b1cb25b25b3,0xa1df4b6b4b6b6bcb,0xdf3a1df0b4b0b6b2,0xe0f7b004a1df4a1,0xdf68b6afbb16af8b,0x8b33b710e8b423a1,0x1b6b5b5b006b228b,0x79b5b0a40df579b0,0xb0b00a00a0b3f00]) (by decide +kernel)
def n37_d7_11 := Packed.states xRoots6 wBank 9 48 [0x3b0cad0bb27064bb,0x4976191e976520c9,0x2132ec1a192ec201,0x2c325d8642a5d86,0x3b0c810bb01864bb,0x4976070c97619029,0x2272ec32092ec3a1,0x1687a5d938b45d86,0x625f008f05fb647f,0x21ee0306808f7010,0x70681c0477834040,0x89f6d0fe022897,0xe0113e0e0117e32,0x4c087b80c04133dc,0x32f80413049de020,0x1b63f8f8045f8086,0x6f80ca44f8083c5f,0x602049be0303808,0x22bc4a022bdb83f8,0x40457808365f0500,0x28f49f01088af10,0xa0937c0e02029be,0x10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_11 : LevelN true n37_T 7 n37_d7_11 := n37_g7 (decHints n37_P 127 [0x28a1df7a1df6a1df,0xba1df2aa1df9a1df,0x1dfda1df322ca1df,0x1df0b1dffa1df2ea,0x28f03b1df1a6f21b,0xf5b8a1df23f0538f,0xf5b1df54f0bb6f44,0xf7b1dfb6f6b1dfe5,0xa1dfdcf19b058f48,0xf137af0becf10f19,0x7af1aa1df68f9b1d,0xaf78f7afbb1ab1df,0xaf64f7b1df88f0b8,0xf5bba1df531df058,0xdf831df05f5f71fc,0xf06fcb1dfbd5bca1,0x8f8af16f42fb6f9a,0xb671da1dfa8f19b9,0x50b0b5cea1dfb8f0,0xd8f135bfa1dfc8f0,0x41f3eb1df310b1df,0x1dfbb31b1df141df,0x36f26ffb1dfeb]) (by decide +kernel)
def n37_d7_12 := Packed.states xRoots6 wBank 9 48 [0x2f4c808af29138bf,0x116e020797c76011,0x40a2dc040a2fca60,0x740e023bebc3f80,0x85f00d705f3747f,0x2810af01a14af5c0,0x6860295e860595e8,0x2f4070427d4e0527,0xc5e8c40c5f1dc10,0x97e0d03818ef280,0x40627c640627c0c5,0x18be0304c127783,0x1e0317c490317a33,0xc0e0637c94062f4,0x50315e0303024df0,0x436062f828062bc4,0x578840c5795c0c5e,0x181e5f57c7f11018,0x25db787f03028bf0,0x68bb2a9b8bb371f,0x550d1767d0d17705,0xd61a2ec]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_12 : LevelN true n37_T 7 n37_d7_12 := n37_g7 (decHints n37_P 182 [0x6a1dfe8f19b441df,0xf7a1df641df0b671,0x1df0e10f0e0b3b1d,0xf0b1c1df0b510f0c,0xb0e8b0b0b741dfa2,0xb5b1df5b0ba6f0e0,0xb10bfb1dfcb1df0,0xf0941df0b2c1df7,0xdf8bf8f030dfc3f1,0xdf3c1df9af0b6b1,0xb1df9af0b6b1df03,0xb0b0b09fb2f0e0ba,0x850b4c1df3e0b8b8,0xb4c1df19f2c1df7,0x9b79b5b005d41df,0xb076c1df70c6f110,0xaaf01f41df715107,0xb19b1151dfbaf29f,0x351dfbb131251df3,0xdf715b60df39fbaf,0x3b49f79b5607551,0xb19b146f851dfd6f,0xfb51df7c6f7659f3,0x310c51df79b5a40d,0x9341fd51dfac1df1,0xf5bc1df058e51df7,0xdf7110fcc1dfe20d,0xbe20dfd6faaff51,0x161df061df]) (by decide +kernel)
def n37_d7_13 := Packed.states xRoots6 wBank 9 48 [0x3b06868bb08068bb,0x51761a0a9761a099,0x4042ec061a2ec161,0x1c345d8680a5d86,0x3b0d024bb0e868bb,0x213e550593e1a139,0x2082f810782fcd60,0x10f701834107b8c,0x5f8340e083bc1a08,0x20bf190209f04144,0x99ee0e0413e0e0,0xbe0404c127780c1,0x417c3e0417e3304,0x126f80c0e0837c3c,0x415e250415e03040,0x2082bc36082f8280,0x200a6f888105788,0x601fc1005049be07,0x5ca6082dc100f2fa,0x70e81c1077820145,0x58c7f54588beb08f,0x1661feca3fd907f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_13 : LevelN true n37_T 7 n37_d7_13 := n37_g7 (decHints n37_P 124 [0xfec1df0a2dc1df0a,0xa7b2294f0af6f2e6,0x5d1dfeaf2dafcaf0,0x8b0b7d1df26d1df,0xfdc1df5b8d1df0ba,0xf1faf07f8b8b0b07,0x1e6f117f8b8bec1d,0xf27f17f8b17f8bbb,0xd94f5bf6f5b27ffa,0xf127f52f07f8b8b0,0xb8b8d1df6daf5cca,0xf35d1df1eaf5b8b0,0xb5b8b10f3e8b6d1d,0x3b8b78b18b7d1df8,0xe8b0b0b8b0b0b38b,0xe8b0b5e8b00b0bf1,0xf0b0bf0b33f1e0b3,0x17158833]) (by decide +kernel)
def n37_d7_14 := Packed.states xRoots6 wBank 9 48 [0x2f43810bb01a1cbb,0x795f672f97c102f9,0x24f80c500733c0e5,0x2bad23fda07f01ad,0x543f8a014578a01e,0x51fd556c2fad63fd,0xfe038313f6e1fed,0x3b059bcbbb80ff6f,0x195e54b897c6f029,0x132bca8272bca81,0x1fee43f980164f98,0x1c2023c1c202bd34,0xba97d741fee63f8,0x5e07fbb8ff761f51,0x743fde47f1f12c9f,0x5984685d8509657d,0x4bb068d0bb1a118b,0x29760b1a1763409,0x12462ecc2892ec68,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_14 : LevelN true n37_T 7 n37_d7_14 := n37_g7 (decHints n37_P 112 [0x4fc6f1804b11229b,0x9f1e1df9b74243fa,0x43fa4f1e170b0b16,0xb0b79f1c6f9b919,0x1727007858174285,0x3e1df3b2e1df0787,0x1df461df715871bf,0x17bb3e1df1bfbb79,0x5e1dfbb2e1dfbb11,0x561df6e1df11cdbb,0xf242035b080bb101,0x9e1df3b8e1df7e1d,0x1dfbe1df2ae1df62,0x3b15b03bce]) (by decide +kernel)
def n37_d7_15 := Packed.states xRoots6 wBank 9 48 [0x1c4fdec7f130c4be,0x32fafa3fdf07f130,0x2fc3f89842578983,0x5f0993a57899385f,0x18af4e918af4e118,0x20595eacbf97ce22,0x17d801fd14052bd1,0xe2113f811fc6242,0x6c42422bc36422f8,0x25dae4c45d959725,0x114bb31114bb2b11,0x322976450a97610,0x7cad822f88a042ec,0x6141a95f841ff063,0x2f93c0427d5a0b27,0x465788c3c5f08c66,0x108caf1186cbe0a0,0xbec28fe230797c2,0x293eba0217c035d,0x662a2f8070727d5c,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_15 : LevelN true n37_T 7 n37_d7_15 := n37_g7 (decHints n37_P 74 [0xbb11ae1df5b9e1df,0xce1df5bbe1df7111,0xb818e1df5b7e1df1,0x70817de1df79b179,0x179bbb11071071bf,0xf93223322305b1bf,0xe1dfee1df5c8ee1d,0xb22533b71fe1df6f,0x512711]) (by decide +kernel)
def n37_d7_16 := Packed.states xRoots6 wBank 9 48 [0x3e0a0a8af0f0a8be,0x30fe221515e1b151,0x6afc397c2a0797d8,0x1c209fc48ff881f,0x43185f62c7fc50fe,0x45827f1c3fe347f5,0x1e4164f850b0578f,0x1e3fa586f08140af,0x72bd2e378405e57e,0x4085f00c625f0407,0x68b4bb03940af18,0x6b627c060d0399e,0x22bc1a0f2bb203f8,0x41c152bc74378341,0x47838084f80c1c4f,0x389f071709e07024,0x60a91e0ec913f910,0x492132bc1c0a27c1,0x678b4265d8f82657,0xb2497e0309824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_16 : LevelN true n37_T 7 n37_d7_16 := n37_g7 (decHints n37_P 178 [0xf1df58341f517651,0x1bb2874227485850,0x89f1bb11761df1dd,0xb1f1df151199f1ed,0xf3f1df12f1df6715,0xb6f56f4f1df21f1d,0x6f1df9b75f1df07f,0xaaf5b1df8b174f11,0x94f1df172f1df18b,0x8b6b1dfa9f179b91,0xd61df1911193f1df,0xffafbaf7b1df6af1,0x7bb8f1dfb4f95f1d,0x1df17f7afb9f132c,0x1bb9bb9bb1bb119f,0xf1df331166f31131,0x8b9b1df1071df11a,0x132cbf1df16e1df1,0xbb1bb1bb11cf1df3,0x2fbbef1df11bb2bf,0xb1131c9fbf1df116,0xdf2bf8bab1dfd9fb,0xf1df9f1df6b4f8f1,0x27f8afe9fbb5]) (by decide +kernel)
def n37_d7_17 := Packed.states xRoots6 wBank 9 48 [0x1f2489caf24814bf,0x595e0bc99763e029,0x62d2ec280b2bf280,0xc161e378563f82,0xb2f1b603058b4db,0xc564f82c564f80c,0x21e2f8563b8ac5f0,0xb43c5f078945f42,0x3b0f178ba16878ba,0x71762d2517603719,0x2052ec06a02ec945,0xc284780d425d8b,0x1e01884af0186cbe,0x393e030513e03079,0x372bc4a372bc06b,0x94d457a88085d85,0x2f12aecaf0a1a8af,0x3c4a050219e145d9,0x70a014af0a014086,0x15e1b0217c140291,0x527c560427c4204,0xd814086f0ac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_17 : LevelN true n37_T 7 n37_d7_17 := n37_g7 (decHints n37_P 153 [0x1df637153f53f7bb,0xdf3b102df002dfff,0x2df002df440dfff1,0xf72f302df202df10,0xb9991df571df440d,0x5b5b771df3671df3,0x2df771df22402df,0x402df11b602df5b5,0x30f702df2eb30f22,0x2502dfeb4802df4,0xa02df902df2702df,0x2df030f20602df3b,0x5af76f663b66fd80,0x5b902dffb8653f66,0xcb02df2c1a02df13,0xf8bf91dfc71df3b2,0xe3b43f8bd6fcb1d,0xf162c66333b4f1df,0xdfe71dfbb8b9af84,0xdf5cd02df86f1c02,0x1df181dfd02dfc02,0x6f02df53fe02df28,0x66012df53f67b4f7,0x53f53f92fbb112df,0x179b0a1df581dfbb,0xdff02dfe02dfb4f,0x12df312df212df44,0x12df212dfbb4]) (by decide +kernel)
def n37_d7_18 := Packed.states xRoots6 wBank 9 32 [0x50219e2102810cf,0x2c365f15c365f088,0x71106cae1086cae4,0x176222b95e212b95,0xb2bc428b2bd0805,0x14144f8141e4f089,0x23f8741e570607e0,0x2f8a7972fb2c3fe5,0x145fb80145f828d2,0x38bcaf0e828af398,0x47f708de071f95e0,0x3fe647e5f6607f27,0x68ff9c1ff363fe68,0x19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_18 : LevelN true n37_T 7 n37_d7_18 := n37_g7 (decHints n37_P 152 [0xb412df112df312df,0x30af1135b512df3b,0xdf33781df20f39b3,0x12df23712df31612,0xdf2e3712df612df5,0xdf3b81df332c3812,0x3f33bbb9bb98bfb1,0xa1df1a1df96fe3f5,0xb8ba12df912df8b2,0x1df8bcc1df0c1df8,0xf20fe30df5520f1e,0xf6f1dfb12dfe30d,0xf3bf812dfb02df2,0xbf2c1df11af3bf32,0xdf13611d12df1630,0xdf20f88705813e12,0xdff81df32c79bf12,0xdf0b8b091df8b3c1,0xfb4f13191df0bf12,0x22df33f4c1df291d,0xdf70b222df122df0,0xb0b022df0b2afd12,0x22df3afe12dfb4f0,0x91df851591df1361,0x15805818222df016,0]) (by decide +kernel)
def n37_d7 : List (List Nat) := ((((n37_d7_0 ++ n37_d7_1) ++ (n37_d7_2 ++ n37_d7_3)) ++ ((n37_d7_4 ++ n37_d7_5) ++ (n37_d7_6 ++ (n37_d7_7 ++ n37_d7_8)))) ++ (((n37_d7_9 ++ n37_d7_10) ++ (n37_d7_11 ++ (n37_d7_12 ++ n37_d7_13))) ++ ((n37_d7_14 ++ n37_d7_15) ++ (n37_d7_16 ++ (n37_d7_17 ++ n37_d7_18)))))
theorem n37_l7 : LevelN true n37_T 7 n37_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n37_l7_0 n37_l7_1) (LevelN_append n37_l7_2 n37_l7_3)) (LevelN_append (LevelN_append n37_l7_4 n37_l7_5) (LevelN_append n37_l7_6 (LevelN_append n37_l7_7 n37_l7_8)))) (LevelN_append (LevelN_append (LevelN_append n37_l7_9 n37_l7_10) (LevelN_append n37_l7_11 (LevelN_append n37_l7_12 n37_l7_13))) (LevelN_append (LevelN_append n37_l7_14 n37_l7_15) (LevelN_append n37_l7_16 (LevelN_append n37_l7_17 n37_l7_18)))))
def n37_x7 := toC16 n37_d7
set_option maxHeartbeats 0 in
theorem n37_len7 : 896 = n37_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 896) (nx := n37_x7) hs n37_cfg n37_l7 n37_len7 rfl
def n37_d8_0 := Packed.states xRoots6 wBank 9 48 [0x3e00a8cbe1b004be,0x317ce50097c01cf1,0x2a52f948012f802e,0x25d000025f00,0x3e00890be00830ba,0x317c020097c16009,0x2012f802082f8020,0x4c65f0a0025f1c,0x3e25804be00880be,0x297c012117c26009,0x22a2f846012f8023,0x5185f0ec025f00,0x3e00c28be2c004be,0x197c0d0097c10009,0x6012f802152f8021,0x4085f00c025f02,0x3e03804be00814be,0x397c010497c1d009,0x47f170fe1c1f8022,0x441fc22378486f14,0x401fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_0 : LevelN true n37_T 8 n37_d8_0 := n37_g8 (decHints n37_P 1656 [0xc4c550557b050555,0x33773ddccc50fbc8,0x21b1b4d1b71f261f,0x35dec37117803c8,0x803c821b1b2555,0x53060f09c7007c1,0x81f00070f000555,0xb1b855020251b307,0xb55b25b25b25b281,0xb21b21b21b225551,0x163f59151555151,0x57818171b21b2701,0xb2079b0511913135,0x5399b355871821b1,0x5339b79b73f55151,0xec0391f3531e59ab,0x80c880f31b21b230,0x3a1f053551913933,0xf133830c821b1b20,0x535fb55590f931b1,0x2b0f593c1f33a0f5,0x21b1b208c252583f,0x1f2d1f21b21b1b22,0x2f293f722f1f122e,0xb21b20fc22e1b320,0x6d21b21b21b21b21,0x6bbc4c6b28d6b7d,0x73f6b63f6b22270f,0xd20e1ba0f6b91f6b,0xfa3f2adc0f212f29,0xf32f047f222f2d0,0xc3f042f0bdb3f0e,0xf62fedddcd52f00d,0x6bf92ffd82fd3f72,0xe1b40f3e1ba2f57f,0xb5b15b1e05b50f0b,0x67f0b2f035b35b9,0x1115f3005f077f01,0x519133c2ff0f3e3f,0xb240f1b21b1b527b,0xcc327b27b2127b27,0x8585001f0e1b2220,0x101d021b1b22e0dc,0xd2f0003025f070,0xffc32f2e0f2fe2f,0xd00f0d2f001fb2fe,0x21b45f35f20000f1,0x755f11f001b03f1b,0x4f31f3f3f21f3711,0xc021b1b2003c3c00,0x5f065f70014f1003,0xf87f2e0b3f1e0307,0xf23c00f588597fa5,0x70024f29bf0e1b8b,0x81f3d334fa7f3711,0x87f000f067fbd00,0x575d7fb5fc7fb7f0,0xabf021b1b22e070,0x301f0df070bbf,0x142f9b51519b1e01,0x21bcbf1211171010,0x114f0df1e7f1b11b,0x9b5191319005f0df,0x6f0df021b1b20050,0x7514e0309010dbf0,0x7ebf270e1b721157,0x7bf0df3000cf7fbf,0x1077fc3f7700773,0x5351cf7f7f77b7b1,0xdf0021b1b22e030,0xdf001df00ff0dfef,0x1e03000309010101,0x3005f0d201df5ec5,0xb401df301df23330,0x1f601df1bc5f1b21,0xdf50017172cf34f2,0xcf021b1b20050801,0x700b01df10008f03,0x33534e0c4f0c01df,0x1df230e1b32c4f35,0x9113f01df34cf3d0,0x853030352f003300,0x2001b22001e21b85,0x1b325cf272120e1b,0x202021121b21b21b,0x32111df272120e1b,0x25150e1b2001b222,0x121b21b22001e21b,0xb21b1b12121b1b12,0xdf21b20202529b51,0x2921b1b311df2211,0xb25350e1b21b2223,0xdf21b21b22001e21,0x21b1b921218f2411,0x2020252351b20e1b,0x221b1b321232321b,0x771185850e1b21b2,0xe7f70611df015fcd,0x11df377111b21b27,0xb1176cf711d5f377,0xcf0101dd4bf19b19,0x117111d5f1b21b27,0x18cf058851913191,0x1df91e17121b1b20,0xd9b111d11df311c1,0x911e11df11f7f11e,0x1b1b207f11df0111,0x71137021df377112,0x71e11df17e3f62f7,0x372f33ac385859cf,0xd31b21b230221df0,0xbab333acf3391132,0x37f421df37f2c2ca,0x21f0b7f11ff0fd3f,0x1b21b28fccf2bcf0,0xf33323f3acf1b38f,0x8523f2d171754f44,0x21b1b2034fe5f058,0xf7dcf158f148f733,0xfc1f80f660c23fec,0xf23f3c7f55fc2f82,0x1b20378f00c33368,0xf93188f1330c321b,0x8f333fd33fb33364,0x35531df335119336,0x5f31fe2f392f2e35,0x21b27930fcf0b5fa,0x4f793831dff5f31b,0x1513111331119334,0x2931df01016bf9b5,0x6f1106f16cf1b21b,0x7905995191e1311,0x31e133979721b1b2,0x97f04ff2f957f993,0x1353113954f97d7f,0x8f121b1b20198f05,0xa2f31113111b8f1a,0xce531119cf11cf11,0x79e29e0201e25e52,0xf19133d8fc8f3711,0x2828585141df52d1,0x42227b2220404000,0x711736f26f227b42,0x5882855441df3663,0xe2447b244000e8f4,0x22e1f366371172,0x1df7b2227b200e8f,0x41df841df741df64,0x29e020de2f1f6e29,0x9ff8f91e11e216e,0x227b221e01e21e19,0x6e22b72b72b72b72,0x9f5e25e0209e293f,0x85202fd41df3b3b1,0x27b2220404000285,0x1dfe41df67b42422,0x88522171729f66f4,0x1df3222443240045,0x31e29113251df315,0x351df22323200022,3]) (by decide +kernel)
def n37_d8_1 := Packed.states xRoots6 wBank 9 48 [0x3f08000bf01000bd,0x17e0b0017e000a9,0x52fc00042fc060,0x125f81c005f80,0x3b17000bb00070ba,0x156120017600149,0x112ac00112ec240,0x805d910005d80,0x3901000b901000bb,0x176000417600031,0x4002ec00202ec500,0x40005d8006a5d89,0x3b0004cbb06800bb,0x1760b00176000a9,0x52ec00042ec060,0x74005d81c005d80,0x3b0009cbb00024bb,0x6176080617602061,0x20c2ec4c0c2ec400,0x302a5d840185d8d,0x3b01830bb05830bb,0xc021]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_1 : LevelN true n37_T 8 n37_d8_1 := n37_g8 (decHints n37_P 1638 [0xe8f1e039f0fc3e0,0xb407b07b000551df,0x7b07b07b047b407,0xf271751df49f007b,0x242046f17172851d,0x44227b51df259f24,0x2c51df23ac171712,0x42420d51df319f93,0xdf26f2e51dfc8fab,0x62351df63bf8f641,0x1df24242ebf51df2,0xf124420161df2606,0x9f741df36fd8f669,0x3461df279f21c3b0,0xf93fb561df124422,0xdf23133e41dfd41d,0x32761df2841df661,0x79289f424249f171,0xf171941df9124422,0xbe20be28d5e2751d,0x9f74f56f8e099f00,0x71df66fb9fd61dfa,0xf471dfe9fd9fc9f0,0xf671df229d22571d,0xf2f9f22203e2771d,0xf04000971df022f9,0x71df220404db971d,0xfc71df4b114b76fa,0xf081df86fe71df84,0xf2e28d2281df181d,0x4400db0381df42f9,0x1df481df4b114b22,0x212f22781df0af58,0xf0881df2e2f9f202,0x81df981df000381d,0xc0f22c81dfb81dfa,0x1af1296f11e207e2,0xdf11f81df04042e0,0x2291df11191df091,0xf1591df13af12af2,0xe20be2ad8e21691d,0xe0791df001e296f3,0x1df991df11891df8,0xfd91dfc91df4afa9,0x4211e21f91df15a,0x1a1df4b0a1df4b40,0x3a1df4b2a1df4b22,0x296f12203e2a3f22,0xdf6af4b2e04a1df2,0xdf4b7a1df4b4b6a1,0xf4b1e0296f2e28a1,0x1df4baa1df4b9a1d,0x2d0f8e2ca1df4bba,0x4e0da1df005e207e,0xf0b1dffa1dfea1df,0x2e203e222f221b1d,0x40003b1dfa6f2a6f,0x6b1df5b1dfb6f040,0x4b14b7b1df0af84f,0x81df40042a6f3e21,0x114b9b1df86f7af4,0x247f22680df1e24b,0x22a6f222881df202,0xcb1df8af000ab1df,0x6b29afa6b032f3e0,0xa4e0eb1dfa000202,0x114b00a0a0a0a0a0,0xba0c1dfafb1df4b,0xe0fdb099f0db000b,0xdb01c1dfdbdb0db0,0xdb0db0db0dbdb0,0x2c1df381df0971df,0xdf1af04c1df3c1df,0xf0da1df4a1df0791,0xc6f000ab1df03b1d,0xdfd6fbafaaf6c1df,0x1dfcc1dfbc1dfac1,0xf6fae6faec1dfadc,0x5e0eafdafcaf94fa,0xe0b3fee0db000404,0x1df6d1df5d1df0af,0x17ffaf07f8d1df7d,0xb43fa4f33f0bf27f,0xdb0a1e1df0a6b226,0xfa2e1dfa4b114b00,0xb00a3e0bd003e1d,0x26b26b00042f000b,0xdf1011e0a1bf12e0,0x7e1df116e1df15e1,0xdf19e1df18e1df00,0xb011016b226b1ae1,0xb00ce1df4bbe1df4,0xf00ee1df4bde1df4,0xf4ba000100a4e0c3,0xd000f1df4bfe1d,0xa1f1dfa2e026b26b,0x1dfaa2f1dfa0a1e0,0x6b226b0014b14b3f,0xa5f1dfa0a4f1df0a,0x2f1e04b114b6f1df,0x70df00a0a00a2e05,0x70dfcd26b26b56f4,0xbf81df4b2b4f2114,0x4b04b08f1df4ba04,0x14b5e1df5d1dfc6f,0xf4b9f1df4b13f4b1,0x1df4b11bf1dfaf1d,0x74f14bef1df2bfcf,0x6b2ff1df16b111dd,0x2df2126af111212,0xfa0106d1df6c1df0,0x102df113f111bf1d,0x2df1302df11202df,0x26b226b1502df140,0x1702dfa1021602df,0xdf802df1e14b1001,0x1b02dfa02df11902,0xaaf6a1df1e1eda9f,0x2df11fe1df17d1df,0xdf1e02dfd02df1c0,0xf6b4b22213f6bf02,0xba024b112df2012d,0xf4b212df0e4b1104,0xf62fd61df13f312d,0xbaf4b091df110e13,0xdf1c02df14b8d1df,0xf612df4b512df412,0x72f26b26bb9fe40d,0xdf2712df233e40df,0xfa0ea1dfa91df481,0xa12df0912df812d,0x50dfb12df07fd6fa,0xf1dffb3bf4b114b8,0xe12dfd12df412dfc,0xd3f66fab3bfb12df,0x22dff12df6b0eab,0xa71dfebeb2ab26b2,0xb6ffa1df4af981df,0xdf284f2122df28af,0x1df422df322df222,0xdf102dfa0a0fafac,0x2dfe12dfd12dfd02,0xdf622dffb622df52,0xdf14b14b822df722,0xf26b226b522df850,0xfaa22df020af922d,0x12df00c22dfab22d,0xdf1d22df4be40dfb,0x32df4bf22df1e22,0x71df850dfab522df,0x76f1c1c850df82f0,0xf0b1dfc91dfa81df,0x2df202df17fbc1d,0x132df522dfb12dfe,0x32df222fb6b232df,0x6f532df2432df6b3,0xf4bab622df0aa028,0x832df1732df1632d,0xbe40df3bf932df4b,0x91df330efbfdc9ff,0xcb1df5b1df1b1dfd,0x512df2bf27fcc1df,0x2df132df622df3bf,0x30dfb32dfa32df23,0xb26bc30df92fd9fc,0xdf112c32df4b6b24,0xb2d32df2b81df081,0xb0bf94f0b4b2af4,0xdf0e4b8e1df4b0a0,0x2df4bf32df4be32,0xb4ba32df722df4b3,0xe9f114b042df1114,0xf11126b26b1116bf,0xfcaf142df2127a1d,0xdf242df1a0101033,0x442df11342df1ef1,0x226b14b1e1042df1,0x4ba024b542df26b,0x4b742df4b642df4b,0x7f471dfe10df114b,0xf11e10df4be10df5,0xb4b3afc81df181d,0xff02df4b0ba4fdaf,0x2df114bb32df822d,0x21942df26b226b84,0xb42df1a42df101a0,0xe1a2f571df14b111,0x1df143feaf8a1df1,0x842df111612df10f,0xb2f1e1dfa0db00,0xa0a2e0202c42dfa,0xb3d42dfa3a11cb0,0xa022000eb1dfa00b,0x3ae42df3cb11a000,0xb0b0aa000a0067f,0xdfa010222e01bfa0,0x52df300052dfaf42,0x10a1e077f003a1,0xf4f1dfa0001cb1cb,0xf303000a02020005,0x1a1cb352dfaa252d,0x30220001f1df3000,0x113552df3452df30,0x14144b1003003009,0xa0a0115f25b25b11,0xcb652df31cb11cb1,0x15b4114cb1cb1113,0xaa0752df5bcb202,0xf13cb852df31cb11,0x1cb111cb111e3f13,0xb25b333434e40df3,0x31c330a0960df325,0xbeb333952df33911,0xfa52dfeb4eb4eb4a,0x5b0e360dff0fb52d,0xdf25b2d52dfc52df,0xdf3952dfa0a00360,0x62dff52df333e52,0x1c4e52df1c1cb1cb,0xb330aa05b225b41c,0xcb262df111162dfc,0xdf1cebe52df362df,0x3950dfc2f1c1c850,0x3462dfe52df]) (by decide +kernel)
def n37_d8_2 := Packed.states xRoots6 wBank 9 48 [0x3b03830bb06014bb,0x217e021217a0c049,0x6242fc48152fc202,0x90085f80c485f82,0x3f03890bf12014bf,0x6a6c7f530fe24049,0xbf08058bf01058b,0xa97e160997e0d0b,0x6162fc16162fc2c,0x78580a5f858085f8,0x4bf0e858bf03858b,0x1817c161397e1604,0x76020417a301f804,0x22d176191ec04192,0x41a022fc04102fc0,0x5f8082a5f808265f,0x10bf01808bf0102c,0x22717e020297e020,0x404522fc04b42fc0,0x21e97ee71fca43f,0x3d1fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_2 : LevelN true n37_T 8 n37_d8_2 := n37_g8 (decHints n37_P 833 [0x2df5b320235b4334,0xb30033662dfa3056,0x333762df9311133e,0x462df1e3b40df3fb,0x5b132e14144b1933,0xb0b2862df35b012,0x2df962df3cb130a0,0x2e133f52dfcb13a6,0xa905b225b411413,0x19114b1e139cb9cb,0x39062df1cb0b0b11,0xb4407b000db00111,0xb007b4400a001f47,0x7b20a7b27b24b0b0,0x40df13fb62df227b,0x7b27b2ab0a327b2e,0xa27b7b2422c62df,0x237b2850dfd62df1,0x4bfbf62df1e62df2,0x2df0b072df2327b2,0x25f0b4b27b9217,0x7b4242027e085850,0x36abf50df6272df4,0x1e0588500171763b,0x113750df3ab32442,0xf93372df36e03009,0xe70df1e0472df0d2,0x7b0672df572df0,0x72df0772df717010,0x72dfa72df972df08,0x72df0c72df012b0b,0xf0f72df2b1e72dfd,0xf50df0182df082d,0x2df0282df3272df3,0x582df7b0482df038,0x2df06750df0682df,0xdf6982df882df078,0xdfb82dfa82df0372,0x82df0e2fd82dfc82,0x33b7130f82df00be,0xf010582dfa72df8b,0x2f0790192df0092d,0x682dff72df960bf,0x9fa80003c2b1013b,0xa0472df0aa1c1df3,0xfa5b05b292dfa0aa,0xdfa379b9b700392d,0x855586e50b0b3492,0xc42df009af05e5,0x5b030a0709b0a03c,0x75b05b05b05b05b0,0x692df592df379b9b,0x792df0aa0399b33,0x70dfae70df00f81e,0xfa0035f0b0b00aae,0x2e0db0020202292d,0xfa892df0047b0a0a,0xb92dfaa92dfa992d,0x24ae245f6e20b0ba,0xdfc92df9e29e0242,0x2dff92dfe92dfd92,0xa2df2a2df1a2df0a,0x6a2df5a2df4a2df3,0x200db07b7b07a2df,0x5b0392dfa5b7b03f,0xdf00a7ba07b017b0,0xb39a2dfa3a118a2,0x2df1c92dfc6f170b,0x19b0b71ba2df0baa,0x2dfa06c1df0ca2df,0x12bea2dfda2df1d9,0xdf0b2dffa2df7010,0x2df3b2df2b2df1b2,0xdf1e92dfaaf19b4b,0x7b2df2b16b2df5b2,0xb2df07100a8b2df0,0xb171f92dfbaf179,0xb2df30a2dfd6fac3,0xfab592df11f0b0ba,0xa2dfa0ac1df0bb2d,0x5b2dfda2df7b0eb1,0xfdb2df30606cb2df,0xb0c2dffb2dfeb2d,0xdf6692df55f1c2df,0xfea2df1c2a2dfbc1,0x3600a2c2df06b2d,0x1dffb34c2df3c2df,0xdf5c2df333a2dfcc,0xdf280df77c2df6c2,0xb18a2df892dfdc1,0xf19b0b70b8c2df7a,0xf30ba11992dfec1d,0xb63a92dfe6f180d,0x180df33aa8c2df0b,0x3a30a03fb1df8585,0x133cb2df06034242,0x858565621f393391,0x5f464242626aaa86,0xb9c2df366171768,0xdff6f6492dfac2df,0xa05885a69a2dfb92,0x6111673006244206,0xdf0c1df6f3f662b7,0x3b65c2df6a6d42]) (by decide +kernel)
def n37_d8_3 := Packed.states xRoots6 wBank 9 48 [0x45f81c045fe7c7f,0x109cbf01024bf0e8,0x50c37a146f5c0fc0,0x80317b041fd4e3f,0x7c1a062fc20062fc,0x45f8540c5f818265,0x10bf01818bf0581,0x70317e050317e06,0x7c0c092fc3a062fc,0x5d9b8105d8184e5,0x414105f8687b0d02,0x105fe807f3e820bf,0x2fdd03f9547f2a8,0x420082fcd63f9ac1,0x5f820265f834105f,0x20bf05820bf04054,0x297e080217e030,0x43a082fc0e082fc1,0x3f8204e5f820125f,0x1d23faa0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_3 : LevelN true n37_T 8 n37_d8_3 := n37_g8 (decHints n37_P 869 [0x344432a355388835,0x32b93111335bf322,0x30df31f3aa40df33,0x10f00b10f10b30b9,0xb94f49f0bbc2df0b,0xf0b0b10b4a2df5e0,0xec2df0bdc2dfcc2d,0xc2dfdb2df0bfa2df,0x10b3fc2df0ba30b6,0x9b0b0d2df0b0b70b,0xf6912b15a2dfcaf1,0x970b0d2dfa111d2d,0xb910df04f0b0b97,0x1df0b910df0b10b9,0xb6a2df3e0bdaf75,0x2dfeb2df7b2df0b1,0xb3b1a10b10b70b7c,0x32b117a2dfeaf130,0xfe05e5855586e53b,0xdf2d2df379b9b70c,0x14f6e0399b333d2,0x2df4d2df91e118fe,0x8fe065f6e01e195d,0x3b3b6d2df72b2b71,0x5075f2b72b77d2df,0x8d2df642427e0858,0x850300171785f663,0x65bf30042425e085,0xdf000911339d2df3,0xe70df000672dfad2,0xdf71087f2e07b000,0x2b19b15d1df711b2,0x6d1df0bd2df2b010,0xed2dfdd2dfcd2df0,0x10e2dffd2dfaa2df,0x1e2df7d1df2b19b,0x2df2e2df07171701,0xfb2df3ac8d1df03e,0x2d2dfab07f6d2df9,0x609d2df63b4d2df,0x2df0faf04e2df5bf,0xf7e2df6e2df7b05e,0xf69e2df8e2dfab2d,0xf017f3b5d2df3d2d,0x2df7d2df93fb3085,0xf0be2dfae2df038d,0xb3127fde2dfce2d,0xdf0a5f7130ee2df0,0xdd2df0f2df0bffe2,0xdf0102b19b16e2df,0x710b91079033f1f2,0x7e2df1e2dfa4f97f,0x5b43f2b131013b0,0xdf11a002007ba5b0,0x7b8bf3a3f2df32f2,0xb02200b0b7b0a000,0x2dfa00792df0a407,0xfa6f2dfa5f2dfa4f,0xb00a1e09bf007f2d,0x2224ae224f8e20b0,0xdf8e0792df009e24,0x2dfaf2df9f2df8f2,0xf2dfdf2dfcf2dfbf,0x103df003dfff2dfe,0x4f2df1303df203df,0x2df2f2df10b0b71a,0x4432a358850ba75f,0x339113750df32234,0x2df3f2df3a660df3,0x5666a7f0b0b36a6f,0xa6e42df2e1df858,0xab06403df4242a06,0x6588566171763b30,0x7f50df622644462a,0xaa634f662b761116,0x5850b0ba37f2df36,0x1df30a033080df38,0x1303ab024423a33e,0x2df193503df33391,0x3df8b0a7101078f,0xdf182df9f2df10b6,0xdf903df803df0703,0xdf0a7001b03dfa03,0xdf1e03dfd03dfc03,0x3df8bf03df2b1af2,0x3df113df0972df01,0xcf2df30bbf2df121,0xb8b0a3403df0603,0xfb7fb82dfdf2dfeb,0x3df803df7b00313d,0x3006513df413dff0,0x1c713df0b613df0a,0xdfc7f503df6ef2df,0x813df0482df8b903,0xff2df3a13df913df,0xb10e0bc13dfb13df,0xb3ad13df3003df0,0xdfb5f30b3b0b70b1,0x13df0b8b00b8b830,0x8bf13df0b8b2e0be,0xdf0ba03df023df0b,0x23df0b0bb13df413,0x23df11a103df10b1,0xb97970b123dfa02,0x90b60b203df0b12e,0xb810df0b810dfd7f,0x3df513df013df1e0,0x3df10ba13b10bc1,0x85323df50abf2b13,0xb770042425e08085,0x5885366371173b3,0x366371170024421e,0x3b3b774e0bbf]) (by decide +kernel)
def n37_d8_4 := Packed.states xRoots6 wBank 9 48 [0x16712ff423fba87f,0x2bd0e3d9c40a5f8,0x17e5f1fd523f8a02,0x72bc50042fc0628,0x50feff1fd6a3f8a0,0x60c3fe887f758fea,0x3d98c085f80cc65f,0xfe701fca83f9bc,0xbf1004caf800fe6,0x1395e200297e0b10,0x2cbd558fe881fc40,0x30a97e102597e262,0x496042fc064b2fc9,0x3d898685d8986a5e,0x181a5f899125d8d0,0x71302cbf1304cbf1,0xfe263097e260297,0x7f230fe262317e61,0x560]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_4 : LevelN true n37_T 8 n37_d8_4 := n37_g8 (decHints n37_P 974 [0x2425e0858501f0df,0x777523df66423df4,0x24421e0588500171,0x4e030091133b33b3,0x3df07030623df093,0x4ae2cbf6e2710372,0xdf91e1be29e02422,0x1e7f3e19923df823,0x912b4e170015e1df,0xdf85853b1a23df19,0xaa70a016e1df14f0,0x1136631001114242,0x7a055b23df88815,0x1a23df0001e12442,0xe1df1115f0df3663,0x23df111a23dfaa17,0xdf10eb823df09b1c,0x23df6e23df12bd23,0xf033df1162b1161f,0x133df91e191c923d,0x2e17000b0b18e1df,0x23dfc23df1233df9,0x1df85851391e199d,0xdf342423a30a019e,0x13e23df3433df333,0x42079058851e1010,0x9111900011969624,0x13b96aa1ae1df111,0x3df506f0df111996,0x42425e080858553,0xdbf858536633e10,0x136631e10042428e,0x9642427e08585091,0x858503003e19669,0xdf633df30042427e,0x6003e13833df3733,0x9b933df060833df,0x6e22b106a33df010,0xe0be242224ae2ebf,0xdf3b3bb33df71179,0x5b70dffbf1717c33,0xb8b70df8585d33df,0xf42dfbe1dfb70df2,0xf72b7742421010aa,0x1e33df1002b7e33d,0x8585f33df2b36630,0x24420110a70df0cf,0xfce1df3663011077,0x666bf0df77aa052d,0x152dfde1df858577,0xdf2b42421010a6aa,0x66243df6143df043,0x1060672b67343df,0x33970df385857761,0x24423a3ee1df1010,0x33b33301103b33b3,0xf111711100112b19,0xdf2b111543df443d,0x1f7f2b043df2be33,0x3df3b33df31fe1df,0x3df3173143df3764,0xbbc33df371707374,0x11713b11100112b1,0x11cf662bf33df2b1,0xf0dfef0df010f1df,0x808585843df500f,0x3990047b4242027e,0xe0588536ab371173,0x36ab371170024421,0x995e0101df001df0,0x30943df60300333,0xdf0307170a43df00,0x3df033c43df07b43,0x3f43df9e43df30d4,0x301df00366381e03,0xf47b06062e020200,0xb663b153df66053d,0x24ae2401df6e2003,0x253df3b9e29e0242,0xdf66453df3b353df,0xc5f21e03b663b553,0xdf33303005b05b7b,0x1613b753df66653,0x12b1253df0853df0,0x61a53df6161953df,0xf2b11353dfb53df1,0xd53df0c53df3453d,0x53dff53df3be53df,0x685f653df053df35,0xff50df601df85856,0x2aa30a0252df2f1d,0x663003711766424,0x50df3b163df063df,0x5f566753df153dff,0x203a055263df8888,0xdf111363df766244,0x85f2cf30032b7463,0xcf66aa352df3f1df,0xe0808585563df503,0x6637117660042425,3]) (by decide +kernel)
def n37_d8_5 := Packed.states xRoots6 wBank 9 48 [0x7a8a1bdda37bb07f,0x22fc1a422fc6a422,0x4845f82c845f84c8,0x228d4bb5c8d4bb02,0x587f2b0d4bf228f6,0x25f9887f310d4bf2,0xd4bf1a854bf080d,0x7f568fe350217e03,0x1854bf0808cbf4f0,0x6031197e0b1197e2,0x2fc46052fc46042f,0x743f08c125f81c46,0x1517f071fd5c3fa,0x4162a2fc2a2a2fc2,0x5f8a8085f80c545f,0x24bf038a8bf028a8,0x63fbb87f578fe2a0,0x2fc068c2fe103fe8,0xef1fd603fa3008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_5 : LevelN true n37_T 8 n37_d8_5 := n37_g8 (decHints n37_P 745 [0x42426e008f8585,0x1df6e06636637117,0xe196691e118fe0b0,0xb718fe0c01df6e01,0x763df66663df72b2,0x3000943df302b767,0x63df0102b1030003,0x110a63df00963df8,0xdf9f53dfb63df62b,0xf0763df9c53df663,0xb005b3bd63dfc63d,0xdf3e63df32007b35,0x30007b3009113f63,0x73df303403022030,0xe03009393173df30,0x4ae2d01df6e20031,0x9273df9e09e24222,0x73df473df3373df9,0x73dfe63df399335,0x55bf4cf03750df33,0x1df85bf8585673df,0x242a060aa452df5f,0x5bf06ab071171e34,0x858533173dff63df,0x4206a0750dff01df,0x1df06ab071173324,0x73df133aa552df6f,0x73df37173773df32,0x3dfeb373df130378,0xd43df3003e43df47,0x5cf573df1c973df9,0x262224e028585222,0x4ab46a73df642422,0xe0588522171763b3,0x22911343ab424421,0x3b73df3220001e23,0x1c73df2247142429,0x73df243a73df4242,0x73df12424424232d,0x2ebf73df2b73df6e,0xdf2183df2083df14,0x24279233b7132283,0x21b5e5855586e596,0x371179e1b9e01e1b,0xf19133483df383df,0x2222e0285852111d,0x7174643583df6424,0x2322e02858523221,0x33683df464322424,0x7171424217122911,0xfab1c3ac24783df2,0xdf4242683df6383d,0xdf6983df13422883,0x3583df3fb4242483,0x31b83df124a83df2,0x92d83df232c83df2,0x3df52211df719127,0x42222e02828585e8,0x8536631441112242,0x42422e022311df85,0x52911366314411e2,0x9964242222e02858,0x5852322414111966,0x83df32242422e028,0x1413193df3093dff,0xdf262193df622114,0x26393df24229b293,0x5493df52411df2b1,0x22eb2224e0282858,0xb471173322eb4242,0x2224421e0588546a,0x2218f46ab47117,0x33220]) (by decide +kernel)
def n37_d8_6 := Packed.states xRoots6 wBank 9 48 [0x3f2c054bf08160bf,0x20fe580217e032c1,0x4f23f9207fd28ffa,0x102fc1a102bcf03f,0x7420578400a5f82c,0x60d2fca03f8c47e0,0x340e57834085f80,0x7e5d1fca23fad87f,0x42f8387f190be321,0xc265f854265783,0x7e09824af09810bf,0x11fc7c3f9247f198,0x40a152fc16152fe0,0x3f904165f8544e57,0x2c085f82e045f904,0x7058149f05810b70,0x16e030593e030597,0x1e1f8061e2f8060b,0x7092fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_6 : LevelN true n37_T 8 n37_d8_6 := n37_g8 (decHints n37_P 1133 [0x3df2327172593df2,0x1c233793df242769,0x3523893df142eb42,0x4242222e02828585,0x8585344331193322,0x22322242422e0223,0xf611df3334439113,0xf1df46fa8585270d,0x42a21e7a772dfaa8,0x3663700701014a42,0xf1df8585776711df,0xdf4242a060652df9,0x717177731ab16993,0xab1244203a058857,0xdf3332b93113313,0xfba2df3af1df3307,0x9333b32b92b9603d,0x11bf1df111d5f113,0x9b93df12b11a93df,0xf1713cf1df3b1179,0x71c93df71713993d,0xdf16cf11bbbb32bf,0x2b3311d93df11ef1,0xe517f93df1e93df1,0xbff1df15e5855586,0xfca2df872df115b5,0x3df31e1703dfbd2d,0xb15b15b13963df85,0xdf31e15b15b15b15,0x58851e131a3df0a3,0x72b022a4441211,0xe1a1117cf3663011,0xa93df9911cd2dfa1,0x9bab0a3df12a3df1,0x803dfda2df102df1,0xdf12b4a3df13a3df,0xa3df2b11712b65a3,0xa2df202df61a3df6,0x7a3df91e19903dfe,0x2dfa72df1302df11,0x3df1a03dfdd2dffa,0x94a3df178a3df92a,0x8513191e19a3df19,0x424230a01402df85,0x855e135a3df362b3,0xe137962442069058,0xf1502df111911192,0xdfed2df0b2dfb72d,0x85852e199613bb03,0xf11702df1a1118cf,0xb2441422a11ac72d,0x2e19366301107002,0x6096691802df8585,0xab9966942421e190,0xfae1c11df01fe137,0xb2dfd72df1e1902d,0x691e1c03dffd2df2,0x85131e19669de196,0xf1a02df1e1853581,0x443df1d03df3b2d,0x23b63dfa53df330a,0x2bab3aa3df2e1424,0x2e13ca3dfba3df33,0x1df9e1da3df33e13,0x2df11ea3df9e1d1,0xdf4b2dfe72df1e1b,0x543df2e1e03df0e2,0xfee130b3dffa3df3,0x32b3dfba3df31b3d,0x93df2b11da3df1e1,0x3dfaa3df1117111b,0xdf112b3b3df2b11b,0xc02df1e11df2b4b3,0xf19bc93dfba3df61,0xdff03df5b2dfd02d,0x72b12b16b3df15b3,0xfe02dfca3df62b11,0x2b99a3df198b6b2d,0xda3df311172e12b9,0x2dff72df1f02df19,0xb3df013df1e2df7b,0x59f5e5855586e596,0xdf752df5b5b012df,0x2df8b2df082dfb62,0x3b3b37117113df2e,0x15b783df5bc73df3,0x371175b35b35b15b,0x1df8585191333b3b,0x77e60df2be60dff1,0x4a422a773e2dfaaa,0x2b36637007011024,0xb8b3df7b3df3b3df,0x85666021df9b3df2,0xb2df852df212df85,0xa0606c43df213df9,0xb3df2b42426793df,0x767671613ab3df64,0x5d60df37761712b6,0x3b330a03312df858,0x11333b1613334242,0x3df7b3df3ac93339,0x3fb171317412df6a,0xf71713ab3df8b3df,0x11e93df2b1bb512d,0x12b9b3df2b1713b1,0x2df1612df19cf661,0x221df03bb3df3381,0xfd51dfa8585760df,0x21e3a282dfaa912d,0x7060f50df4a4242a,0xdfcb3df9a3003711,0x540dfdb3df930a12,0xdf36698363695f63,0x2e3540df384e3b12,0x39395f333bf640df,0x6fb3df3eb3dfac36,0x3df540dfacf2c2c3,0x52dfd12df540df0c,0xb3b662c3df1c3df9,0x5c3df4c3df3c3df3,0xf61e363e12df6333,0xab2c0cab0c636c3d,0x3dfc52dff12df8ab,0xf69c3df8c3df667c,0xfbc3df65b65bac3d,0x79b763b333630c3d,0xf5e5855586e5669b,0x2df5b5b022dfe51d,0xb2df382dfc62dfd5,0x9b9b7313df4e2dfb,0x83df5bd73df36637,0xb35b35b9b5b9b5b8,0x99b3360c379b9b75,0x6aeb122df07c3df3,0x7b00]) (by decide +kernel)
def n37_d8_7 := Packed.states xRoots6 wBank 9 48 [0x5a5f9287f01928bf,0x58b47b018b4bb018,0x4bf018109f01978b,0x393e030296e0302,0x6e042fc060927c06,0x42fcd4042fc6e3f8,0x44a378940857aec0,0x42fc28378500857,0x14085b814084f814,0x25f86c7e0d814be0,0x22c0a5f95c7f2b81,0xa578846f10814af,0x781c0a4f8886f110,0x5e03f83c7e028249,0x1d0395e0a1fca63f,0x78fc7f588fe2f1fc,0x15eb71fe063fe987,0x7f590fef11fc4e09,0x598]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_7 : LevelN true n37_T 8 n37_d8_7 := n37_g8 (decHints n37_P 1394 [0xdf8c3df0cc3dfeb,0x85ec3dfdc3df6626,0x5bf022a444a26658,0xdfbcf0660711703,0xf66a3b5e2dfaaa26,0x2e6ccfeb26429c3d,0xf122df26262ac3df,0x46ebdc3df060fc3d,0x3b60d3df6661c3df,0x228f6e2663b663b6,0xa3df3b9e29e020de,0xf66eb3df3b5b3df3,0xd3dfeb3b663b0d3d,0xdf65b66638f26eb1,0xdf7b67b1615b1bc3,0x63b333632c3dfec3,0x40df62c2c661613b,0xf8ab62d3df3b6665,0x6e52df522df66623,0xd3df3d3dfab695f6,0x3dffb363540df3b4,0x338ab4e395f6330d,0x4f6393363622df63,0xdf3b2c3b2c920df4,0x52df722df3b3b5d3,0x6e2dfdb2df582dff,0xdf1e3bd23df413df,0x3b66333b4a3df6d3,0x3df9962c2c16613b,0x2e654f161163b67d,0xf682df062df822df,0x66513df7e2dfeb2d,0x666116996b3df3b,0xfa22df9d3df8d3df,0xfe5f8585661cad3d,0x22df161dfa66060d,0xa422a66a782dfaab,0x7117300750df244,0xcd3dfbd3df60a066,0x3dfdd3df624c22df,0xf68d3df69b119bed,0xb699dd3df116bd3d,0xdfd22df648f662b3,0x8f6e19fd3df69162,0x82df1e1e22dfae15,0x613df8e2df0c2df8,0xe19669de196691e1,0xd3df69d3df676671,0xdb3df6ed3df65c6c,0x66dcf2d3df6613b6,0xdf66262dff22df3b,0xecf76767676760e3,0x72b72b77e50df676,0x5c5c032df69f6767,0xf982dfd62df362df,0xb7713df9e2df1c2d,0x973df66f43df72b2,0xc75c983df5ce73df,0x2b75c66893df72b5,0xf62d3df6db3df72b,0xdf2b7672e3df1e3d,0xf3e3df61e3df9fb3,0xf5e3df63633b4e3d,0xdfbb1e35c3df6e3d,0xf2e3dfbb0e3dffd3,0xdf8e3df667e3df95,0xdf132df95f68f9e3,0x4e36696c3df36462,0x3ae3df38333232df,0xd3df335b5b3be3df,0x3df933ce3df9b333,0x33332df33fb333de,0x55586e59337e3df3,0x5b5b432df79f5e58,0xfa82dfe62df562df,0xb7813dfae2df2c2d,0x3c63dfd53df379b9,0x9b5ba83df5bf73df,0xb9b75b35b35b9b5b,0xb333e3df3d3df379,0x33ae3df350df399,0xf3df3fe3dfee3df,0xa33350df78f85853,0x33be2dfa662df3a3,0x17085f60244a422a,0xf30abe3df0300371,0x31113332f3df1f3d,0x3df3ee3df3ce3df3,0x2b934d3df331131f,0x3632df33150df333,0x88f6e19338e3df33,0xc82df1e1732dfae1,0x1913dfce2df3c2df,0xe13d63dfe53df31e,0x3e134e3df4d3df3d,0xde3df333050df333,0x92e32f3df3fe3df3,0xdf33050df3333b31,0xf339e3df33933832,0x64f39392e341f341,0xf1e3050df41f341f,0x762df33932df561d,0xdfd82df7997f62df,0x3b3a13dfde2df4c2,0x3df3083df393933b,0x3b3399397972e3b8,0x3113311133b1e33b,0xdf3f3df1e3520df3,0xb9b13df6c2df3a32,0x9993bb934f3df33b,0x911196999339bb33,0xdf9b32df33410df9,0xdfae59bbc13df7c2,0xc32df661df5e55f3,0xdf072df862df5b5b,0x3dffe2dfbc2dfe82,0x3b32b71133df17e1,0xbd83df5b183df33b,0xf175b35b35b15b15,0x5d3df3b32b717a3d,0x96f3df133f3df33b,0xa8585730dffcf12b,0xdf4a4242a21e377a,0x107078f3dfaa7f3,0x9f3df5630dff5f10,0xfe32df8630df8585,0xa0f13dfcc2df962d,0x117171e3774242a0,0x20df855af3df16ab,0xf3dfaabf3df0588d,0x118a3df73324420c,0xdf6ab6d3df12b72b,0xfd20df831df112b3,0x72dfa62dff32df89,0x2dfec2dfdc2df8b1,0x2b233df023df8b0f,0xf6d3df372b8a3df7,0x1e132bdf3df34f3d,0xd2df1042df6f3df3,0x11ef3df163123df0,0x11ff3df136df3df3,0x211588513004df13,0xdfa104dfa22a4441,0x1df1107600110204,0xdf11242df1a11193,0xdf1d93df6611a192,0x42df106f85851ef3,0x7633e14242a0a013,0x5304df8881566113,0x93df4e124420aa05,0x42df11116f37631f,0x3df166111f93df14,0x99220df9858511ff,0x4df24494223e9a97,0x11030099504df940,0x58595120df1e92b0,0x2a0909642df99898,0x31912b4e92b97424,0x20df98585993113,0x79424290a09742df,0x3df9939111939113,0x16969004df11e97d,0x851842df13313b2e,0x2a33111a11198f85,0x4dfa604df244142,0xb51a8f30030110a7,0xa01a42df8185853,0xab31e1331e14242a,0x42df1b8f85851136,0x4e142423b1a0a01b,0x1333b11136ab313b,0x3b]) (by decide +kernel)
def n37_d8 : List (List Nat) := (((n37_d8_0 ++ n37_d8_1) ++ (n37_d8_2 ++ n37_d8_3)) ++ ((n37_d8_4 ++ n37_d8_5) ++ (n37_d8_6 ++ n37_d8_7)))
theorem n37_l8 : LevelN true n37_T 8 n37_d8 := (LevelN_append (LevelN_append (LevelN_append n37_l8_0 n37_l8_1) (LevelN_append n37_l8_2 n37_l8_3)) (LevelN_append (LevelN_append n37_l8_4 n37_l8_5) (LevelN_append n37_l8_6 n37_l8_7)))
def n37_x8 := toC16 n37_d8
set_option maxHeartbeats 0 in
theorem n37_len8 : 384 = n37_d8.length := by decide +kernel
def n37_d9_0 := Packed.states xRoots6 wBank 9 35 [0x76001ec003f8047e,0x43f8587f120fe0c1,0x388fe081fc0c3f80,0x7c403f98c7f140fe,0x47f210fe261fc963,0x3b1fc543f88c7f1a,0x7c287f2c0fe8c1fc,0xfe131fc1a3f8407,0x83f80c7f058fe15,0x70e8fe071fc0a3f8,0x9c7f048f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l9_0 : LevelN true n37_T 9 n37_d9_0 := levelStep_fast (nl := 384) (nx := n37_x8) (decHints n37_P 2804 [0x5888bc51b58c54c5,0xf61f3d5dc5cc550f,0x9c7c5dec4d1b1b71,0xf73f63f81f70f60f,0x1b90fb1fa1f80f91,0xf1bb0f1bc1f1ba0f,0xff1fe1f1bd1f1b83,0xf9d8d7d6dfc02f93,0x252828252adc0f12,0xf222e4241e282a3f,0xd0f222421e49e261,0x1e247f11e222f222,0x3f222e0f22232f2b,0x44248e0bd0025e4b,0x4424442444244424,0x2f0dc3f1142f4424,0xf22162f1edddcd5,0x71f40f2020272f24,0x240f240f40f240f2,0x2d3f2444240f240f,0x57f6bf292ffd282f,0x77f67f0b2f2a2f2,0xf0f0f0e3f015f05f,0xfe2fd2f25f01f0c2,0x1f03f45f35f00ff2,0x40f3e4f3f21f55f1,0xdf04d580df1e09e4,0xdf0101580df0580,0x4f031f00580df058,0xf75f065f014f0100,0x9bf8bf97fa5f1187,0x28252134f1a7f24f,0x7b22240f421e4528,0x227b22212227b222,0xc21e41e27b2227b2,0xe0b7f002e4249e2e,0xfd7fb5f11c7f9e48,0x7f1cbf1f0dfbbfab,0x5d6e0805080501e,0x1d002040402de,0x4f0df0002b0001,0xe06f0df5e05f0df0,0xf0cffbfebfdbf06f,0xfef0df1cff7fbf0d,0xdf101df001dfff0d,0x3c03c07c3c5e0201,0xc80401df301df53c,0x3c03c03c83c8053,0x1f0077fbd67f003c,0xfa006f0df00b7f03,0xa0a0a0a0c5f1dac5,0x2cf601df207b07b0,0xb04801df47b2047b,0x3cf0007b07b07b07,0x1dfc01dfb01df08f,0x1df5cff01df4cfd0,0xf2ba1211df1a2b11,0x1df18fa411df311d,0xcf6cfd5fa711df61,0x880050c11df8cf7,0x4021e0d11df5008,0xe11df11e03c00204,0x1df000f11df2b1e0,0xce09c6e09cf00002,0x2fe0221df8e005f,0x8fccfbcf421dfacf,0xe5f54f44f23f38f2,0x51d808051d58f48f,0xb44dcf7b203cc5fa,0x2ba00068f2ecf047,0xf64fa2b88f1a178f,0x831dff5fafcf531d,0x1d060f1d5e0931df,0x1d01d01d01d1d0,0xc5fa00004f0015f,0xb0a0a0a0a0221df0,0x7b07b07b07b07b07,0xfb8fa8f98f16f06f,0x36f26f141dfd8fc8,0x80508050e8f441df,0x2040402de070f6e0,0x741df000641df000,0xf000841df0002b00,0x11702fe019e0941d,0x171709f3b3bf8f7,0x11011101081f15e,0xe3f0010180518051,0x11100100a0a00100,0x10110101090a012b,0x4141204119f1201,0x41df2e1d41df1101,0x1df29f9f41df2e1e,0xf2e1251df1000915,0x80501139f111351d,0x20404021e05080,0x10049f000551df0,0x851df000751df00,0xe1de010afe063f6e,0x80571e1959f46f91,0x41442b1201115780,0xdf2b2b7b51df22b0,0xd51df2b2b7c51,0xf2b2b7e51df2b2b7,0xdf07073f75e0f51d,0x70770df102b1770,0xa0a0014f00f0f007,0x1010a0a01001100,0x112b710107b107b1,0xf3b3b161df7061df,0x805079f1712b769,0x402de091f6e0805,0xdf000461df000204,0xdf002b0001000561,0xdfde0661dfde0670,0x356f99f389f99761,0x4f080fc4f5e03993,0x6060c4f0c4fc4f0c,0xf00c2f0805680560,0x1df00a0a0a0a0065,0x4f670dfa74fa0066,0x7b07b07b07b07b07,0x47bd61dfa9f207b0,0xdf66f3b4b9f47b20,0xe9fd9f66c9f3b071,0x1dff5f618f6471df,0xb3b3b663b671df57,0x8051e013b2b6162,0x20404021e0508,0xf11e0f9f000771df,0xa71df2b1e0971d,0x6f0efe0a1f6e0c4f,0x3b84fc71df3b9e07,0x3b663b86f66e71df,0xc4f74fa53808053,0x81df04344081df32,0x381df64f3281df21,0xaf581dfd5f3481df,0xf38e02b913192b30,0x30303670df030b1,0xa0a0075f0001f003,0x76f0074fa00a090,0x781df30303030303,0x1df981df3881df99,0x2528252e239933a8,0x22020ce290f21e48,0x2221e4249e01e424,0x22b81df2222b2221,0xe424e421e4c81df2,0xdff81df1af1196f1,0x2af291df191df091,0x5228288225213af1,0x42402220222591df,0xdf2222b22212221e,0xe41e2791df222691,0x9e01e4249e2a0f21,0x91df11891dfae424,0xdfc91df4afa91df9,0x2e21f91df15afd91,0xe2c1f21e48252825,0x249e01e42422020c,0x1222444122212224,0xb91e13e425e41222,0x2528282521e193b3,0x1df2224240222022,0x2224441a1df2220a,0x1e23a1df2222a1df,0x1e4249e2b0f21e4,0x1df91e16e422e49e,0x28252e21e196af4a,0x20ce283f222e4825,0x224249e01e424220,0x227a1df2226a1df2,0x429e421e42b22212,0xdf39a1df118a1df4,0x25219133ba1dfaa1,0x4240222022252828,0xda1df222ca1df222,0x41e24442b2221222,0xe01e4249e2d1f21e,0x633b113b2e426e49,0x81572e1717191336,0xf60df171e1f78157,0xf1125f42f17171e1,0x2bea1df2b07c7f87,0x6facf3cfdbf2b70,0x761df2b71d41df17,0x22b4127781df3b3b,0xdf2e1891df196f41,0x74bf2b71e13b18a1,0xdf2b2b7fa1df2b2b,0xf2b71111b1df10b1,0xb6f173b1df3b3ba6,0xdf158e1f1f7e12b7,0x2f2e1818151815b1,0xf421df08febf1e1d,0x6b1df1011102e116,0x4126e19c71df66f9,0xf3e11b1df2e14121,0x1e197af7b1df914b,0x111ab1df2e19b1df,0x10151818151118af,0x14141210111cb1df,0xeb1df9af4e12b112,0x6e10c1dffb1df1e1,0xffbf1e1e2fae193f,0x1df2e198fbcfb01d,0xfee1984f071df906,0x3c1df2c1df911c1d,0x4bf15714c1df1e19,0xf2b07c6f52b78188,0x41412702b2b76c1d,0x2b2b72b2b711122b,0xe1717baf2b2b7aaf,0x14bf14bf17102f72,0x1f2fc3f171714bf1,0xfc01df0cfb5fa5f1,0x3b3b89f7117a8fcc,0xe1991df11af881df,0x1112b713b19a1df2,0x1df3b3bd6f11c1df,0xac3bc1df1712b7ac,0xfc383538352e3ac3,0xd1e39393acac3ac,0x1df03d7f97f3300f,0x4f30ec1dfdc1dfcc,0x8f28fd01dfbf0df6,0xfc9f3161df99f8fb,0x1df432343233e71d,0xf2e39393a91df3f8,0xb913192b32df6fe6,0xd6f99a6f37f94f32,0x3f6fe6feafdafcaf,0xcab0cab0c399394f,0xb0cab6d0cab0cab0,0xb0c0cab0cab0c0ca,0xf5d1df50cab0c0ca,0x80c8ab50c8ab6d1d,0xabf8bfebeb35f52f,0x9f3bc8f38f4cff7f,0x981df6699f3b46f2,0xd1df0618f607d1df,0xeb4afeb091df07f8,0xaa1dfeb4a1dfeb3b,0x4627f17f2fafeb66,0x7b1df3b40bf4eb26,0xeafdafcaf3b2c1df,0x37fa4f43fa4f33f6,0xe1df661e1df3b43f,0x613b2b6162b3b3b2,0xf065686865633f2d,0x5e1dff5f61bf3e1d,0x6f26e1df4641c260,0x7e1df3b2b6acf6fe,0xb9e1df3b168e1df1,0xd62d0c33f6ae1df2,0x62d67d2d62d62d62,0xc45fcd2e62d62d2d,0x1df1cfbbf9bf1c1,0x9f151df3bd8f23ff,0x1dfa81df6656f3b5,0xf1c3b1cc91df1c19,0xf3b1c66ba1df1c6a,0x6f6fe6f3b3c1df7a,0x1dfce1dfbe1df33f,0x8837f3533b663bde,0x3fe1df5ee1df383,0xdfd5f31f1df0f1df,0xfa4f2343432302f1,0xdf13f1df92b30c43,0x1df2b5f1df9134f1,0xe3fb3fb3ac94f36f,0xb3fb337ffb3fb8d2,0x3fdd337f3337f3f,0xfef0df1f0df24f33,0xf9909f141df44f5c,0x3291df386fd9f369,0xb1df2e39393d91df,0xfa4f94f3ac1df993,0xe1dfce1dfbe1df43,0x31338f1df99b4f3d,0x53420df1319d32e1,0x819f1df2b5382b81,0x7f1111fed13131e1,0xf54f6cfff0dfcbfa,0xb302baf1df2b0326,0xb3b32b71251df172,0x23412315af12af33,0xdf2b2b313131e141,0xf172b3cf1df2bbf1,0x1e1df3b32b719b1d,0xbf2e12b2b9b4f33b,0x815ce112f8e12b92,0x1df1e155f18151,0x96691e136fe5f7cf,0x2ae1ef1df1011101,0x6691e1b6f1412141,0x1002df2e1ff1df19,0x81815912b5e12bf1,0x9092b7102df90759,0x202df92b72941412,0x112b2b9302df92b7,0xdf191c0f92e19191,0x191210df112b1210,0xe7f34f1121f62f19,0x441df48f8cf101df,0x91df13af96697117,0x1df112b719192e1f,0xf1df962e1df6974c,0x8151402df1e12b98,0x111502df1015181,0x602df11121414121,0x6e12b2e1702df111,0x201df1e1f3fae1ad,0x9f2e1e8f58fc11df,0x3bc1dfee133b3b37,0x402df3e133b3b]) n37_cfg n37_l8 n37_len8 rfl (by decide +kernel)
def n37_d9 : List (List Nat) := n37_d9_0
theorem n37_l9 : LevelN true n37_T 9 n37_d9 := n37_l9_0
def n37_x9 := toC16 n37_d9
set_option maxHeartbeats 0 in
theorem n37_len9 : 35 = n37_d9.length := by decide +kernel
def n37_d10_0 := Packed.states xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l10_0 : LevelN true n37_T 10 n37_d10_0 := levelStep_fast (nl := 35) (nx := n37_x9) (decHints n37_P 47 [0xf44bc8c9e84c6e8,0xc4d71f61f3ddccc5,0x81f70f60f9c7c5de,0x480f491f473f463f,0x1fa0f90f4b1f4a1f,0xf1fe1fd1f83fb0fc,0x6dfc02f93f]) n37_cfg n37_l9 n37_len9 rfl (by decide +kernel)
def n37_d10 : List (List Nat) := n37_d10_0
theorem n37_l10 : LevelN true n37_T 10 n37_d10 := n37_l10_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 11 := lowSearch n37_B n37_l10 (by decide +kernel)

def raw : Nat := 13903714807950076416
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n37_T) (V := 13) (p0 := 16) (p1 := 18) (p2 := 27) (p3 := 59)
    (by decide +kernel) (by decide +kernel) n37_B n37_L h hlt

end PEqualNP.Outside.V_meta_130089__k13

theorem PEqualNP.Outside.V_meta_130089__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13903714807950076416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13903714807950076416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130089__k13.upper, PEqualNP.Outside.V_meta_130089__k13.lower⟩
