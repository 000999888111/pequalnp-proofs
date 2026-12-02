import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128098__k13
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0x8888888888888888
def w4 : Nat := 0xeeeeeeeeeeeeeeee
def w5 : Nat := 0xf2f2f2f2f2f2f2f2
def w6 : Nat := 0xd0d0d0d0d0d0d0d0
def w7 : Nat := 0xf4f4f4f4f4f4f4f4
def w8 : Nat := 0xb0b0b0b0b0b0b0b0
def w9 : Nat := 0xa0a0a0a0a0a0a0a0
def w10 : Nat := 0xfafafafafafafafa
def w11 : Nat := 0xcececececececece
def w12 : Nat := 0xc4c4c4c4c4c4c4c4
def w13 : Nat := 0xdcdcdcdcdcdcdcdc
def w14 : Nat := 0x8c8c8c8c8c8c8c8c
def w15 : Nat := 0xc0c0c0c0c0c0c0c0
def w16 : Nat := 0xfcfcfcfcfcfcfcfc
def w17 : Nat := 0xaeaeaeaeaeaeaeae
def w18 : Nat := 0xa2a2a2a2a2a2a2a2
def w19 : Nat := 0xbabababababababa
def w20 : Nat := 0x8a8a8a8a8a8a8a8a
def w21 : Nat := 0x2222222222222222
def w22 : Nat := 0x4444444444444444
def w23 : Nat := 0xa0a0a0a0a0a0a0a
def w24 : Nat := 0x5050505050505050
def w25 : Nat := 0xc0c0c0c0c0c0c0c
def w26 : Nat := 0x3030303030303030
def w27 : Nat := 0xff00ff00ff00ff00
def w28 : Nat := 0xcc00cc00cc00cc
def w29 : Nat := 0xf300f300f300f300
def w30 : Nat := 0xc0ccc0ccc0ccc0cc
def w31 : Nat := 0xcc00cc00cc00cc00
def w32 : Nat := 0xf000f000f000f000
def w33 : Nat := 0xf000f000f000f00
def w34 : Nat := 0xffaaffaaffaaffaa
def w35 : Nat := 0xfcfcccccfcfccccc
def w36 : Nat := 0xffff0000ffff0000
def w37 : Nat := 0xc0c0f0f0c0c0f0f0
def w38 : Nat := 0xf0f00000f0f00000
def w39 : Nat := 0xf0f00000f0f0
def w40 : Nat := 0xfcfc0000fcfc0000
def w41 : Nat := 0x3333000033330000
def w42 : Nat := 0xf3f3f0f0f3f3f0f0
def w43 : Nat := 0xff00f000ff00f0
def w44 : Nat := 0xccccfcfcccccfcfc
def w45 : Nat := 0xffffccccffffcccc
def w46 : Nat := 0xfffff0f0fffff0f0
def w47 : Nat := 0xf0f00000f0f0000
def w48 : Nat := 0xf0ff0f00f0ff0f0
def w49 : Nat := 0xf0f0c0c0f0f0c0c0
def w50 : Nat := 0xf0fbf000f0fbf000
def w51 : Nat := 0xff44ff44ff44ff44
def w52 : Nat := 0xf040f044f040f044
def w53 : Nat := 0xffffff00ffffff00
def w54 : Nat := 0xddddddccddddddcc
def w55 : Nat := 0xf0c0f0c0f0c0f0c0
def w56 : Nat := 0xffccff00ffccff00
def w57 : Nat := 0x888888cc888888cc
def w58 : Nat := 0xcccccc00cccccc00
def w59 : Nat := 0xf0c0f0ccf0c0f0cc
def w60 : Nat := 0xaaaaaaeeaaaaaaee
def w61 : Nat := 0xbbbbbbaabbbbbbaa
def w62 : Nat := 0x3333330033333300
def w63 : Nat := 0xfaeafaeefaeafaee
def w64 : Nat := 0xa2a0a220a2a0a22
def w65 : Nat := 0x333333cc333333cc
def w66 : Nat := 0xbbbbbbeebbbbbbee
def w67 : Nat := 0xfcccfcccfcccfccc
def w68 : Nat := 0xf0c0f0f0f0c0f0f0
def w69 : Nat := 0xf040f050f040f050
def w70 : Nat := 0xbbb0baa0bbb0baa
def w71 : Nat := 0x5555550055555500
def w72 : Nat := 0xf040f040f040f04
def w73 : Nat := 0xf0f0f000f0f0f00
def w74 : Nat := 0xff00aa00ff00aa
def w75 : Nat := 0xbbbbbb00bbbbbb00
def w76 : Nat := 0xf0f0f000f0f0f000
def w77 : Nat := 0xffffffaaffffffaa
def w78 : Nat := 0xcccc8888cccc8888
def w79 : Nat := 0xffccffccffccffcc
def w80 : Nat := 0x3333222233332222
def w81 : Nat := 0xffccff88ffccff88
def w82 : Nat := 0xccffcceeccffccee
def w83 : Nat := 0xf0c0f0c0f0c0f0c
def w84 : Nat := 0xcccccc88cccccc88
def w85 : Nat := 0x3333332233333322
def w86 : Nat := 0x330033cc330033cc
def w87 : Nat := 0xcc000000cc
def w88 : Nat := 0x888888aa888888aa
def w89 : Nat := 0xcccc0000cccc
def w90 : Nat := 0xcccc0000cccc0000
def w91 : Nat := 0xff000000ff0000
def w92 : Nat := 0xffff3300ffff3300
def w93 : Nat := 0xffffffccffffffcc
def w94 : Nat := 0x5555554455555544
def w95 : Nat := 0x3300330033003300
def w96 : Nat := 0xf000f000f000f0
def w97 : Nat := 0x33000000330000
def w98 : Nat := 0xbb00bb00bb00bb00
def w99 : Nat := 0xbb00aa00bb00aa
def w100 : Nat := 0xc8c8c8c8c8c8c8c8
def w101 : Nat := 0xff00ee00ff00ee
def w102 : Nat := 0xff00ffeeff00ffee
def w103 : Nat := 0xeeeeee00eeeeee00
def w104 : Nat := 0x1111110011111100
def w105 : Nat := 0xff00ff44ff00ff44
def w106 : Nat := 0xffffaaaaffffaaaa
def w107 : Nat := 0x4444440044444400
def w108 : Nat := 0xff00ffccff00ffcc
def w109 : Nat := 0xff33ff22ff33ff22
def w110 : Nat := 0xffeeffeeffeeffee
def w111 : Nat := 0x5544554455445544
def w112 : Nat := 0xffcc0000ffcc
def w113 : Nat := 0xff55ff44ff55ff44
def w114 : Nat := 0x5555444455554444
def w115 : Nat := 0xff00cc00ff00cc
def w116 : Nat := 0xaaaaeeeeaaaaeeee
def w117 : Nat := 0xeeeeeeaaeeeeeeaa
def w118 : Nat := 0xee00ee00ee00ee
def w119 : Nat := 0xffffeeeeffffeeee
def w120 : Nat := 0xeeee0000eeee
def w121 : Nat := 0x44004400440044
def w122 : Nat := 0xffff4444ffff4444
def w123 : Nat := 0x444400004444
def w124 : Nat := 0x3232323232323232
def w125 : Nat := 0xaaeeaaeeaaeeaaee
def w126 : Nat := 0xffff00ccffff00cc
def w127 : Nat := 0xeaeaeaeaeaeaeaea
def w128 : Nat := 0xf0f03030f0f03030
def w129 : Nat := 0xf0f0f0f0f0f00000
def w130 : Nat := 0xff11ff11ff11f010
def w131 : Nat := 0xaa00aa00aa00aa
def w132 : Nat := 0xc0c0c0c0c0c0f0f0
def w133 : Nat := 0xff00f000ff00f000
def w134 : Nat := 0xffffffffffff0000
def w135 : Nat := 0xcceecceecceeccee
def w136 : Nat := 0xff00f000ff00f0f0
def w137 : Nat := 0xff000000ff00
def w138 : Nat := 0xccccccccccccfcfc
def w139 : Nat := 0xff22ff22ff22ff22
def w140 : Nat := 0xcfcfcfcfcfcfcccc
def w141 : Nat := 0x3311331133113010
def w142 : Nat := 0xf0f0f0f0f0ff0f0
def w143 : Nat := 0xfff0f0f0fff00000
def w144 : Nat := 0xf0f0f0f0f0f0000
def w145 : Nat := 0xffffffff00000000
def w146 : Nat := 0xffff0000f0f0
def w147 : Nat := 0xffff0000fffff0f0
def w148 : Nat := 0xfcfcfcfcfcfccccc
def w149 : Nat := 0xfffffffffffff0f0
def w150 : Nat := 0xfff0fff0fff0ff00
def w151 : Nat := 0xfffff0f0ffff0000
def w152 : Nat := 0x3333333333333030
def w153 : Nat := 0x3322332233223322
def w154 : Nat := 0xcfcfcfcfcfcf0000
def w155 : Nat := 0xff00ff00ff000000
def w156 : Nat := 0xf0f0f0f0
def w157 : Nat := 0xffffffffcccccccc
def w158 : Nat := 0xf0f3f0f3f0f30000
def w159 : Nat := 0xf0c0f0c0f0cffcc
def w160 : Nat := 0xffccffccffcc0000
def w161 : Nat := 0x22002200220022
def w162 : Nat := 0x3333333333330000
def w163 : Nat := 0xfff0fff0fff00000
def w164 : Nat := 0xf0000000f00
def w165 : Nat := 0xff00ff00ff0000
def w166 : Nat := 0xf0f0fff0f0f0ccc0
def w167 : Nat := 0xf0f0fff0f0f0ff00
def w168 : Nat := 0xff55ff55ff55f050
def w169 : Nat := 0xff000000ff000000
def w170 : Nat := 0xfffff0f0
def w171 : Nat := 0xffffffff0000f0f0
def w172 : Nat := 0xfffffffff0f0f0f0
def w173 : Nat := 0xf0f0
def w174 : Nat := 0xfcfcfcfcfcfc0000
def w175 : Nat := 0xffff3030ffff3030
def w176 : Nat := 0x3030303030300000
def w177 : Nat := 0xf0f0f0f0c0c0c0c0
def w178 : Nat := 0xffff0000cccc
def w179 : Nat := 0x3333303033333030
def w180 : Nat := 0x3333333330303030
def w181 : Nat := 0xccccccccfcfcfcfc
def w182 : Nat := 0xffffffffffffcccc
def w183 : Nat := 0xf0f0f0f0f0f0c0c0
def w184 : Nat := 0xfcfcfcfc
def w185 : Nat := 0xffccffcc
def w186 : Nat := 0xff300000ff30
def w187 : Nat := 0xfff00000fff0
def w188 : Nat := 0xf0f0f0f0c0c0c0c
def w189 : Nat := 0xf0eef0eef0eef0ee
def w190 : Nat := 0xf0e2f0e2f0e2f0e2
def w191 : Nat := 0xffccffccf0c0f0c0
def w192 : Nat := 0xffccffcc0f0c0f0c
def w193 : Nat := 0xf0f0f0f0fffcfffc
def w194 : Nat := 0xfffff0c0fffff0c0
def w195 : Nat := 0xf0c00000f0c
def w196 : Nat := 0xffccf0c0ffccf0c0
def w197 : Nat := 0xffccffccffccf0c0
def w198 : Nat := 0xffccffccffcc0f0c
def w199 : Nat := 0xfff0fff0fff0ccc0
def w200 : Nat := 0xfffff0f0ffffc0c0
def w201 : Nat := 0xf0f0fffff0f0fcfc
def w202 : Nat := 0x3330333033300000
def w203 : Nat := 0xfff0fff0fff0fff0
def w204 : Nat := 0xfffcfffcfffccccc
def w205 : Nat := 0xff0fff0fff0f0000
def w206 : Nat := 0x3333303033330000
def w207 : Nat := 0xff00ff00ff00f0
def w208 : Nat := 0xf0f0f0f0f0f0c0c
def w209 : Nat := 0xf3f3f3f3f3f3f0f0
def w210 : Nat := 0xfafafafafafaaaaa
def w211 : Nat := 0x5555505055555050
def w212 : Nat := 0x5555555555550000
def w213 : Nat := 0xf0f00000f0ff0f0
def w214 : Nat := 0xf0f0f0f0f0f0f000
def w215 : Nat := 0xf0f0f0f0f0f0f00
def w216 : Nat := 0xf0f0fff0f0f0fff0
def w217 : Nat := 0xf0f3f0f3f0f3f0f0
def w218 : Nat := 0x3033303330333030
def w219 : Nat := 0xffff00000000
def w220 : Nat := 0xfff0fff0
def w221 : Nat := 0xffffffff00f000f0
def w222 : Nat := 0xff00ff00f000f0
def w223 : Nat := 0xf0f0f0f0fff0fff0
def w224 : Nat := 0xfffffcfcfffffcfc
def w225 : Nat := 0xfcfc0000fcfc
def w226 : Nat := 0xfffffffffcfcfcfc
def w227 : Nat := 0x303000003030
def w228 : Nat := 0xffffffff30303030
def w229 : Nat := 0x30303030
def w230 : Nat := 0xff30ff30ff30ff30
def w231 : Nat := 0x3330333033303330
def w232 : Nat := 0xcfcccfcccfcccfcc
def w233 : Nat := 0xffff0000fcfc
def w234 : Nat := 0xffff0000fffffcfc
def w235 : Nat := 0xccccffccccccffcc
def w236 : Nat := 0xccccccccffccffcc
def w237 : Nat := 0xfcfcfcfcfffcfffc
def w238 : Nat := 0x303030303030000
def w239 : Nat := 0xffff0030ffff0030
def w240 : Nat := 0xffffffff00300030
def w241 : Nat := 0xffff00003030
def w242 : Nat := 0xffff0000ffff3030
def w243 : Nat := 0x30303030ff30ff30
def w244 : Nat := 0xfffffffff0c0f0c0
def w245 : Nat := 0xffffffff0f0c0f0c
def w246 : Nat := 0xf0c0f0c
def w247 : Nat := 0xafaeafaeafaeafae
def w248 : Nat := 0xffff0f0cffff0f0c
def w249 : Nat := 0xffcc0f0cffcc0f0c
def w250 : Nat := 0xf0f0f0c0f0f0f0c
def w251 : Nat := 0xf0f0f0f0f0c0f0c
def w252 : Nat := 0xffff0000ffffffcc
def w253 : Nat := 0x333000003330
def w254 : Nat := 0xffffccfcffffccfc
def w255 : Nat := 0x333300003030
def w256 : Nat := 0xffffccccfffffcfc
def w257 : Nat := 0xffff0f0fffff0c0c
def w258 : Nat := 0xf0fff0fff0fcf0fc
def w259 : Nat := 0xfeeefeeefeeefeee
def w260 : Nat := 0xff00ff00ff00ff0
def w261 : Nat := 0xccccccccfffcfffc
def w262 : Nat := 0xffff0000fffffff0
def w263 : Nat := 0xccfcccfcccfcccfc
def w264 : Nat := 0xffff00f0ffff00f0
def w265 : Nat := 0x3333333300300030
def w266 : Nat := 0xffff000000f0
def w267 : Nat := 0xefeeefeeefeeefee
def w268 : Nat := 0xffffffffff00ff00
def w269 : Nat := 0xfffffff0fffffff0
def w270 : Nat := 0xffffffffffffff00
def w271 : Nat := 0xccccccccfffffcfc
def w272 : Nat := 0x3333333300003030
def w273 : Nat := 0xffff3333ffff3030
def w274 : Nat := 0xccccffffccccfcfc
def w275 : Nat := 0x3333000033333030
def w276 : Nat := 0xc0c0f0c0c0c0f0c
def w277 : Nat := 0x3030333030303330
def w278 : Nat := 0xeeeeeeeeffeeffee
def w279 : Nat := 0xc0c0c0c0f0c0f0c
def w280 : Nat := 0x3030303033303330
def w281 : Nat := 0xf0fff0fff0fff0f0
def w282 : Nat := 0x33003300330000
def w283 : Nat := 0x3333333333333300
def w284 : Nat := 0xccffccffccffcccc
def w285 : Nat := 0xf000f000f000f0f0
def w286 : Nat := 0xff00ff00
def w287 : Nat := 0xfffcfffcfffcfffc
def w288 : Nat := 0xfc00fc00fc00fc
def w289 : Nat := 0x300030003000300
def w290 : Nat := 0x30003000300030
def w291 : Nat := 0xcf00cf00cf00cf00
def w292 : Nat := 0xffffffffffccffcc
def w293 : Nat := 0xf3f0f3f0f3f0f3f0
def w294 : Nat := 0xc0f0c0f0c0f0c0f0
def w295 : Nat := 0xff00ff00cc00cc
def w296 : Nat := 0xfffffffffff0fff0
def w297 : Nat := 0xf0000000f0
def w298 : Nat := 0xf000f0
def w299 : Nat := 0xff00fff0ff00fff0
def w300 : Nat := 0xff00ff00fff0fff0
def w301 : Nat := 0xf0f000f0f0f000f0
def w302 : Nat := 0xf0f0f0f000f000f0

def s0_T : Nat := 0xe2e2e2e2e2e2e2e2
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x2,0x20,0x40,0x80]
def s0_QM : List Nat := [0x1,0x4,0x8,0x10]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40]
def s1_QM : List Nat := [0x1,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s1_d_2 : List (List Nat) := [[w3,w4,w2],[w0,w1,w5],[w0,w1,w6],[w0,w1,w7],[w0,w8,w1],[w9,w1,w10],[w0,w11,w2],[w0,w12,w2],[w0,w13,w2],[w14,w0,w2],[w0,w15,w16],[w17,w1,w2],[w18,w1,w2],[w19,w1,w2],[w20,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 15 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w0,w1,w2],[w0,w1,w4,w2],[w21,w0,w1,w2],[w22,w0,w1,w2],[w9,w0,w1,w2],[w0,w1,w2,w10],[w23,w0,w1,w2],[w24,w0,w1,w2],[w0,w15,w1,w2],[w0,w1,w2,w16],[w25,w0,w1,w2],[w26,w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 15) (nx := s1_x_2) (decHints s1_P 18 [0xb22a98711654300,0x3b2b1b]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 12 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 12) (nx := s1_x_3) (decHints s1_P 12 [0xb2a987165430]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 0x3a3a3a3a3a3a3a3a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x8,0x10,0x20]
def s2_QM : List Nat := [0x1,0x4,0x40,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0xcacacacacacacaca
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x2,0x8,0x40,0x80]
def s3_QM : List Nat := [0x1,0x4,0x10,0x20]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x8,0x20]
def s4_QM : List Nat := [0x1,0x10,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x3e3e3e3e3e3e3e3e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x4,0x8,0x10,0x20]
def s5_QM : List Nat := [0x1,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w1,w5],[w11,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w1,w4,w2],[w21,w1,w2],[w1,w2,w10],[w23,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [0x10]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x3210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x7a7a7a7a7a7a7a7a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x8,0x10,0x20,0x40]
def s6_QM : List Nat := [0x1,0x4,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w0,w6],[w20,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w3,w0,w2],[w21,w0,w2],[w0,w15,w2],[w26,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [0x10]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x4848484848484848
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,6],[0,1,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x8,0x40]
def s7_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w3,w15],[w25,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w3,w1,w2],[w22,w1,w2],[w0,w15,w1],[w25,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [0x1010]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x1212121212121212
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x10]
def s8_QM : List Nat := [0x1,0x4,0x8,0x20,0x40,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w4,w16],[w21,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w1,w4,w2],[w21,w1,w2],[w0,w1,w16],[w26,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 4 [0x1010]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x7474747474747474
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x4,0x10,0x20,0x40]
def s9_QM : List Nat := [0x1,0x2,0x8,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 0xffe2ffe2ffe2ffe2
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,5,6,7,8,9,10,11,12,13,14,15],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_QM : List Nat := [0x1,0x4,0x8,0x10]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x1ddc1ddc1ddc1ddc
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (0x5555555555555555,5,[1,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,6,7,8,10,11,12],[0,1,5,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x4,0x8,0x10,0x40,0x80,0x100,0x400,0x800,0x1000]
def s11_QM : List Nat := [0x1,0x2,0x20,0x200,0x2000,0x4000,0x8000]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x8fe0]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0xdcc0dcc0dcc0dcc
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,6,7,8,10,11],[0,1,4,5,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x4,0x8,0x40,0x80,0x100,0x400,0x800]
def s12_QM : List Nat := [0x1,0x2,0x10,0x20,0x200,0x1000,0x2000,0x4000,0x8000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0xfe02fe02fe02fe02
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,9,10,11,12,13,14,15],[0,2,3,4,5,6,7,8])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x2,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s13_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x80,0x100]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0x5c405c405c405c4
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],true),(0x5555555555555555,3,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,6,7,8,10],[0,1,3,4,5,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x4,0x40,0x80,0x100,0x400]
def s14_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,1,0,3]]
def s14_d_3 : List (List Nat) := [[w1,w2,w10,w27],[w28,w0,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [0x3210]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 0x7ee07ee07ee07ee
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,5,[0,1,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,8,9,10],[0,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x100,0x200,0x400]
def s15_QM : List Nat := [0x1,0x10,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x8fe0]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 0x2ea02ea02ea02ea
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x200]
def s16_QM : List Nat := [0x1,0x4,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 0xf0e2f0e2f0e2f0e2
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,5,6,7,12,13,14,15],[0,2,3,4,8,9,10,11])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000]
def s17_QM : List Nat := [0x1,0x4,0x8,0x10,0x100,0x200,0x400,0x800]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0x0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0xf202f202f202f202
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,9,12,13,14,15],[0,2,3,4,5,6,7,8,10,11])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x2,0x200,0x1000,0x2000,0x4000,0x8000]
def s18_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x800]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 0xfacafacafacafaca
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,6,7,9,11,12,13,14,15],[0,2,4,5,8,10])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x2,0x8,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x4,0x10,0x20,0x100,0x400]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0x0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 0xf8c8f8c8f8c8f8c8
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,6,7,11,12,13,14,15],[0,1,2,4,5,8,9,10])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x8,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x100,0x200,0x400]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 0x232023202320232
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,4,5,9],[0,2,3,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x2,0x10,0x20,0x200]
def s21_QM : List Nat := [0x1,0x4,0x8,0x40,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 4095 4 12 4096 68736258049 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0x35c435c435c435c4
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],true),(0xcccccccccccccccc,3,[0,2,3],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,6,7,8,10,12,13],[0,1,3,4,5,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x4,0x40,0x80,0x100,0x400,0x1000,0x2000]
def s22_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x200,0x800,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 8 8 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,2,3,8,9,1,4,5,6,7,10,11,12]]
def s22_d_2 : List (List Nat) := [[w23,w1,w29],[w23,w30,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 2 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w29],[w0,w30,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 2) (nx := s22_x_2) (decHints s22_P 2 [0x43]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w0,w15,w1,w2,w27],[w25,w0,w1,w2,w27],[w0,w31,w1,w2,w27],[w0,w1,w32,w2,w27],[w33,w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 13 [0x9428051731605]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 5 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 5) (nx := s22_x_4) (decHints s22_P 17 [0xb211a24234e053e0,0x1b110]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 0x37ee37ee37ee37ee
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,5,[0,1,3],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,5,6,7,8,9,10,12,13],[0,4,11,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000]
def s23_QM : List Nat := [0x1,0x10,0x800,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0xcfe0]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 0x32ea32ea32ea32ea
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,12,13],[0,2,4,8,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x200,0x1000,0x2000]
def s24_QM : List Nat := [0x1,0x4,0x10,0x100,0x400,0x800,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0xeee2eee2eee2eee2
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x2,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s25_QM : List Nat := [0x1,0x4,0x8,0x10,0x100,0x1000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0x0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0x777e777e777e777e
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,5,[0,1,2],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,6,8,9,10,12,13,14],[0,7,11,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s26_QM : List Nat := [0x1,0x80,0x800,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 15 12 4 16 18764998447377 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0xbfe0]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 0x30e030e030e030e
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,8,9],[0,4,5,6,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x2,0x4,0x8,0x100,0x200]
def s27_QM : List Nat := [0x1,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x7e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 0x1d101d101d101d10
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],true),(0x5555555555555555,3,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,8,10,11,12],[0,1,2,3,5,6,7,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x10,0x100,0x400,0x800,0x1000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x2000,0x4000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,1,0,3]]
def s28_d_3 : List (List Nat) := [[w1,w4,w2,w27],[w33,w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 2 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 2) (nx := s28_x_3) (decHints s28_P 4 [0x3210]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0x3f3a3f3a3f3a3f3a
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,8,9,10,11,12,13],[0,2,6,7,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x2,0x8,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s29_QM : List Nat := [0x1,0x4,0x40,0x80,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0x0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 0x2e2a2e2a2e2a2e2a
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,9,10,11,13],[0,2,4,6,7,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x2,0x8,0x20,0x200,0x400,0x800,0x2000]
def s30_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x1000,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 0x373a373a373a373a
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s31_B s9_B s9_L (by decide +kernel)
def s31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,8,9,10,12,13],[0,2,6,7,11,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x2,0x8,0x10,0x20,0x100,0x200,0x400,0x1000,0x2000]
def s31_QM : List Nat := [0x1,0x4,0x40,0x80,0x800,0x4000,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,2,4,3]]
def s31_d_4 : List (List Nat) := [[w0,w1,w2,w27,w34]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0x2]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 1 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 1) (nx := s31_x_4) (decHints s31_P 14 [0x1e11e024323e01e1,0x3e0]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 0x408040804080408
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
def s32_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,10],[0,1,2,4,5,6,7,8,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x8,0x400]
def s32_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 16383 2 14 16384 16385 268435455 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0xae0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 0xeae0eae0eae0eae0
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[5,6,7,9,11,13,14,15],[0,1,2,3,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x100,0x400,0x1000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := [[w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 0x1dfcdc001dfcdc
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s34_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s34_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s34_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (0x55005500550055,5,[1,2,4],false) := mkSlice (w := 0) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (0xffff0000ffff0000,4,[0,1,2,3],true) := mkSlice (w := 16) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s34_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true) := mkSlice (w := 4) s34_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (0xf000f000f000f0,3,[0,1,4],true) := mkSlice (w := 4) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (0x505050505050505,3,[1,3,4],false) := mkSlice (w := 0) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (0xff000000ff0000,3,[0,1,2],true) := mkSlice (w := 16) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (0x3030303030303030,3,[0,3,4],true) := mkSlice (w := 4) s34_B s0_B s0_L (by decide +kernel)
def s34_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0x55005500550055,5,[1,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true),(0xf000f000f000f0,3,[0,1,4],true),(0x505050505050505,3,[1,3,4],false),(0xff000000ff0000,3,[0,1,2],true),(0x3030303030303030,3,[0,3,4],true)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(2,[(2,1,3)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(0,[(0,2,3)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,3,4,6,7,10,11,12,13,14,15,16,18,19,20],[0,1,5,8,9,17,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x4,0x8,0x10,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000]
def s34_QM : List Nat := [0x1,0x2,0x20,0x100,0x200,0x20000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 16 16 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[2,5,0,1,3,6,11,7,8,4,9,10,16,17,14,12],[18,19,20,21,22,23,15,24,13,25,26]]
def s34_d_4 : List (List Nat) := [[w4,w2,w35,w27,w36],[w37,w1,w27,w34,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 2 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w1,w4,w38,w2,w27,w36],[w39,w1,w4,w2,w27,w36],[w0,w1,w38,w16,w27,w36],[w0,w1,w2,w40,w27,w36],[w41,w0,w1,w42,w27,w36],[w0,w1,w42,w27,w36],[w41,w0,w37,w1,w27,w36],[w0,w37,w1,w27,w36],[w0,w1,w2,w35,w27,w36],[w43,w0,w1,w2,w36],[w0,w1,w44,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 2) (nx := s34_x_4) (decHints s34_P 22 [0xa4b788776654b01b,0x5a66881ba2b]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 11 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w1,w4,w2,w27,w36],[w0,w1,w2,w16,w27,w36],[w26,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w45],[w41,w0,w1,w2,w27,w36],[w0,w1,w38,w2,w27,w36],[w0,w1,w2,w27,w36,w46],[w39,w0,w1,w2,w27,w36],[w47,w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 11) (nx := s34_x_5) (decHints s34_P 237 [0x1e92e495e49e00e3,0x84343001e962b61b,0x75b870e085050e08,0xe0534437116b2872,0x50adb00611525620,0x43430b0b00655600,0xb21271151011e00b,0x78b77b5013443000,0x3b1e023b3b2ab59b,0xabb4343a1b00103b,0x525bb21155b50cb0,0x1434313886651157,0x2170e15876010764,0xb0344311eb182121,0xba2b11210b25101f,0x3443151150b4b5a0,0x8866552782110760,0x151567]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 9 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 9) (nx := s34_x_6) (decHints s34_P 27 [0x2b01e33e24e31b33,0xb1e27b06b01e25b0,0x1e2cbab9b8]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 0xffe2f0e2ffe2f0e2
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s35_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s35_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s35_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s35_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) s35_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (0xff000000ff,3,[0,1,2],false) := mkSlice (w := 0) s35_B s0_B s0_L (by decide +kernel)
def s35_Z : List SliceD := [(0xffff0000ffff,4,[0,1,2,3],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0x3333333333333333,4,[0,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true),(0xff000000ff,3,[0,1,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,5,6,7,12,13,14,15,17,21,22,23,24,25,26,27,28,29,30,31],[0,2,3,4,8,9,10,11,16,18,19,20])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x2,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s35_QM : List Nat := [0x1,0x4,0x8,0x10,0x100,0x200,0x400,0x800,0x10000,0x40000,0x80000,0x100000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 6 6 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[2,1,0,4,3,5]]
def s35_d_5 : List (List Nat) := [[w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 10 [0x1221054300]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 0xf1dfcdc0f1dfcdc
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s36_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s36_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s36_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s36_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true) := mkSlice (w := 4) s36_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (0xffff0000ffff0000,4,[0,1,2,3],true) := mkSlice (w := 16) s36_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (0x3333000033330000,3,[0,2,3],true) := mkSlice (w := 16) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (0x3030303030303030,3,[0,3,4],true) := mkSlice (w := 4) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (0xff000000ff0000,3,[0,1,2],true) := mkSlice (w := 16) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_10 : SliceProp true s36_R s36_T (0xf000f000f000f0,3,[0,1,4],true) := mkSlice (w := 4) s36_B s0_B s0_L (by decide +kernel)
def s36_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x3333333333333333,6,[0,2,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true),(0xffff0000ffff0000,4,[0,1,2,3],true),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0x3333000033330000,3,[0,2,3],true),(0x3030303030303030,3,[0,3,4],true),(0xff000000ff0000,3,[0,1,2],true),(0xf000f000f000f0,3,[0,1,4],true)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_10
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(1,[(0,1,3)]),(0,[(0,2,3)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,3,4,6,7,10,11,12,13,14,15,16,18,19,20,24,25,26,27],[0,1,5,8,9,17,21,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x4,0x8,0x10,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000]
def s36_QM : List Nat := [0x1,0x2,0x20,0x100,0x200,0x20000,0x200000,0x400000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 13 13 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[4,0,1,2,7,5,11,3,9,6,8,13,12,10,14,15],[16]]
def s36_d_4 : List (List Nat) := [[w48,w0,w1,w38,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 1 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w0,w1,w38,w27,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 1) (nx := s36_x_4) (decHints s36_P 13 [0xe00b4044008844]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 1 = s36_d_5.length := rfl
def s36_d_6 : List (List Nat) := [[w0,w1,w38,w2,w27,w36],[w0,w1,w2,w27,w36,w46],[w39,w0,w1,w2,w27,w36],[w47,w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 1) (nx := s36_x_5) (decHints s36_P 112 [0x4e62621b1b737366,0x44050b50e0199155,0x4202447073730388,0x5909101011e00b50,0x159165254237730,0x7735005454488440,0xbaa6010910020a23,0x50e00ea02b2]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 4 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 4) (nx := s36_x_6) (decHints s36_P 25 [0x11e21e33e11e33e2,0xb3b0b1e11e20e121,0x1e15b4]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 0x1d1d1ddc1d1d1ddc
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s37_B s11_B s11_L (by decide +kernel)
def s37_Z : List SliceD := [(0xffff0000ffff,6,[0,1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[2,3,4,6,7,8,10,11,12,16,18,19,20,24,26,27,28],[0,1,5,9,13,14,15,17,21,22,23,25,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x4,0x8,0x10,0x40,0x80,0x100,0x400,0x800,0x1000,0x10000,0x40000,0x80000,0x100000,0x1000000,0x4000000,0x8000000,0x10000000]
def s37_QM : List Nat := [0x1,0x2,0x20,0x200,0x2000,0x4000,0x8000,0x20000,0x200000,0x400000,0x800000,0x2000000,0x20000000,0x40000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_6 : List (List Nat) := [[w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x1dfe0]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 0xdfd0dcc0dfd0dcc
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s38_B s28_B s28_L (by decide +kernel)
def s38_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,3,6,7,8,10,11,16,18,19,20,21,22,23,24,26,27],[0,1,4,5,9,12,13,14,15,17,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x4,0x8,0x40,0x80,0x100,0x400,0x800,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x8000000]
def s38_QM : List Nat := [0x1,0x2,0x10,0x20,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_5 : List (List Nat) := [[w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x5e0]) s38_cfg (LevelN_nil true s38_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 6 := lowSearch s38_B s38_l_5 (by decide +kernel)

def s39_T : Nat := 0xfefefe02fefefe02
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s39_B s13_B s13_L (by decide +kernel)
def s39_Z : List SliceD := [(0xffff0000ffff,4,[0,1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28,29,30,31],[0,2,3,4,5,6,7,8,16,24])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x2,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s39_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x10000,0x1000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := [[w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 0x53505c4053505c4
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s40_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s40_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s40_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3 : SliceProp true s40_R s40_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s40_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_4 : SliceProp true s40_R s40_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s40_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_5 : SliceProp true s40_R s40_T (0xffff0000ffff0000,4,[0,1,2,3],true) := mkSlice (w := 16) s40_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_6 : SliceProp true s40_R s40_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s40_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_7 : SliceProp true s40_R s40_T (0xaa00aa00aa00aa,4,[1,2,4],false) := mkSlice (w := 1) s40_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_8 : SliceProp true s40_R s40_T (0x5050505050505050,4,[1,3,4],false) := mkSlice (w := 4) s40_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_9 : SliceProp true s40_R s40_T (0xcc00cc00cc00cc,3,[0,2,4],true) := mkSlice (w := 2) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_10 : SliceProp true s40_R s40_T (0xff000000ff0000,3,[0,1,2],true) := mkSlice (w := 16) s40_B s3_B s3_L (by decide +kernel)
def s40_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],true),(0xcccccccccccccccc,4,[0,2,3,4],true),(0xaa00aa00aa00aa,4,[1,2,4],false),(0x5050505050505050,4,[1,3,4],false),(0xcc00cc00cc00cc,3,[0,2,4],true),(0xff000000ff0000,3,[0,1,2],true)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_10
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(2,[(1,0,1)]),(3,[(1,0,2)]),(1,[(1,0,3)])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[2,6,7,8,10,16,18,20,21,24,26],[0,1,3,4,5,9,11,12,13,14,15,17,19,22,23,25,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x4,0x40,0x80,0x100,0x400,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000]
def s40_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 14 14 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0,1,2,4,7,3,8,5,6,14,9,11,10,15,12,13],[16,17]]
def s40_d_4 : List (List Nat) := [[w1,w49,w10,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 1 = s40_d_4.length := rfl
def s40_d_5 : List (List Nat) := [[w1,w2,w10,w27,w36,w45],[w0,w1,w49,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 1) (nx := s40_x_4) (decHints s40_P 6 [0x913690b]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_x_5 := toC16 s40_d_5
theorem s40_n_5 : 2 = s40_d_5.length := rfl
def s40_d_6 : List (List Nat) := [[w1,w2,w10,w27,w36],[w26,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w45],[w39,w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := levelStep_fast (nl := 2) (nx := s40_x_5) (decHints s40_P 113 [0x3b0b90b3e41e31e6,0x13e45e31e63e40e1,0x508a00e281180e38,0xa282822826628577,0x252e288231314b9a,0x22a070576772b755,0xb05527821170e371,0x5571b1b576657071,0x57557]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_x_6 := toC16 s40_d_6
theorem s40_n_6 : 4 = s40_d_6.length := rfl
def s40_d_7 : List (List Nat) := [[w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_7 : LevelN true s40_T 7 s40_d_7 := levelStep_fast (nl := 4) (nx := s40_x_6) (decHints s40_P 27 [0x2621e11e00e193e1,0xb651e0525b23e02b,0x3e056]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 8 := lowSearch s40_B s40_l_7 (by decide +kernel)

def s41_T : Nat := 0x73707ee073707ee
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s41_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s41_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s41_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s41_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s41_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_5 : SliceProp true s41_R s41_T (0xf0f00000f0f,5,[0,1,3],false) := mkSlice (w := 0) s41_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_6 : SliceProp true s41_R s41_T (0xf000f000f000f,5,[0,1,4],false) := mkSlice (w := 0) s41_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_7 : SliceProp true s41_R s41_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s41_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_8 : SliceProp true s41_R s41_T (0xffff0000ffff0000,4,[0,1,2,3],true) := mkSlice (w := 16) s41_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_9 : SliceProp true s41_R s41_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) s41_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_10 : SliceProp true s41_R s41_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s41_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_11 : SliceProp true s41_R s41_T (0x5050505050505050,4,[1,3,4],false) := mkSlice (w := 4) s41_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_12 : SliceProp true s41_R s41_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s41_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_13 : SliceProp true s41_R s41_T (0x555500005555,3,[1,2,3],false) := mkSlice (w := 0) s41_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_14 : SliceProp true s41_R s41_T (0x333300003333,3,[0,2,3],false) := mkSlice (w := 0) s41_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_15 : SliceProp true s41_R s41_T (0x1111111111111111,3,[2,3,4],false) := mkSlice (w := 0) s41_B s9_B s9_L (by decide +kernel)
def s41_Z : List SliceD := [(0xffff0000ffff,6,[0,1,2,3],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xf0f00000f0f,5,[0,1,3],false),(0xf000f000f000f,5,[0,1,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],true),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true),(0x55005500550055,4,[1,2,4],false),(0x5050505050505050,4,[1,3,4],false),(0xf000f000f000f0,4,[0,1,4],false),(0x555500005555,3,[1,2,3],false),(0x333300003333,3,[0,2,3],false),(0x1111111111111111,3,[2,3,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_15
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(2,[(1,0,1)]),(2,[(0,0,1),(1,0,1)]),(6,[(0,0,1),(1,0,1)]),(6,[(1,0,1)]),(5,[(1,0,1)]),(2,[(3,0,1)]),(2,[(3,0,1),(1,2,3)]),(6,[(3,0,1)]),(5,[(2,0,1)]),(0,[(1,0,3)]),(5,[(2,0,2)]),(6,[(2,0,1)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(10,[(2,0,1)]),(5,[(1,1,2)]),(5,[(0,1,2),(1,1,2)]),(5,[(2,1,2)]),(1,[(3,1,3)]),(5,[(1,0,2)]),(5,[(3,0,2)]),(1,[(2,1,3)]),(5,[(0,1,2)]),(6,[(0,1,2)]),(5,[(3,1,2)]),(6,[(3,1,2)]),(11,[(1,0,1),(1,1,2)]),(12,[(1,0,1)]),(3,[(1,0,3)]),(1,[(1,1,3)]),(6,[(1,0,2)]),(6,[(3,0,2)]),(1,[(0,1,3),(1,1,3)]),(10,[(3,1,2)])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,2,3,5,6,7,8,9,10,16,17,18,20,21,24,25,26],[0,4,11,12,13,14,15,19,22,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x2000000,0x4000000]
def s41_QM : List Nat := [0x1,0x10,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 50 50 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0,8,1,10,5,3,6,4,2,7,9,14,12,11,15,28],[13,39,50,29,31,34,20,51,58,56,19,60,37,52,53,59],[61,54,55,62,63,65,67,23,36,70,74,107,68,69,72,76],[89,92,95,100,102,16,21,45,42,57,64,66,75,77,78,79],[82,87,88,93,99,32,30,25,38,71,81,86,91,94,97,103],[33,73,80,83,84,85,90,96,98,101,104,105,106,49,108,113],[44,121,123,147,22,40,41,24,109,110,111,112,114,115,116,120],[122,125,26,35,48,117,118,119,124,127,128,129,131,133,137,142],[143,144,148,149,150,154,159,43,17,18,27,126,130,132,134,135],[136,46,138,139,140,141,47,145,146,151,152,153,155,156,157,158]]
def s41_d_3 : List (List Nat) := [[w0,w1,w50,w51],[w0,w1,w52,w53],[w0,w54,w55,w53],[w0,w54,w2,w56],[w57,w0,w55,w53],[w0,w58,w59,w53],[w60,w1,w55,w53],[w61,w1,w55,w53],[w61,w1,w2,w56],[w62,w0,w59,w53],[w1,w59,w63,w53],[w64,w1,w59,w53],[w65,w0,w2,w56],[w66,w58,w2,w27],[w60,w2,w67,w53],[w61,w1,w68,w53],[w61,w1,w69,w53],[w70,w1,w2,w53],[w61,w2,w67,w53]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 3 [0xc4fdd1b]) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
def s41_x_3 := toC16 s41_d_3
theorem s41_n_3 : 19 = s41_d_3.length := rfl
def s41_d_4 : List (List Nat) := [[w71,w58,w4,w2,w27],[w61,w1,w2,w27,w53],[w72,w0,w1,w51,w53],[w0,w58,w2,w51,w53],[w62,w0,w2,w51,w53],[w73,w0,w1,w51,w53],[w74,w22,w1,w2,w53],[w0,w75,w1,w76,w27],[w22,w58,w2,w27,w77],[w0,w78,w2,w79,w53],[w80,w0,w2,w79,w53],[w0,w1,w2,w81,w53],[w0,w1,w82,w2,w53],[w83,w0,w58,w79,w53],[w83,w62,w0,w79,w53],[w83,w0,w1,w56,w53],[w0,w84,w2,w79,w53],[w85,w0,w2,w79,w53],[w0,w54,w2,w79,w53],[w57,w0,w2,w79,w53],[w62,w0,w58,w2,w79],[w86,w0,w58,w2,w53],[w73,w0,w58,w79,w53],[w60,w1,w2,w79,w53],[w87,w62,w0,w2,w79],[w61,w1,w2,w79,w53],[w62,w61,w2,w79,w53],[w62,w88,w2,w79,w53],[w73,w62,w0,w79,w53],[w62,w0,w2,w56,w79],[w0,w1,w59,w79,w53],[w0,w1,w59,w53],[w89,w61,w1,w2,w27],[w0,w90,w54,w2,w27],[w61,w1,w76,w27,w36],[w73,w61,w1,w27,w36],[w91,w61,w1,w2,w53],[w61,w1,w2,w27,w92],[w61,w90,w1,w2,w27],[w91,w61,w1,w2,w27],[w0,w58,w54,w2,w27],[w0,w58,w2,w56,w93],[w61,w58,w1,w2,w27],[w65,w0,w1,w2,w27],[w94,w0,w58,w2,w27],[w65,w0,w58,w2,w27],[w95,w60,w1,w2,w53],[w60,w1,w32,w2,w53],[w96,w60,w1,w2,w53],[w87,w61,w1,w2,w27],[w95,w61,w1,w2,w53],[w97,w61,w1,w2,w53],[w98,w61,w1,w2,w53],[w99,w61,w1,w2,w53],[w61,w1,w32,w2,w53],[w96,w61,w1,w2,w53],[w61,w1,w76,w27,w53],[w73,w61,w1,w27,w53]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 19) (nx := s41_x_3) (decHints s41_P 45 [0xc44b0fa0f4cb37b4,0x3dbedeb7c6c1b3c2,0x7c1b1b5c0c0edd4c,0xba0f8c3cdb3c444c,0xfdbac35bfd8c9cd,0x1dbc0]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 58 = s41_d_4.length := by decide +kernel
def s41_d_5_0 : List (List Nat) := [[w22,w1,w4,w2,w27,w53],[w100,w4,w2,w27,w36],[w0,w1,w4,w2,w79,w53],[w101,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w102,w36],[w62,w0,w4,w2,w27,w36],[w71,w1,w4,w2,w27,w53],[w0,w58,w4,w2,w27,w53],[w62,w0,w4,w2,w27,w53],[w0,w1,w103,w2,w27,w53],[w104,w0,w1,w2,w27,w53],[w73,w0,w1,w4,w27,w53],[w22,w0,w1,w2,w51,w53],[w72,w0,w1,w27,w51,w36],[w0,w1,w2,w51,w36,w53],[w0,w1,w2,w51,w53],[w0,w1,w2,w27,w105,w36],[w22,w1,w2,w27,w106,w53],[w74,w22,w1,w2,w27,w36],[w22,w0,w1,w2,w79,w53],[w0,w75,w1,w2,w27,w36],[w62,w22,w0,w2,w27,w36],[w107,w0,w1,w2,w27,w53],[w0,w75,w1,w2,w27,w53],[w22,w1,w2,w27,w53,w77],[w22,w0,w58,w2,w27,w53],[w62,w22,w0,w2,w27,w53],[w73,w22,w0,w1,w27,w53],[w85,w0,w1,w2,w27,w36],[w0,w78,w2,w27,w79,w36],[w80,w0,w2,w27,w79,w36],[w0,w1,w2,w79,w106,w53],[w28,w80,w0,w2,w27,w36],[w0,w1,w2,w27,w108,w106],[w89,w74,w0,w1,w2,w27],[w0,w1,w2,w27,w81,w36],[w0,w78,w1,w2,w27,w53],[w0,w1,w2,w27,w109,w36],[w80,w0,w1,w2,w27,w53],[w74,w0,w1,w2,w53],[w0,w1,w82,w2,w27,w36],[w83,w0,w1,w27,w110,w36],[w0,w1,w2,w79,w110,w53],[w83,w111,w0,w1,w27,w36],[w111,w0,w1,w2,w79,w53],[w28,w83,w0,w1,w79,w36],[w83,w0,w1,w27,w36,w45],[w0,w1,w2,w79,w45,w53],[w89,w83,w0,w1,w27,w36],[w89,w0,w1,w2,w79,w53],[w83,w0,w1,w79,w36,w53],[w83,w0,w1,w79,w53],[w83,w0,w1,w27,w36,w93],[w112,w83,w0,w1,w27,w36],[w0,w58,w2,w79,w36,w53],[w62,w0,w2,w79,w36,w53],[w73,w0,w1,w79,w36,w53],[w0,w1,w2,w79,w53,w93],[w112,w0,w1,w2,w79,w53],[w0,w1,w2,w79,w53,w77],[w71,w0,w1,w2,w79,w53],[w0,w58,w1,w2,w79,w53],[w0,w58,w2,w79,w53],[w87,w0,w1,w2,w79,w53],[w62,w0,w1,w2,w79,w53],[w62,w0,w2,w79,w53],[w73,w0,w1,w79,w53],[w0,w1,w2,w56,w79,w53],[w60,w1,w2,w27,w36],[w0,w1,w2,w27,w113,w36],[w114,w0,w1,w2,w27,w53],[w0,w1,w2,w27,w108,w45],[w0,w58,w2,w27,w45],[w115,w0,w1,w2,w53],[w0,w116,w1,w2,w27,w53],[w0,w1,w2,w108,w53],[w0,w1,w2,w27,w108,w93],[w89,w71,w0,w1,w2,w27],[w89,w62,w0,w1,w2,w27],[w73,w71,w0,w1,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5_0 : LevelN true s41_T 5 s41_d_5_0 := levelStep_fast (nl := 58) (nx := s41_x_4) (decHints s41_P 290 [0x2bd4f0ba3ba99a90,0xb150110fb330be4f,0x42c892f23cb117b7,0x4cc46c3c223300cc,0xeb0b001007ccc2c4,0x2cb2052a92f33eb,0xc3db13c1ebdbcbed,0xc4c30c24c1a67c6,0x14c25c5c783305b4,0xb300445b8c0c15b0,0x4f8c05b21e1373fe,0x47cc33261b6fb33f,0xb41e69b9b448b200,0xcfd9c66b0fb0f9b1,0xbab4451f3a0f49ba,0xfbc00f39b04b1b69,0x2d1d5b5cc0f1b683,0x1b33d0fec1cdcdc3,0xb9c6babec1ce0f1b,0xffc061b6b361f3d6,0xba2ffcec02310f51,0xc221b1b3320f4d38,0xf30fb2ffdb2f6be,0xd66f0f71f2e1bfc4,0xf26b4430f3d66ddd,0x780b104bac41b640,0xb110e90b100b0b,0x114411221e100440,0x650f4b300b00]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5_1 : List (List Nat) := [[w0,w1,w54,w2,w27,w36],[w73,w0,w58,w1,w27,w36],[w61,w1,w2,w27,w36,w53],[w73,w62,w0,w1,w27,w36],[w62,w61,w1,w2,w27,w36],[w61,w1,w2,w27,w36],[w62,w88,w1,w2,w27,w36],[w0,w58,w1,w2,w27,w77],[w0,w84,w1,w2,w27,w53],[w85,w0,w1,w2,w27,w53],[w0,w1,w54,w2,w27,w53],[w57,w0,w1,w2,w27,w53],[w71,w0,w58,w1,w2,w27],[w87,w71,w0,w1,w2,w27],[w73,w71,w0,w1,w27,w53],[w0,w1,w117,w2,w27,w53],[w0,w58,w1,w2,w56,w53],[w62,w0,w58,w1,w2,w27],[w0,w58,w1,w2,w27,w93],[w0,w58,w2,w27,w93],[w73,w0,w58,w1,w27,w53],[w94,w0,w1,w2,w27,w53],[w0,w60,w1,w2,w27,w53],[w60,w1,w2,w27,w53],[w87,w62,w0,w1,w2,w27],[w62,w61,w1,w2,w27,w53],[w0,w61,w1,w2,w27,w53],[w61,w1,w2,w27,w53],[w62,w88,w1,w2,w27,w53],[w73,w62,w0,w1,w27,w53]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5_1 : LevelN true s41_T 5 s41_d_5_1 := levelStep_fast (nl := 58) (nx := s41_x_4) (decHints s41_P 116 [0x1fa1f91f164081f,0x70f70f60f562ba1f,0xc1c0fdb3a5dcb50f,0xf1dbc15b2cb00f25,0xb1f32d24b41b13b1,0xd0f11f6b8b23dc7b,0x93f80f4bec8b106d,0xa0f17d93f11f21f1,0x21f13d6410b11a0f,0x11d1f31f11c1f61f,0x1f8d3fc90f80f10b,0x10f41f9d5b24d6de,0x12f02ff1f90f6d8d,0xd20f5b3cb01f5d0d,0x30f4622f0]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5 : List (List Nat) := (s41_d_5_0 ++ s41_d_5_1)
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := (LevelN_append s41_l_5_0 s41_l_5_1)
def s41_x_5 := toC16 s41_d_5
theorem s41_n_5 : 110 = s41_d_5.length := by decide +kernel
def s41_d_6 : List (List Nat) := [[w22,w1,w4,w2,w27,w36],[w1,w4,w2,w10,w27,w36],[w0,w1,w4,w2,w27,w79,w36],[w0,w1,w4,w2,w27,w36,w45],[w0,w1,w2,w27,w110,w36],[w118,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w119],[w120,w0,w1,w2,w27,w36],[w0,w1,w4,w2,w27,w36,w53],[w0,w1,w4,w2,w27,w53],[w91,w0,w1,w4,w2,w27],[w22,w0,w1,w2,w27,w51,w36],[w0,w1,w2,w27,w51,w36],[w121,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w122],[w123,w0,w1,w2,w27,w36],[w22,w1,w2,w27,w34,w36],[w22,w1,w2,w27,w36,w106],[w22,w0,w1,w2,w27,w79,w36],[w22,w0,w1,w2,w27,w36,w53],[w22,w0,w1,w2,w27,w53],[w91,w22,w0,w1,w2,w27],[w0,w100,w1,w2,w27,w36],[w124,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w34,w36,w45],[w89,w0,w1,w2,w27,w34,w36],[w0,w1,w2,w27,w36,w77],[w0,w1,w2,w27,w79,w36,w106],[w28,w0,w1,w2,w27,w36,w106],[w89,w0,w1,w2,w27,w106],[w0,w78,w1,w2,w27,w36],[w80,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w106,w53],[w74,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w79,w110,w36],[w111,w0,w1,w2,w27,w79,w36],[w111,w0,w1,w2,w27,w36],[w28,w0,w1,w2,w79,w36],[w0,w1,w2,w27,w79,w36,w45],[w89,w0,w1,w2,w27,w79,w36],[w83,w0,w1,w27,w79,w36],[w83,w0,w1,w27,w36],[w0,w1,w2,w79,w36,w53],[w0,w1,w2,w79,w53],[w0,w1,w2,w27,w79,w36,w93],[w0,w1,w2,w27,w36,w93],[w112,w0,w1,w2,w27,w79,w36],[w112,w0,w1,w2,w27,w36],[w0,w125,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w126],[w87,w0,w1,w2,w27,w36],[w114,w0,w1,w2,w27,w36],[w89,w0,w1,w2,w27,w45],[w0,w1,w2,w27,w45,w53],[w115,w0,w1,w2,w27,w36],[w0,w116,w1,w2,w27,w36],[w89,w0,w1,w2,w27,w108,w36],[w0,w1,w2,w27,w108,w36],[w89,w0,w1,w2,w27,w53],[w71,w0,w1,w2,w27,w36,w53],[w71,w0,w1,w2,w27,w36],[w0,w58,w1,w2,w27,w36,w53],[w0,w58,w1,w2,w27,w36],[w62,w0,w1,w2,w27,w36,w53],[w62,w0,w1,w2,w27,w36],[w73,w0,w1,w27,w36,w53],[w73,w0,w1,w27,w36],[w0,w1,w2,w27,w53,w77],[w71,w0,w1,w2,w27,w53],[w0,w58,w1,w2,w27,w53],[w0,w1,w2,w27,w53,w93],[w87,w0,w1,w2,w27,w53],[w62,w0,w1,w2,w27,w53],[w73,w0,w1,w27,w53]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 110) (nx := s41_x_5) (decHints s41_P 1734 [0xb0ba3ba5592b01e5,0xaa9cba9ad2b550b7,0x55bbafba8988a8a8,0x5a23b23a53fbfb33,0xa051010a52c2bad2,0xa7878a8a3aa30ea3,0x55229a2011033a37,0x3b0e30110aa87782,0xbbaa0b0e33baa3fb,0x2bb1787815b13b1a,0x78055009a0113c21,0xbbb0b0b11216c287,0x7c3ba5bb13b1a13,0xe3bb2bada113b011,0x2c33eb33fb7b37b0,0xc233241b1b4dbed3,0xbb35cfbfb30c114,0xb0b30b1e3bbbb0bb,0x93233241b1b40e3f,0x2aa338c2bbd5aa29,0x8cc8cc3252599a2a,0x33acfd39979c787,0x91039877899a9011,0x50599a010a133a90,0xb2120b1787810b0,0x2900f2877899a0e9,0xa22aa2a2b550b119,0xb553a3355a3aa22a,0xa0b0b00aa00aa0a2,0xa33551da0bbca0ba,0x1901102fd2d2bbd5,0x2bbde0f95a3bcec9,0x8c241b1b40e37b0b,0xb361f113d2233ac3,0x34d10f32d3fc1e37,0xb00b00b320fcc92f,0xb1b40e30b30b30b0,0x89851e30b3233241,0xb0b2b1b99cb9a895,0x291b2890e578772,0x71b90b91b90e7091,0xb285587758851b1b,0x1b1b77aa011021b1,0xa113a51b1bc2fc2f,0xf1a1a3aa30139a9,0x7178781830f9191c,0x471f40fa530e1331,0x9105b115b10f0f2b,0xf00511550f935b91,0x440b0b55115181,0xe9a050591f113b11,0xf055029a1f287780,0xe05b55b01f91940,0x25b60f287781155b,0xf0baa5b05b0e55b0,0x13b15b50f71f5bc2,0x15150044bc35b70f,0x413b70f1101f3f0f,0x225005d13211214e,0x895bb1f920022151,0xf1d3053500311877,0x5d1391f5b33aa373,0x3b1b611ffb3a0e31,0x1f80fcc3a353256d,0x3287785a0e2a5aa2,0xe3a3a30ea011029,0x7d622663990b01e2,0x210100b231fc1f4,0x1e60190fd1f48b92,0xf2b11f2bb0fb0f8,0xe1f8d67d1e67d668,0x2bde79b41f9d9b66,0x1f9b1e61e2b1e61e,0x3f0f0e33e69bd1fc,0x4b90f31f4b22664b,0xe68d446402f9f1f9,0x4b32f0d04b12f2,0x2d332c332209004b,0xf3d2f321f36d31e6,0xd03ff2f0e23e6e2,0x466464623f13f42f,0xd0a3f33f2e6e1f6,0xd1b69d9bab04b42f,0x8b14ba515014b0b0,0xe10b4b1717878181,0x54b132f41f9b0920,0x94b08778022051a,0xa9a994b14b14b0e1,0x7825a522aa33a3a9,0xa51533011023a287,0xb178780202990b0b,0x99b3fa95990b0100,0x94b98890e7989955,0x5005110b11e90b11,0xba09102ac3f28778,0xb43f0b0b1152fa0,0xb1000b10e0962f00,0x1900cd31f43f1130,0x1cd211214e41953f,0x5aa521912210072f,0xb1000b1187782002,0xb172f1cd1e0b090,0x8055011a3b3ba1e9,0xbd3f011023ba2877,0x1fa5a501162f299b,0x784b62f2020994b8,0x5f04b163f11c9978,0x40031d3f1004b110,0xe10e21163f1c121e,0x3f111c90fe3f1221,0x1e150220e010e41f,0x89a15f911dc04fdc,0x3a0a0e2a02002877,0x2033e3fdc1a1a3a,0xfd0f90e1f1f8b022,0x90b3b93b95a50b14,0xe290290e09287789,0xb9953f10e96b9090,0x2f9022002325f0b6,0x35f58b24fa2f1e10,0x8778115555fa45fa,0xf7c08b0e2ab02002,0xbab1f3f18bababe0,0x2b411480e4660e48,0x14f4114612f04f11,0x2fe763e464424f11,0xe41e61e41e61e2b0,0xe13365ffc30e463,0xf1175f134f3d2f13,0x11b414141183f385,0x95f3d1e15d13131b,0x3200241b1b4a5f0c,0x44f3e2f1311e3eb3,0x3dc364fb5fdc354f,0x4f34f10fed3d3c5f,0xe0d5f241b1b4114,0x3f6bf2fab82f226b,0x82f184f174f6b6b0,0x30b0b94f6bd0fd0f,0x84f174fcd0de5f11,0x41414119b9b1ab11,0xe172f1cd14b1b11b,0x146b1331106ff5f1,0xe163f1c144111b1b,0xf1a4f111c42f54f0,0x6f16f310b1151f51,0x1b4113346f0c36f2,0x82f2008b022ab41b,0xab23fab13f4ddb6b,0xfa2fab1a4f182fab,0xb665e1b8b8bb4fb2,0x620f22f5c22f3e41,0x633f6664f1122f1e,0xe4b4f1194f0e]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_x_6 := toC16 s41_d_6
theorem s41_n_6 : 74 = s41_d_6.length := by decide +kernel
def s41_d_7 : List (List Nat) := [[w0,w1,w4,w2,w27,w36],[w22,w0,w1,w2,w27,w36],[w0,w1,w2,w10,w27,w36],[w0,w1,w2,w27,w34,w36],[w0,w1,w2,w27,w36,w106],[w0,w1,w2,w16,w27,w36],[w25,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w79,w36],[w28,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w45],[w89,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w53],[w0,w1,w2,w27,w53],[w91,w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := levelStep_fast (nl := 74) (nx := s41_x_6) (decHints s41_P 778 [0xbe5cb557b557b3e5,0x3b33b2c3ad2b2b3b,0x8a72b7a83bbb3b3c,0xba03b2a7c3b6ca23,0xbad3ad2b30aed3be,0x50cbb34cdb32bad2,0x98bd7972b891e57b,0xfd0b09239c98c5c2,0xf6e57b0e500bac9,0x9bd92b90e5bc2e50,0x3bd2b30b90b9391d,0xb3ec2d32bbd2b0b,0xe851e80e5cb55e0f,0xe87880e542e56552,0x1e41e661f2e73d70,0x60e7271e872e8588,0xe46440740e70727,0x51e20e565500f2e5,0xca331e21e61e52e2,0xf10ffcc0f339ca6,0x21e6768676861e2c,0xe50a334da033e252,0x2e051e04e5455bc2,0xf1e0330f20f31e4,0xf5bac1eb171f5b04,0x748474841e01e4f0,0xb214d1230e050f00,0xe87881e2b50081f5,0x1e41e62b750e7570,0x7881e43e62e871e8,0xe7072760e7275e8,0xe72b7570e4644074,0x720e76727871e850,0x1e892b2b900e7470,0x3e60e870e81e41e6,0xe46441e872e81e4,0x531e21e61d332c33,0xf301fa1f536c91f,0x2e260f1e23e64b32,0x86861e24b5d70f4b,0x21e611fb1f768676,0xb1e280f6d0e260f2,0x4b31fc1f7d21f04,0x60e2539c9d1f3b59,0xb09260f28676768,0x9333b3900b8d990f,0x3e60b330f31e21e6,0x20b90b90e260f0e2,0xb52f3c0b3e21e61e,0xe0cd52ffc52f1e40,0xe4e1f0b51eb150b1,0x9d1e0cd0b70f0b1,0x748474841e01e42e,0x217d120b0e041f00,0x2f3b599d00f1f0b,0x47474840e053bac9,0xd021c8d90d12f298,0x10f3b1e493b3b909,0x91e40e040f001c3b,0x1e40e09d0e01c95d,0x42d3db30e032f3e0,0x3003050f0e01e21e,0x21e4e2fd2f514d15,0x32f041f0e00e26d2,0x2f8d17d103ff2f00,0x4040e0241e213f4,0x3f23f74847484840,0x4ec34c326e021e03,0x64b3f3a3f31e2466,0x43fc3f0e280f2246,0x64664241e253f62f,0xe4e0f30c32ee072f,0x5e21e41e21]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_x_7 := toC16 s41_d_7
theorem s41_n_7 : 14 = s41_d_7.length := rfl
def s41_d_8 : List (List Nat) := [[w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_8 : LevelN true s41_T 8 s41_d_8 := levelStep_fast (nl := 14) (nx := s41_x_7) (decHints s41_P 42 [0x253c2852c8cb57b5,0xdbed28eb7c8056c0,0x840286200c4c02,0x9c028c5c]) s41_cfg s41_l_7 s41_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 9 := lowSearch s41_B s41_l_8 (by decide +kernel)

def s42_T : Nat := 0x23202ea023202ea
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s42_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s42_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s42_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s42_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s42_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s42_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) s42_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s42_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (0x5050505050505050,4,[1,3,4],false) := mkSlice (w := 4) s42_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SliceProp true s42_R s42_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s42_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SliceProp true s42_R s42_T (0x3333000033330000,3,[0,2,3],false) := mkSlice (w := 16) s42_B s4_B s4_L (by decide +kernel)
def s42_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true),(0xf000f000f000f0,4,[0,1,4],false),(0x5050505050505050,4,[1,3,4],false),(0x55005500550055,4,[1,2,4],false),(0x3333000033330000,3,[0,2,3],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(7,[(1,0,1)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,3,5,6,7,9,17,20,21,25],[0,2,4,8,10,11,12,13,14,15,16,18,19,22,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x200,0x20000,0x100000,0x200000,0x2000000]
def s42_QM : List Nat := [0x1,0x4,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 12 12 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0,1,5,4,7,3,2,9,6,10,8,13,12,14,15,16],[17,11,18,19,20,21,22,23,24]]
def s42_d_5 : List (List Nat) := [[w1,w127,w2,w27,w36],[w0,w1,w2,w79,w53],[w0,w1,w49,w2,w27,w36],[w115,w0,w1,w2,w27,w36],[w0,w1,w128,w2,w27,w36],[w0,w1,w2,w27,w108,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 24 [0x4991144776b93383,0x22058004]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
theorem s42_n_5 : 6 = s42_d_5.length := rfl
def s42_d_6 : List (List Nat) := [[w0,w1,w4,w2,w27,w36],[w22,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w106],[w0,w15,w1,w2,w27,w36],[w26,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w79,w36],[w28,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w45],[w89,w0,w1,w2,w27,w36],[w39,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w53],[w0,w1,w2,w27,w53],[w91,w0,w1,w2,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := levelStep_fast (nl := 6) (nx := s42_x_5) (decHints s42_P 333 [0x6a0e5858583530e5,0xe53770220178186,0x553503201371a663,0x32321e0500585877,0x38550712102626a9,0x13416366a335351b,0x6658854430e60320,0x63a6aa0220144163,0x144858577449641e,0x10b913164640e131,0x3466311538502201,0x140e131347303201,0x6262b0e030085251,0x3005385303b12102,0x300203135b14b66,0x100329352850220e,0x2006020962006124,0x3022019852502200,0x1006264022041932,0x2271e11e41e713e0,0x192290e10b111e47,0x41e71ee04224141e,0x5e11e41e11e]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_x_6 := toC16 s42_d_6
theorem s42_n_6 : 13 = s42_d_6.length := rfl
def s42_d_7 : List (List Nat) := [[w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 13) (nx := s42_x_6) (decHints s42_P 42 [0xb01571a6650b51b5,0x17b5b14b663b052,0xb00ab60146109b8b,0xdb01cbb]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 8 := lowSearch s42_B s42_l_7 (by decide +kernel)

def stop_T : Nat := 0x1d0f1d001dfcdc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0x5555555555555555,9,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffff0000ffff,8,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0x3333333333333333,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xffffffff,8,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xffffffff00000000,6,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0x55005500550055,6,[1,2,4,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0x55555555,6,[1,2,3,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xff000000ff,6,[0,1,2,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0x1111111111111111,6,[2,3,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0x333300003333,6,[0,2,3,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x555500005555,6,[1,2,3,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],true) := mkSlice (w := 4) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0x33333333,5,[0,2,3,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[1,2,3,5],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0x2222222222222222,5,[2,3,4,5],false) := mkSlice (w := 1) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0x5500550055005500,5,[1,2,4,5],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[1,2,4,5],false) := mkSlice (w := 9) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0x303030303030303,5,[0,3,4,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x5500000055,5,[1,2,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x550055,5,[1,2,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,4,[1,2,3,4],false) := mkSlice (w := 33) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xf0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xf0f0f0f0,4,[0,1,3,4],true) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xffff0000,4,[0,1,2,3],true) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x505050505050505,4,[1,3,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,4,[1,3,4,5],false) := mkSlice (w := 1) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xf0f00000f0f0,4,[0,1,3,5],true) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0x3030303030303030,4,[0,3,4,5],true) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xffff00000000,4,[0,1,2,3],true) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xffff000000000000,4,[0,1,2,3],true) := mkSlice (w := 48) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,4,[0,1,3,4],true) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0x3333333300000000,4,[0,2,3,4],true) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x4444444444444444,4,[2,3,4,5],true) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x8888888888888888,4,[2,3,4,5],true) := mkSlice (w := 3) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xf000f000f000f0,4,[0,1,4,5],true) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x5555555500000000,4,[1,2,3,4],true) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x111100001111,4,[2,3,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x1100110011001100,4,[2,4,5],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0x222200002222,4,[2,3,5],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0xaa000000aa00,4,[1,2,5],false) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0x550000005500,4,[1,2,5],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0x30303030,3,[0,3,4],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0xf000f0,3,[0,1,4],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xff00000000,3,[0,1,2],true) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0x333300000000,3,[0,2,3],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xf0000000f0,3,[0,1,5],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0x11111111,3,[2,3,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0xff000000000000,3,[0,1,2],true) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (0x5050505,3,[1,3,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (0x303030300000000,3,[0,3,4],true) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(0x5555555555555555,9,[1,2,3,4,5],false),(0xffff0000ffff,8,[0,1,2,3,5],false),(0x3333333333333333,8,[0,2,3,4,5],false),(0xffffffff,8,[0,1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],false),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0xffffffff00000000,6,[0,1,2,3,4],true),(0x55005500550055,6,[1,2,4,5],false),(0x55555555,6,[1,2,3,4],false),(0xff000000ff,6,[0,1,2,5],false),(0x1111111111111111,6,[2,3,4,5],false),(0x333300003333,6,[0,2,3,5],false),(0x555500005555,6,[1,2,3,5],false),(0xff00ff,6,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],true),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xaaaa0000aaaa,5,[1,2,3,5],false),(0x2222222222222222,5,[2,3,4,5],false),(0x5500550055005500,5,[1,2,4,5],false),(0xaa00aa00aa00aa00,5,[1,2,4,5],false),(0x303030303030303,5,[0,3,4,5],false),(0x5500000055,5,[1,2,5],false),(0x550055,5,[1,2,4],false),(0xaaaaaaaa00000000,4,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],true),(0xffff0000,4,[0,1,2,3],true),(0x505050505050505,4,[1,3,4,5],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4,5],false),(0xf0f00000f0f0,4,[0,1,3,5],true),(0x3030303030303030,4,[0,3,4,5],true),(0xffff00000000,4,[0,1,2,3],true),(0xffff000000000000,4,[0,1,2,3],true),(0xf0f0f0f00000000,4,[0,1,3,4],true),(0x3333333300000000,4,[0,2,3,4],true),(0x4444444444444444,4,[2,3,4,5],true),(0x8888888888888888,4,[2,3,4,5],true),(0xf000f000f000f0,4,[0,1,4,5],true),(0x5555555500000000,4,[1,2,3,4],true),(0x111100001111,4,[2,3,5],false),(0x1100110011001100,4,[2,4,5],false),(0x222200002222,4,[2,3,5],false),(0xaa000000aa00,4,[1,2,5],false),(0x550000005500,4,[1,2,5],false),(0x30303030,3,[0,3,4],true),(0xf000f0,3,[0,1,4],true),(0xff00000000,3,[0,1,2],true),(0x333300000000,3,[0,2,3],true),(0xf0000000f0,3,[0,1,5],true),(0x11111111,3,[2,3,4],false),(0xff000000000000,3,[0,1,2],true),(0x5050505,3,[1,3,4],false),(0x303030300000000,3,[0,3,4],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(22,[(2,0,1)]),(11,[(1,0,3)]),(11,[(2,0,3)]),(2,[(3,1,2)]),(4,[(1,1,3)]),(4,[(1,1,3),(1,3,4)]),(13,[(0,1,3)]),(13,[(3,1,3)]),(3,[(1,0,1)]),(4,[(2,1,3)]),(2,[(1,1,4)]),(4,[(1,1,4)]),(4,[(1,1,4),(2,5,3)]),(3,[(2,2,4),(1,0,1)]),(0,[(2,1,4),(1,5,3)]),(4,[(2,1,4),(1,5,3)]),(4,[(2,1,4)]),(2,[(2,2,4)]),(4,[(1,3,4)]),(4,[(1,3,4),(2,5,1)]),(1,[(0,2,4),(1,5,1),(1,0,1)]),(1,[(1,0,1),(0,2,4)]),(1,[(3,2,4),(1,0,1)]),(4,[(3,3,4)]),(2,[(1,0,2)]),(4,[(1,0,1)]),(2,[(2,1,4),(1,0,2)]),(22,[(1,0,1)]),(5,[(3,1,2)]),(2,[(1,1,4),(1,0,2)]),(3,[(1,0,3),(3,1,2)]),(2,[(1,0,2),(3,1,4)]),(4,[(3,0,1)]),(5,[(3,1,2),(1,3,4)]),(14,[(0,1,2)]),(3,[(1,0,3),(1,1,4)]),(17,[(1,0,2)]),(3,[(3,1,4),(1,0,3)]),(23,[(0,1,2)]),(23,[(3,1,2)]),(23,[(1,1,2)]),(23,[(2,1,2)]),(3,[(2,2,4),(1,0,3)]),(3,[(0,2,4),(1,0,3)]),(10,[(3,1,3)]),(23,[(0,1,2),(1,1,2)]),(0,[(1,0,1)]),(0,[(3,0,1),(1,0,1)]),(0,[(1,0,1),(1,0,2)]),(44,[(1,0,1)]),(0,[(3,1,2),(1,0,1),(1,0,2)]),(24,[(1,0,1)]),(1,[(0,2,4),(1,1,2),(1,1,3)]),(3,[(1,1,2)]),(0,[(1,0,1),(1,5,3)]),(0,[(1,0,1),(2,5,3)]),(0,[(1,0,1),(1,5,4)]),(0,[(1,0,1),(2,5,4)]),(0,[(1,0,1),(1,3,4)]),(1,[(0,2,4),(1,1,2)]),(1,[(1,1,2),(0,5,4)]),(0,[(3,3,4),(1,0,1)]),(10,[(3,1,2)]),(0,[(3,0,1),(1,5,3)]),(0,[(3,0,1),(2,5,3)]),(0,[(3,0,1),(1,5,4)]),(3,[(3,1,2)]),(0,[(3,0,1),(2,5,4)]),(0,[(3,0,1)]),(2,[(1,3,4),(3,1,2)]),(0,[(3,0,1),(1,1,3)]),(0,[(3,0,1),(1,1,3),(1,3,4)]),(14,[(3,1,2)]),(1,[(3,1,2),(3,5,4)]),(0,[(3,0,1),(1,3,4)]),(1,[(3,1,2),(0,5,4)]),(1,[(3,1,2),(0,2,4)]),(1,[(3,2,4),(3,1,2)]),(0,[(3,3,4),(3,0,1)]),(0,[(1,0,2)]),(44,[(1,0,2)]),(0,[(1,0,2),(2,5,1)]),(0,[(1,0,2),(2,5,1),(1,1,4)]),(0,[(1,0,2),(0,5,1)]),(3,[(1,1,3),(1,1,4)]),(24,[(2,0,1)]),(2,[(3,3,4),(0,1,2)]),(10,[(0,1,2)]),(3,[(1,1,3),(0,5,4)]),(3,[(1,1,3),(3,5,4)]),(10,[(0,1,3)]),(2,[(1,1,4),(0,5,2)]),(2,[(1,3,4),(0,5,2)]),(1,[(0,2,4),(1,1,3),(1,1,4)]),(12,[(0,1,3)]),(12,[(3,1,3)]),(0,[(1,0,3)]),(12,[(1,1,2)]),(3,[(1,1,4)]),(14,[(1,1,3)]),(0,[(1,0,3),(1,5,4)]),(0,[(1,0,4)]),(0,[(2,1,4),(1,0,4)]),(0,[(1,0,4),(0,5,1)]),(0,[(1,0,4),(2,5,1)]),(0,[(1,0,4),(1,3,4)]),(0,[(1,0,4),(2,5,3)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(42,[(1,1,2)]),(3,[(2,2,4),(1,2,3)]),(3,[(1,2,3),(0,5,4)]),(0,[(1,1,3)]),(0,[(1,1,3),(2,5,0)]),(3,[(1,2,4)]),(0,[(2,1,3),(1,1,3)]),(1,[(0,2,4)]),(12,[(2,0,2),(2,1,2)]),(12,[(2,1,2)]),(0,[(1,1,3),(2,5,2)]),(0,[(1,1,3),(1,3,4)]),(1,[(3,2,4)]),(3,[(3,1,4),(1,5,2)]),(3,[(2,0,3),(3,1,4)]),(3,[(3,1,4)]),(1,[(2,2,4)]),(3,[(3,2,4)]),(42,[(1,0,1),(1,1,2)]),(0,[(1,1,3),(1,5,4)]),(0,[(1,1,4),(2,5,3)]),(0,[(1,1,3),(2,5,4)]),(0,[(2,1,3),(1,5,0)]),(3,[(2,2,4),(1,5,1)]),(0,[(2,1,3),(1,5,4)]),(1,[(1,2,4)]),(0,[(2,1,3),(2,5,4)]),(3,[(2,2,4)]),(0,[(2,1,3)]),(0,[(1,1,4)]),(0,[(1,1,4),(2,5,0)]),(0,[(2,1,4),(1,1,4)]),(0,[(1,1,4),(1,3,4)]),(1,[(0,2,4),(1,2,4)]),(0,[(2,1,4),(1,5,0)]),(0,[(2,1,4)]),(0,[(2,1,4),(1,3,4)]),(0,[(1,3,4),(2,5,0),(2,1,4)]),(3,[(0,2,4)]),(0,[(1,3,4)]),(14,[(3,1,3)]),(0,[(1,3,4),(2,5,0)]),(14,[(0,2,3)]),(0,[(1,3,4),(0,5,1)]),(0,[(1,3,4),(2,5,1)]),(0,[(1,3,4),(2,5,2)]),(0,[(1,0,4),(2,5,3),(1,3,4)]),(0,[(1,1,4),(2,5,3),(1,3,4)]),(0,[(2,1,4),(1,5,3),(1,3,4)]),(0,[(3,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,6,7,10,11,12,13,14,15,16,18,19,20,32,34,35,36,40,41,42,43,48,50,51,52],[0,1,5,8,9,17,21,22,23,24,25,26,27,28,29,30,31,33,37,38,39,44,45,46,47,49,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x4,0x8,0x10,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x100000000,0x400000000,0x800000000,0x1000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x1000000000000,0x4000000000000,0x8000000000000,0x10000000000000]
def stop_QM : List Nat := [0x1,0x2,0x20,0x100,0x200,0x20000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x2000000000,0x4000000000,0x8000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 214 214 137438953471 27 37 137438953472 (ofL [137438953473,2251799813701632,268435456,4398046511136,72057594038452224,8589934592,140737488356352,16777216,274877906946,4503599627403264,536870912,8796093022272,144115188076904448,17179869184,281474976712704,33554432,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,7,12,6,5,22,20,14,8,1,44,15,3,23,2,27],[9,35,28,25,17,31,4,11,32,47,16,0,18,37,26,54],[21,39,41,34,46,43,40,52,24,48,42,38,13,36,50,30],[33,49,19,29,61,93,45,169,62,55,83,65,53,135,171,104],[176,60,121,63,58,82,99,73,79,117,108,189,149,180,219,74],[215,217,218,226,231,243,245,247,80,214,216,222,225,229,87,220],[224,228,232,235,236,256,259,262,265,69,181,59,223,227,230,234],[237,240,242,244,250,257,283,95,88,238,239,249,254,258,260,261],[263,264,266,268,89,252,280,302,318,321,351,367,179,207,66,182],[221,96,233,241,246,251,255,267,270,56,85,273,274,276,293,309],[311,314,322,326,335,362,164,369,397,404,64,71,143,248,269,277],[278,281,292,303,307,308,313,315,316,317,319,320,325,334,336,341],[343,344,354,357,360,361,370,152,373,377,390,407,202,209,466,94],[150,174,211,212,253,272,275,282,284,287,288,290,291,295,296,297],[301,304,323,327,331,332,342,346,348,352,356,359,366,368,374,375],[379,383,385,388,153,392,394,403,405,413,420,197,438,439,440,208],[72,78,92,51,67,271,279,285,286,294,298]]
def stop_d_4 : List (List Nat) := [[w1,w129,w27,w130,w36],[w131,w132,w1,w133,w134],[w1,w135,w2,w136,w134],[w137,w138,w2,w139,w134],[w137,w140,w2,w139,w134],[w141,w1,w129,w27,w36],[w142,w0,w1,w27,w143]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [0xa]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 7 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w118,w1,w129,w27,w46,w134],[w118,w144,w1,w27,w46,w134],[w1,w2,w27,w130,w36,w145],[w146,w118,w1,w2,w27,w134],[w118,w1,w2,w27,w147,w134],[w118,w2,w148,w27,w36,w134],[w118,w1,w129,w27,w36,w149],[w1,w2,w27,w130,w36,w134],[w1,w129,w27,w110,w46,w134],[w144,w1,w27,w110,w46,w134],[w137,w4,w2,w148,w27,w134],[w137,w1,w4,w129,w27,w149],[w2,w148,w27,w110,w36,w134],[w132,w1,w27,w34,w46,w134],[w1,w129,w34,w150,w46,w134],[w1,w2,w34,w150,w151,w134],[w1,w129,w34,w150,w36,w149],[w152,w1,w129,w27,w34,w36],[w142,w1,w129,w27,w34,w36],[w153,w138,w2,w27,w36,w134],[w153,w140,w2,w27,w36,w134],[w137,w0,w1,w154,w2,w155],[w131,w1,w154,w2,w155,w36],[w156,w83,w27,w110,w36,w157],[w0,w1,w158,w27,w46,w134],[w159,w0,w1,w27,w46,w134],[w144,w0,w1,w27,w160,w46],[w159,w0,w1,w27,w36,w149],[w161,w140,w2,w27,w36,w134],[w162,w0,w1,w27,w163,w46],[w43,w1,w135,w2,w46,w134],[w131,w132,w1,w27,w46,w134],[w0,w132,w1,w133,w27,w134],[w164,w0,w132,w1,w27,w134],[w1,w135,w129,w27,w46,w134],[w144,w1,w135,w27,w46,w134],[w131,w1,w2,w136,w134],[w165,w1,w135,w2,w46,w134],[w146,w1,w135,w2,w27,w134],[w1,w135,w2,w27,w147,w134],[w0,w1,w2,w166,w27,w134],[w0,w1,w129,w167,w27,w149],[w137,w152,w0,w1,w129,w27],[w137,w142,w0,w1,w129,w27],[w137,w21,w138,w2,w27,w134],[w137,w21,w140,w2,w27,w134],[w140,w2,w27,w139,w36,w145],[w135,w2,w148,w27,w36,w134],[w142,w0,w1,w27,w151],[w1,w135,w129,w27,w36,w149],[w1,w129,w27,w168,w36],[w131,w152,w1,w129,w27,w36],[w131,w142,w1,w129,w27,w36],[w142,w0,w1,w129,w169,w27],[w141,w1,w2,w27,w36,w134],[w138,w2,w27,w139,w36,w134],[w140,w2,w27,w139,w36,w134]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 7) (nx := stop_x_4) (decHints stop_P 51 [0xeccaa7ce1fe1f7c,0x7ca51f51fa2b210f,0xecaa45f45f2eaf1f,0xc4c71f61ff1f00ec,0xbcc31fbc31fcccc4,0x31fbcbcebeb8bbce,0x71f61f31f42fcc]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 57 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w118,w1,w2,w27,w46,w145,w134],[w118,w1,w2,w27,w46,w134],[w118,w1,w2,w27,w36,w145,w149],[w170,w118,w1,w2,w27,w36,w145],[w118,w1,w2,w27,w36,w145,w171],[w118,w1,w2,w27,w36,w172,w134],[w146,w118,w1,w2,w27,w36,w145],[w118,w1,w2,w27,w36,w147,w145],[w156,w118,w1,w2,w27,w36,w134],[w118,w144,w1,w2,w27,w36,w145],[w118,w1,w129,w2,w27,w36,w134],[w118,w1,w2,w27,w36,w134,w149],[w173,w118,w1,w2,w27,w36,w134],[w118,w144,w1,w2,w27,w36,w134],[w1,w4,w129,w27,w46,w134],[w144,w1,w4,w27,w46,w134],[w1,w4,w2,w27,w151,w46,w134],[w146,w1,w4,w2,w27,w134],[w1,w4,w2,w27,w147,w134],[w137,w1,w4,w129,w2,w27,w134],[w137,w1,w4,w2,w27,w134,w149],[w173,w137,w1,w4,w2,w27,w134],[w137,w144,w1,w4,w2,w27,w134],[w4,w2,w148,w27,w36,w134],[w1,w129,w2,w27,w110,w36,w134],[w1,w4,w129,w27,w36,w149],[w1,w129,w16,w27,w34,w36,w134],[w1,w2,w174,w27,w34,w36,w134],[w26,w1,w2,w27,w34,w175,w134],[w1,w2,w27,w34,w175,w134],[w26,w1,w2,w27,w34,w46,w134],[w1,w154,w2,w27,w34,w36,w145],[w144,w26,w1,w27,w34,w36,w145],[w176,w1,w2,w27,w34,w36,w134],[w1,w154,w2,w27,w34,w36,w134],[w26,w1,w129,w27,w34,w36,w134],[w144,w26,w1,w27,w34,w36,w134],[w1,w177,w2,w27,w34,w36,w134],[w178,w1,w2,w27,w34,w134],[w179,w1,w2,w27,w34,w46,w134],[w162,w1,w2,w27,w34,w46,w134],[w1,w129,w2,w27,w34,w46,w134],[w1,w129,w27,w34,w46,w134],[w144,w1,w27,w34,w46,w134],[w180,w1,w2,w27,w34,w36,w134],[w1,w129,w27,w34,w36,w172],[w146,w1,w2,w27,w34,w134],[w1,w181,w2,w27,w34,w36,w134],[w1,w2,w27,w34,w147,w134],[w156,w162,w1,w2,w27,w34,w36],[w1,w129,w2,w27,w34,w36,w182],[w1,w183,w2,w27,w34,w36,w134],[w132,w1,w2,w27,w34,w36,w134],[w162,w1,w129,w2,w27,w34,w36],[w173,w162,w1,w2,w27,w34,w36],[w1,w2,w148,w27,w34,w36,w134],[w1,w129,w2,w34,w150,w36,w134],[w1,w129,w2,w27,w34,w151,w134],[w1,w129,w27,w34,w36,w149],[w152,w1,w2,w27,w34,w36,w134],[w1,w138,w2,w27,w34,w36,w134],[w1,w140,w2,w27,w34,w36,w134],[w33,w2,w16,w79,w110,w36,w145],[w184,w2,w27,w79,w110,w36,w145],[w185,w2,w16,w27,w110,w36,w145],[w161,w55,w16,w27,w36,w145],[w0,w129,w16,w27,w79,w36,w134],[w137,w0,w1,w129,w16,w27,w134],[w137,w0,w1,w2,w174,w27,w134],[w137,w165,w0,w1,w2,w16,w134],[w131,w1,w129,w16,w27,w36,w134],[w131,w1,w2,w174,w27,w36,w134],[w131,w165,w1,w2,w16,w36,w134],[w186,w26,w0,w1,w2,w27,w134],[w131,w26,w1,w2,w27,w175,w134],[w131,w1,w2,w27,w175,w134],[w0,w1,w129,w27,w175,w134],[w144,w0,w1,w27,w175,w134],[w187,w26,w0,w1,w2,w27,w134],[w137,w176,w0,w1,w2,w27,w134]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 423 [0x1c7c7c1d1dfbfb2b,0x1f1c1c0e2b2e7c1c,0xfbdca2ba1e2b51fe,0xfb1c61fed68f1fcb,0xf0e1c71ffb71f61f,0x7c42fe1f1cdc7c31,0xf2ba61fa2b42f55f,0x4c29d4c51ffb1c71,0xaae1f02f7c7c24c2,0xaa7c7c229c9c6d6d,0x51f13fdd9c4c9c22,0xb0e5b9c9c24c9c9c,0x61f8b8b2d5b5b2b2,0xb2271f8b8b2d8b8b,0x2f2ba5b5b2b2b8b8,0xb12f1c7ca2b12f25,0xf5b5ba5b2ba2baa2,0x2fb40df4c4c31f81,0x2ba7c81f4cb40df5,0xd4c8b2d8b02f1cfb,0x4c8b8b42f8b2d8b2,0xd8b8b12f6d8b4c9c,0xacac7c7c07c8b8b6,0x2b2b007c7ccccc00,0xb005b0a07c7c5b5b,0xcc0cc0acc8bcc8b5,0xec5b5b2b2b00ebeb,0xc08bbc8b8bac8bac,0xbec0a7cf23febac7,0xea62fad02f7c7ce,0x7c9dccebebececcc,0x49f13fcceb00aa7c,0xa0f8ba0febebddeb,0xb8b8d8b2e4da0f8b,0xb5b2b2b005b5bec8,0x8b8bbc8b8bc3f8b5,0xb008bbc8b8b0065f,0xcc0a8bcc5b5b2b2,0xf7cf3d7c23f0ebcc,0x22f33f62fa22f081,0xb460df8bcccceb07,0x72febccec33f91f8,0xec3e8bebeb8bbc8b,0x43f75f91ffb2b8b,0xe8dfc2e8ded8edcc,0x10f2ced2c8d8d2c2,0xdfec10f40ffc40f,0x7cd3f07c0abc7bb6,0xc0cccc001e7cac0e,0xc4c4c5b5b0ecc00c,0xb6b5d7b4c7b22ccc,0xcccc9c9c7b6b227,0xa7b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w137,w0,w1,w154,w2,w27,w134],[w137,w26,w0,w1,w129,w27,w134],[w137,w144,w26,w0,w1,w27,w134],[w137,w165,w26,w0,w1,w2,w134],[w131,w1,w154,w2,w27,w36,w145],[w137,w0,w1,w154,w2,w27,w145],[w131,w144,w26,w1,w27,w36,w145],[w131,w176,w1,w2,w27,w36,w134],[w131,w1,w154,w2,w27,w36,w134],[w0,w1,w154,w2,w155,w27,w36],[w131,w26,w1,w129,w27,w36,w134],[w131,w144,w26,w1,w27,w36,w134],[w131,w165,w26,w1,w2,w36,w134],[w83,w2,w27,w110,w36,w145,w157],[w156,w2,w27,w79,w110,w36,w157],[w188,w2,w27,w79,w110,w36,w145],[w1,w189,w2,w79,w36,w145],[w1,w55,w27,w110,w36,w145,w172],[w83,w1,w190,w2,w27,w36,w145],[w83,w1,w27,w110,w36,w145,w172],[w156,w83,w1,w27,w110,w36,w145],[w1,w2,w27,w191,w110,w36,w145],[w1,w2,w27,w192,w110,w36,w145],[w1,w2,w193,w27,w110,w36,w145],[w156,w83,w0,w27,w79,w36,w157],[w0,w2,w27,w192,w79,w36,w157],[w185,w188,w0,w2,w27,w79,w36],[w178,w0,w2,w27,w79,w134],[w0,w1,w2,w27,w194,w134],[w0,w1,w55,w27,w46,w134],[w185,w83,w0,w1,w27,w36,w172],[w195,w0,w1,w2,w27,w134],[w83,w0,w1,w27,w46,w134],[w156,w83,w0,w1,w27,w36,w134],[w0,w1,w2,w158,w27,w36,w145],[w0,w1,w2,w158,w27,w36,w134],[w173,w83,w0,w1,w27,w36,w134],[w0,w1,w2,w27,w196,w46,w134],[w0,w1,w2,w27,w196,w145,w134],[w0,w1,w2,w27,w196,w134],[w0,w1,w2,w27,w160,w46,w145],[w0,w1,w129,w27,w79,w46,w134],[w144,w0,w1,w27,w79,w46,w134],[w0,w1,w2,w27,w160,w46,w134],[w0,w1,w2,w27,w197,w36,w145],[w0,w1,w2,w27,w191,w36,w134],[w0,w1,w2,w27,w160,w36,w172],[w146,w0,w1,w2,w27,w79,w134],[w0,w181,w2,w27,w79,w36,w134],[w0,w1,w2,w27,w192,w36,w134],[w0,w1,w2,w27,w79,w147,w134],[w112,w144,w0,w1,w2,w27,w145],[w112,w0,w1,w129,w2,w27,w134],[w112,w144,w0,w1,w2,w27,w134],[w0,w129,w2,w27,w79,w36,w182],[w0,w2,w148,w27,w79,w36,w134],[w159,w0,w1,w2,w27,w36,w134],[w0,w1,w129,w27,w79,w36,w149],[w0,w1,w2,w27,w160,w36,w149],[w0,w1,w2,w27,w197,w36,w134],[w0,w138,w2,w27,w79,w36,w134],[w0,w1,w2,w27,w198,w36,w134],[w0,w140,w2,w27,w79,w36,w134],[w144,w0,w1,w2,w27,w160,w36],[w0,w1,w2,w27,w199,w36,w145],[w0,w1,w2,w27,w163,w36,w157],[w0,w1,w177,w27,w46,w134],[w188,w0,w1,w27,w46,w134],[w0,w1,w2,w27,w200,w134],[w131,w1,w177,w2,w27,w36,w134],[w0,w1,w2,w201,w27,w134],[w178,w131,w1,w2,w27,w134],[w202,w0,w1,w2,w27,w36,w134],[w0,w1,w129,w27,w203,w46,w134],[w0,w1,w2,w27,w163,w46,w134],[w0,w1,w27,w163,w46,w145],[w162,w0,w1,w27,w203,w46,w134],[w0,w1,w27,w163,w46,w134],[w187,w162,w0,w1,w2,w27,w145],[w187,w162,w0,w1,w2,w27,w134]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 390 [0xb005b907b282fa1b,0xccbc82f6b92f92f5,0xb53ffb10f0ccccbc,0xced888cfcbed53fc,0xf2b2bdcdc2b2b88f,0x3f8dfb10f6bb980d,0x9b09beb53f8dbc85,0xc20f20fecec1e09b,0xb0eabda1eec229c9,0xbda1b1b7b7b00996,0xe26b6b26b2aa6b6b,0x1e4b761e6ba6b6b0,0xbaabda1b1b04b4b0,0xe3f4b991e24b4ba4,0x91bab0b0e4baabda,0x1d1c4b91babe3fab,0xeabda1b96baeb0eb,0xeaebe80dfebebbd0,0x17fae80df00999c0,0xf6ba29d02f9090df,0x63fdd13f6b4ba2f3,0xdf63f4b6b01d1c7b,0xfb440cbb1b17f190,0xc8bab3c033c6d05b,0xb4b95bfbeb1ab3cb,0x7ba04b5d04b6bbc8,0xf490dfeccc4b1b7b,0xf3f7b95bfb11f081,0x6d85f6becbc8b85f,0x6d105bfba6ba7bab,0xb95bfb7b6d1bc3c9,0xf63f6b59f9b073f4,0xd6ba22cccc0e9c20,0xb994b6b22ab8c5d5,0x59c0eeb9c9c8c0e4,0xb1b0099cccc9b9b5,0x9b0eeb9b9bcc0cc1,0xebbcbc99004b5d0e,0x8b8bbc7c5b5b00eb,0xb07b6b9d1ebc7cec,0xb0eabda1b9dad4b4,0xa0e4ba0e4b9c9ca4,0x2eabdaa1f26d1e4b,0xeacc6baa1fcc22cc,0x1e4b5dcc0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w187,w0,w1,w129,w2,w27,w134],[w0,w1,w2,w27,w163,w36,w182],[w0,w1,w2,w27,w199,w36,w134],[w162,w0,w1,w2,w27,w163,w36],[w0,w1,w2,w27,w204,w36,w134],[w96,w179,w0,w1,w27,w46,w134],[w0,w1,w27,w205,w46,w134],[w131,w43,w179,w1,w2,w36,w145],[w131,w179,w1,w2,w27,w46,w134],[w206,w0,w1,w2,w27,w46,w134],[w179,w0,w1,w129,w27,w46,w134],[w179,w0,w1,w2,w27,w151,w134],[w43,w1,w135,w2,w36,w46,w145],[w131,w43,w1,w2,w46,w134],[w207,w0,w1,w2,w46,w134],[w0,w1,w183,w27,w46,w134],[w208,w0,w1,w27,w46,w134],[w0,w1,w209,w27,w46,w134],[w0,w132,w1,w27,w46,w134],[w131,w162,w1,w2,w27,w46,w134],[w162,w0,w1,w2,w27,w151,w46],[w0,w1,w129,w10,w27,w46,w134],[w131,w1,w129,w2,w27,w46,w134],[w144,w0,w1,w129,w27,w46],[w0,w1,w4,w129,w27,w46,w134],[w21,w1,w129,w27,w46,w134],[w0,w1,w129,w210,w27,w46,w134],[w131,w1,w129,w27,w46,w134],[w211,w0,w1,w129,w27,w46,w134],[w212,w0,w1,w129,w27,w46,w134],[w0,w1,w129,w27,w150,w46,w134],[w213,w0,w1,w129,w27,w46,w134],[w213,w0,w1,w129,w27,w134],[w173,w144,w0,w1,w27,w46],[w144,w0,w1,w4,w27,w46,w134],[w144,w21,w1,w27,w46,w134],[w131,w144,w1,w27,w46,w134],[w144,w211,w0,w1,w27,w46,w134],[w144,w212,w0,w1,w27,w46,w134],[w144,w0,w1,w27,w151,w46],[w0,w1,w214,w27,w46,w134],[w215,w0,w1,w27,w46,w134],[w0,w1,w2,w136,w27,w134],[w131,w165,w1,w2,w46,w134],[w21,w1,w2,w27,w151,w46,w134],[w131,w180,w1,w2,w27,w36,w134],[w146,w0,w1,w2,w27,w147],[w131,w1,w129,w27,w36,w172],[w146,w21,w1,w2,w27,w134],[w146,w131,w1,w2,w27,w134],[w131,w1,w181,w2,w27,w36,w134],[w21,w1,w2,w27,w147,w134],[w131,w1,w2,w27,w147,w134],[w0,w1,w2,w216,w27,w134,w182],[w162,w0,w1,w2,w216,w27,w134],[w0,w1,w129,w2,w216,w27,w134],[w173,w0,w1,w2,w216,w27,w134],[w137,w0,w1,w129,w2,w27,w182],[w137,w0,w1,w183,w2,w27,w134],[w137,w0,w132,w1,w2,w27,w134],[w137,w162,w0,w1,w129,w2,w27],[w173,w137,w162,w0,w1,w2,w27],[w137,w165,w162,w0,w1,w2,w134],[w0,w1,w129,w2,w167,w27,w134],[w137,w0,w1,w2,w148,w27,w134],[w137,w0,w1,w129,w27,w149],[w137,w165,w0,w1,w129,w2,w134],[w137,w152,w0,w1,w2,w27,w134],[w137,w0,w1,w138,w2,w27,w134],[w137,w0,w1,w140,w2,w27,w134],[w137,w165,w144,w0,w1,w2,w134],[w131,w165,w162,w1,w2,w36,w145],[w131,w165,w1,w129,w2,w36,w145],[w131,w165,w144,w1,w2,w36,w145],[w21,w140,w2,w27,w36,w145],[w165,w1,w135,w2,w36,w145,w134],[w131,w1,w129,w2,w27,w36,w182],[w131,w1,w183,w2,w27,w36,w134],[w0,w1,w129,w209,w27,w36],[w131,w132,w1,w2,w27,w36,w134]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 504 [0x29b9cccc20f7b7b0,0xabda2209b920fa1f,0xa6b4b6b6b4c22a,0xf7c7c006beb6b6b,0x9c9b7b29d0e26b9e,0xe2b83f1c2b69f8,0xcc00ebca0dfeba2e,0xaa4b4b6baaebcceb,0x4b7b4b7b0e4b6bbd,0xb5d6ba22cccc4c4c,0xe4b994b6b224b7b7,0xb4b9c0eeb9c9c7b0,0xb22ebeb4b4b9c9c4,0x4b4beb24b24b99a4,0xf6d6d4b4b1b0df6d,0x80df6b6ba22b1f23,0xfeb3c6bc1f95f222,0xb4b24b2b0dfb0fb1,0xb9c9c7b4badebec1,0x9d7c6b29d4b6bebe,0x6daa229dadacac4c,0xccc9d9d27f9c9c6d,0xcecaa7c7c9dcc9dc,0x4b6b62f1eccebebe,0x5d6becec6d6d7b7b,0xebeb9c9c4b7b4b7b,0x29c9c2acacdd6b4b,0x49f9cdd4c9c22aa2,0xbebdddd04f9c9cdd,0xbcceb00aa7c7cdde,0xc9c1e4bebebcc0ee,0xbda4b7b9c4bebeb9,0xb4b7b7b5d6ba22aa,0xa7b4b994b6b227b7,0x45f93f1eabd0eabd,0xcecaa9a9a9eca45f,0xa2e2ba5f1c2b1e0e,0x45f45f0093fcc2e,0x5b9c9c24c77cccc0,0xb8dedebeb9c9c10f,0xe8d10fbc1e8d8b8,0x5b2b2b5b5becbcbc,0xc2d2dbcc3f8b8b5b,0x79f5b5b005b5bbcb,0x5f8b8b1ebc8b8bbc,0xb5b2b2b2d2d22bc6,0xbcbc8b8bbc89f5,0x4f5b5bbcbc00bcbc,0xf0a0a7bad4b7b4b1,0x7b52fb5f0eb20ac1,0xf7b3cab7b7bb5f7b,0xf0e7bebeb460df12,0xf1c1d0a0e7ba3fa2,0xbc070b2fa024fa2,0xc4cdbdb2c34fbbbb,0xd2dcc0ccbcccdc89,0xcab4c113d3dabab2,0x3c7b4b4b1b0dfab4,0xb1f0eb0aebab]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w33,w0,w132,w1,w27,w36,w134],[w162,w0,w1,w217,w27,w36,w134],[w131,w162,w1,w129,w2,w27,w36],[w173,w131,w162,w1,w2,w27,w36],[w131,w165,w162,w1,w2,w36,w134],[w0,w4,w2,w148,w27,w36,w134],[w131,w1,w2,w148,w27,w36,w134],[w0,w1,w2,w27,w150,w151,w134],[w0,w1,w129,w27,w150,w36,w149],[w131,w1,w129,w2,w27,w151,w134],[w0,w1,w129,w27,w151,w149],[w142,w0,w1,w2,w27,w36],[w21,w1,w129,w27,w36,w149],[w131,w1,w129,w27,w36,w149],[w152,w0,w1,w129,w27,w36],[w142,w0,w1,w129,w27,w36],[w131,w165,w1,w129,w2,w36,w134],[w1,w135,w2,w27,w36,w134,w149],[w1,w2,w27,w168,w36,w134],[w131,w152,w1,w2,w27,w36,w134],[w21,w138,w2,w27,w36,w134],[w131,w1,w138,w2,w27,w36,w134],[w173,w1,w135,w2,w27,w36,w134],[w21,w0,w140,w2,w27,w36,w134],[w21,w140,w2,w27,w36,w134],[w131,w1,w140,w2,w27,w36,w134],[w131,w165,w144,w1,w2,w36,w134],[w218,w0,w1,w2,w27,w36,w134]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 205 [0x5b5b2b0df3d7cc1f,0x3f09dadcca22f44f,0xadcccceb07babcc3,0x9c6b7b7bcccc4c4c,0x7b6b4b4b6bcc4c7b,0xb113c3c0e7bebc2f,0xb3d3d4c4c3c3c4b4,0xf8b8bebab4b7b7b4,0x4c9c4c1e2dbc460d,0xd6d2d2d460df6d2d,0x4f3ebc8b8bbc54f2,0xbbc74febccd2fbc6,0x12d2dbcecbcbcebe,0x91f2d2d3c7b4c2d1,0xd9c4c7b7b2d4cd2f,0x3c7b6b114c6ba2f6,0x7b6b74f72f4c4c3c,0xc07a3fc5f6b7bc2f,0x9fa2b54f84f7cbcc,0x4fbc3debeb84fbc7,0xcebeb8bfb1c0ebc6,0xbd2f84f5bbceb1eb,0x2d2d6d4cbc37f1cf,0x9f2babc2d6d24f6d,0xe9c73fd5f1c0efb8,0xf9c9cb2f59f4c4c1,0xabfb5bcc708cf073,0x97b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 268 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w118,w1,w2,w27,w36,w46,w145],[w39,w118,w1,w2,w27,w36,w145],[w118,w1,w2,w27,w36,w145,w172],[w156,w118,w1,w2,w27,w36,w145],[w118,w1,w2,w27,w36,w145,w134],[w118,w1,w2,w27,w36,w134],[w219,w118,w1,w2,w27,w36],[w4,w2,w67,w27,w36,w145],[w220,w1,w4,w2,w27,w36,w145],[w1,w4,w2,w27,w36,w145,w221],[w1,w4,w2,w27,w46,w145,w134],[w1,w4,w2,w27,w46,w134],[w1,w4,w2,w27,w36,w145,w149],[w170,w1,w4,w2,w27,w36,w145],[w1,w4,w2,w27,w36,w145,w171],[w1,w4,w2,w27,w36,w53,w145,w172],[w222,w1,w4,w2,w27,w36,w145,w172],[w1,w4,w2,w27,w36,w172,w134],[w146,w1,w4,w2,w27,w36,w145],[w1,w4,w2,w27,w36,w147,w145],[w156,w1,w4,w2,w27,w36,w53,w145],[w156,w1,w4,w2,w27,w36,w134],[w137,w1,w4,w2,w27,w134],[w1,w4,w2,w223,w27,w36,w145],[w144,w1,w4,w2,w27,w36,w145],[w1,w4,w129,w2,w27,w36,w134],[w1,w4,w2,w27,w36,w134,w149],[w173,w1,w4,w2,w27,w36,w134],[w144,w1,w4,w2,w27,w36,w134],[w26,w2,w16,w27,w34,w36,w145],[w2,w16,w27,w34,w79,w36,w145],[w1,w2,w27,w34,w36,w224,w145],[w225,w1,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w36,w145,w226],[w184,w1,w2,w27,w34,w36,w145],[w1,w2,w16,w27,w34,w36,w145,w134],[w1,w2,w16,w27,w34,w36,w134],[w219,w1,w2,w16,w27,w34,w36],[w26,w1,w2,w27,w34,w36,w175,w145],[w1,w2,w27,w34,w36,w175,w145],[w227,w1,w2,w27,w34,w36,w145],[w26,w1,w2,w27,w34,w36,w145,w228],[w1,w2,w27,w34,w36,w145,w228],[w229,w1,w2,w27,w34,w36,w145],[w26,w1,w2,w27,w34,w36,w46,w145],[w26,w1,w2,w27,w34,w36,w145,w172],[w26,w1,w2,w27,w34,w36,w145,w134],[w26,w1,w2,w27,w34,w36,w134],[w219,w26,w1,w2,w27,w34,w36],[w1,w55,w2,w27,w34,w36,w145],[w83,w1,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w36,w145,w182],[w156,w1,w2,w27,w34,w36,w157],[w1,w177,w2,w27,w34,w36,w145],[w188,w1,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w36,w157,w134],[w178,w1,w2,w27,w34,w36,w145],[w179,w1,w2,w27,w34,w36,w46,w145],[w179,w1,w2,w27,w34,w36,w145],[w39,w1,w2,w27,w34,w46,w145],[w1,w2,w27,w34,w46,w145,w134],[w1,w2,w27,w34,w46,w134],[w1,w2,w27,w34,w36,w145,w149],[w170,w1,w2,w27,w34,w36,w145],[w1,w44,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w36,w145,w171],[w173,w1,w2,w27,w34,w36,w145],[w180,w1,w2,w27,w34,w36,w145,w172],[w180,w1,w2,w27,w34,w36,w145],[w156,w1,w2,w27,w34,w36,w172],[w1,w2,w27,w34,w36,w172,w134],[w146,w1,w2,w27,w34,w36,w145],[w1,w181,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w36,w147,w145],[w156,w1,w2,w27,w34,w36,w134],[w162,w1,w2,w27,w34,w36,w145,w134],[w162,w1,w2,w27,w34,w36,w145],[w1,w129,w2,w27,w34,w36,w145,w134],[w1,w129,w2,w27,w34,w36,w145],[w144,w1,w2,w27,w34,w36,w145,w134]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 268) (nx := stop_x_6) (decHints stop_P 2494 [0x7ccb1c1c7c7c1d1d,0x7ccb7ccb2b1e7ccb,0x82b80e1ced1c0e2b,0x1fe1f2bed2b6a686,0xbfb61ff1ffb2b2b5,0xccb7c7ccbcb7c7cc,0x71ffb2bed86681c1,0x1c1c7c7c1d1dfbed,0xed1c0e2b0e7c2b7c,0xfbfb5b5b2b2b1c2b,0xbdce5fe5fcbe5fcb,0xbedfbdce5fcbe5fc,0x1f1cdc31f68680ef,0x30dfcbeddc42f1cf,0xbfbcbededcbcbed9,0xed1ced55f1c8668f,0xc930dffbfb5b5bdc,0xbdcedfbdceddcedd,0x7cfbfb5b5bdc02ff,0xcb7ccbdc7c7cdc2b,0xcbdc7c7cdc2b7c7c,0x31fdc2be1f7ccb7c,0xb13fedf1feddc02f,0xfb1c6a68682b83e2,0x1c1cfbfbdcfb2b1c,0x1e7c2b5b2b1d2b2b,0x7c2b1c2b7c2b1e1c,0x2b1c0e2b7c2b2b5e,0x2b1c1e2b1e7c1c2b,0xf12f52f2b1c2b51f,0xe2b1c1e2b1c23f81,0xdcfbdcfbdc2b2ba2,0xdcfbdcfbdcfbdcfb,0xe2bdc2b2bfb2bfb,0xefb1e7c2b5b2b5b,0x2b2b1e7c1c2b2b1c,0x2b1c2b2b1c0e2b7c,0x2b2b1c1c2b2b1c1e,0x5e80c0e80c81e51c,0xe85881e51edc1e2b,0xe2b5e85e51e85e50,0xbbbbbcb3b8b2d3b3,0x28ba286685b885bc,0xc8b5c5c66dc8b1e6,0x3b53b5566dc8b66d,0x5bbcbbbcb5c5c665,0xc8b6868665b85b85,0x7c3e21d266a28b2d,0x1c7c1c7ce1f60f7c,0x2b9c54c51e9c22aa,0x5b0e9c5b9ca2ba0e,0x21d1e25b55b5b55b,0x1c7c7c1c7c7c00fe,0x7c1c51f7c60f1c2b,0x2b1c7c1c7c1c7c1c,0xc9c62f4c0e22b1ea,0xa2b2ba2b2b22f9c4,0x4c9c80f33fa2ba2b,0xdb3b8b3b8bdb5b9c,0xbcbbbcb8bcbf1f8b,0x8b88bdb8bdbbb8bb,0x8b6d9c8b5c8b6868,0xbbbbcb3b8b2d3b0e,0x555b86685b225bcb,0x8b2d8b8b2d8b8b5b,0x3b8b59c8bdb8b61f,0xbcbbbcb71f8b53b5,0x8b68685b25b21e5b,0xb62b556d5b8b5b6d,0x2d28b25b5bdc6862,0xc9cfb8bfb8b31f8b,0xdcdc8b558b55b5b9,0xb6d28b8b2a2b8b2b,0x8b58b2255b5b91f8,0xbbbbbcb3b2c2c3b2,0xd8b8b866825b5b2c,0x10f6d5b56d55b5b6,0xd440dfdbdb42f9cf,0xe2f56d8b91f8b6d6,0x55f640df0e53b53b,0x25b25b55bbcbbbcb,0xb72f8b6d55686855,0xb5b9c8b8b9c5b9c8,0xfb8b28b2d22b6655,0x22b8ba2b5b5b8bfb,0x8b0e28b8b72f6d8b,0x2f8b2d8b5b5b221e,0xcdc8bdb8b8b9c9c0,0x1c2b1c2b1e25b5bd,0x5b2b0e20e2ba1e2b,0x1c7c9e21d22a0e2b,0x7c1c0e2b1c2b1c7c,0x43f75f1e2b1c7c1c,0xbdb88a2e2b92f82f,0xbcbbbcbdb3bdb3bd,0x21e8dcdc2b2b3e8b,0x2b2b5b5c65b22b2b,0xcbbbbbcb3bdbdb3b,0x5b25b5b286688b8b,0xbdbdddb5bdb0e2db,0xb8bdb4cdb13f41fd,0x4c4c29d4c9c4c8bd,0xcfb7c2e4c24c253f,0xa2b8b8b52fe3ffb7,0x4c5b80f80f4c22ba,0x4c62fc40df0e4c22,0xc40df4c8bf3f8b0e,0xb28b2d4cc40df75f,0xb7c8b8b12f8b2d28,0xb4c9c9c1c8bfb8bf,0x3f6d8b4c8b8bf3f8,0xca8ba2b8b2b8b2b4,0xd28b8b91f8b6d8b9,0x4c8b8bfbfb8b28b2,0x8b72f6d8b2b8ba2b,0xc81f8b2d8b8b2d8b,0x82f6d8b4c8b8b6d4,0xfbfb7c24c4c28b6d,0x229c2baa2b8b8b7c,0xcdd0e4c25b5b9c4c,0xd40df9c23f41f4c4,0xf8b4c8b4c9c4c22f,0xc1ecb9c9c92fd40d,0xbcbeb3d1ecb4d6c0,0x40d0d4d0d4d6c6cc,0x3d0d44d440d8840d,0xcb2cfc6c1ecbeb0d,0xd2c2c6c0e0deb3d,0xb864642c2c0d6c0d,0x8b5bacac0dacbb8b,0xcbcb004d0d05b8b,0x5b0d0d8bbbb84664,0xeac3d7c7c5b8b8b,0xacac7c7c6c6c0d0d,0x8b6c8b0d2c8b6c0d,0xb64648b48b2c8b6c,0x8b0eb8bbb8bb868,0x5b5b8b0d5b8b8bec,0x8bbbb846645bcbcb,0x8bebeb8b8b08beb0,0xbbc6c8b0d8b150df,0x8b8b5b6ca0feb8b8,0xc7ceb0d8b8ba0f5b,0xc0eac3d3dac3d7ca,0xaa03d63faceb7c7,0x5f0acac02bfbfb2b,0xcebac7c7c3d8b8b8,0xcebeb5beb5beb0ea,0xcebebaceb7cac7ca,0xbfb2b0aa07c7c0ea,0xd4d0e7c0acac02bf,0xd0dacac7c7c73f04,0xcb0cb4d4d0d00d00,0xcac6464ccac7c7c0,0xfccac4d4dbb8bb8a,0x4d5b8b8b5bacaca1,0x8bbbb846644d4d0d,0xd4d5b8b8b5bac4d,0x8b4dacac8d8d2c4d,0xb5b0d8b450df8b5b,0xbcb5bcb8b4d0d5b8,0xb8b64648bec8bbc5,0xc08b0ec8bbb8bb88,0x846644d8b0d0e8be,0xc0e8b08bec08bbbb,0x83f7c7cec8b8b8d2,0x5b8b8b5b0cc650df,0x5f95f4db1f8b8b4d,0xb2b0aa07c7cac3df,0xaca1fac73f02bfbf,0x7c27f8b8bc1f00ac,0x4fac83f0eac7c3d,0xeacd3fac7c7c93f,0xacf5fec5bec5bf5f,0xfb2b0aa07c7caceb,0x7ceb7c0acac02bfb,0xcb44d4cb7c7c0eac,0x6466fc60e4d0d44d,0x84d0ebb6844d0ecb,0xe65b8b8b5b04da08,0xa664d94f4da664d0,0x84cbcb466cb44cba,0x5b06ca0886c0ebb6,0x1e6fc60d0d5b8b8b,0xbac0daa66eb6ca6c,0xa50df8b0d8b0d2c8,0x648b2c6c8b8b4d8b,0x8bacac8bbb8bb864,0xec5b5bcb8b8bcb0e,0x8b77cbcb8b8bcb8b,0x5b8b6c8b8b5b5bdc,0xd5bcb5bcbec8b5b,0xe64d48b8ba0f4d4d,0x4dcc08bbbb8444d0,0xb8b4dcc5bcbcb5b0,0xb5bcb94fa5f8d8d8,0xbbbb846648b8bcb5,0xc0ecb6c5b06c3d08,0x650df6c6c0d0d5b6,0xb6c8b6c3d6c650df,0xdc8b77eb3d8cf6c8,0xaccc8bcb8bcb5b5b,0x5b8ba0f3d8b8ba5f,0xfb2bdcdc7070775b,0x4f8bac08b8b0fb2b,0x8bcb8b00cb5b5ba,0x644d6c6c4d05b5b0,0x5bac8b8b8bbbb846,0xeacec5bcb7ccb5b,0xcecb50df7c7c0d0d,0xc0ac8ba4f8bac7c7,0xd0d99f6c0d6ccb7,0x84664cb0d0e00dcb,0xb8b5b04dac08bbbb,0xc0d2c2c6c0e0d5b8,0xeb0c1e0acac2c2ca,0xc1d2e02b4d6c4d4d,0xebacccac2b60faca,0xeb4dcc4d1eeb1e0,0xb1c2b1c0e2b3e01d,0xb5beb5b5b0eeb5be,0xcacebacac005b4d5,0x1c60f1c2b1e083fa,0xcac99facebac2b2b,0xb1c1c2b3e014facc,0xebcceba2fb5f0e02,0x1c2b2b7e01d00a3f,0xcc1c2b1c2b1c2b2b,0xcbc3f8b5bebcceb7,0x6c8b6c8b6c0dcb8b,0x88b868b64648b48b,0xbeceb8bbb8bbb8bb,0xb005bcb8b0dcb0e8,0xbeb5b8bbbb846645,0x8beb8b65f0e8b5b8,0xd4d4deb8b8bbc6c,0xd2c2cac0d4d0d4d,0x6640cb0dcb000dac,0xb5b0ac0d08bbbb84,0xf8bacac2c2c5b8b8,0x4debeb0dcb8bcbc3,0x64648bbc5b05b08b,0x5b8b5bec8bbb8bb8,0x8bcb8b0dcb8b8bec,0xeb8b8bbbb846644d,0x4d4da0f8ba0f0e8b,0x8bcbec8b8b8d4d8b,0xb5b5bcb8b8ba0f8b,0xdcc08bbbb84664c,0xc2c6c0d5b8b8b5b0,0xf2c2ca0fa0f8b8b2,0xb5b8beb5b5bf5f24,0x1e5ba0f8bdc8b0c5,0x4f8b8b7cdc8bec8b,0xb2f8b4d5b5bebeb2,0xdc7070775b5b8b8b,0x8b8b0fb2bfb2bdc,0xb008b5b5b34f8bec,0xb5b0cb0d0dcb00e8,0x8b8b8bbbb8466405,0xcf5b8bec8b5b5bec,0xfecec3d6c6cc3f9,0x8b8bec8b34f8bec1,0x8b8b2c2ceb0d4d4d,0xbbb846645bcbcb5b,0x5b8b8b5b0cc0d08b,0x5f640dfeb44f2c2c,0xd4debec0dcb0dcb6,0x64e2f0eeb05b05b4,0x8bec8b8bbb8bb864,0xb8b8beb5beb8bc2f,0x5b7c8b44f8b5b5be,0xb02bfbfb2b07705b,0xe8b0e08b8bc2fec8,0xebeb54f8bdc8b001,0xdc775b5b8b6c8b8b,0x1e8bcb5b000e5bdc,0x44d0d6c4d8b8b7cf,0xb05b5b08bbbb8466,0xd2c2c5b0d0e00d5,0x54f7cf8b0d8b0dac,0x5b05b0aacac2c2c,0x260df1e8bcc6c5b0,0xf4d4da0f4dcb0dcb,0x4d0e64d48b8b0ea0,0xd0e5b4d08bbbb844,0xc4d5b4d0e04d5b04,0x8d4d8bb2f8b0e4dc,0xd5b005b5b0adad8d,0xeb1e8beb4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w144,w1,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w36,w134,w182],[w162,w1,w2,w27,w34,w36,w134],[w1,w129,w2,w27,w34,w36,w134],[w1,w2,w27,w34,w36,w134,w149],[w173,w1,w2,w27,w34,w36,w134],[w144,w1,w2,w27,w34,w36,w134],[w0,w2,w16,w27,w230,w36,w145],[w26,w0,w2,w16,w27,w36,w134],[w219,w26,w0,w2,w16,w27,w36],[w2,w16,w27,w79,w110,w36,w145],[w0,w2,w16,w79,w203,w36,w145],[w33,w0,w2,w16,w79,w36,w145],[w0,w55,w16,w27,w79,w36,w145],[w83,w0,w16,w27,w79,w36,w145],[w0,w2,w27,w79,w36,w224,w145],[w225,w0,w2,w27,w79,w36,w145],[w0,w2,w27,w79,w36,w145,w226],[w184,w0,w2,w27,w79,w36,w145],[w185,w0,w2,w16,w27,w79,w36,w145],[w0,w2,w16,w27,w79,w36,w145,w134],[w0,w2,w16,w27,w79,w36,w134],[w219,w0,w2,w16,w27,w79,w36],[w231,w0,w2,w16,w27,w36,w145],[w0,w232,w2,w16,w27,w36,w145],[w179,w0,w2,w16,w27,w36,w145],[w0,w1,w2,w16,w27,w46,w134],[w180,w0,w2,w16,w27,w36,w145],[w179,w0,w2,w27,w36,w224,w145],[w233,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w234,w145],[w0,w235,w2,w16,w27,w36,w145],[w137,w0,w1,w2,w16,w27,w134],[w0,w236,w2,w16,w27,w36,w145],[w0,w1,w223,w16,w27,w36,w145],[w0,w1,w2,w237,w27,w36,w145],[w144,w0,w1,w16,w27,w36,w145],[w238,w0,w1,w2,w27,w36,w145],[w0,w1,w129,w16,w27,w36,w134],[w144,w0,w1,w16,w27,w36,w134],[w0,w1,w2,w174,w27,w36,w134],[w238,w0,w1,w2,w27,w36,w134],[w165,w0,w1,w2,w16,w27,w36,w134],[w186,w26,w0,w1,w2,w27,w36,w145],[w26,w0,w1,w2,w27,w230,w36,w134],[w0,w1,w2,w27,w239,w145],[w0,w1,w2,w27,w36,w240],[w131,w26,w1,w2,w27,w36,w175,w145],[w137,w26,w0,w1,w2,w27,w175,w145],[w26,w0,w1,w2,w27,w175,w134],[w137,w0,w1,w2,w27,w175,w145],[w0,w1,w2,w27,w175,w145,w134],[w0,w1,w2,w27,w175,w134],[w241,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w242,w145],[w187,w26,w0,w1,w2,w27,w36,w145],[w26,w0,w1,w2,w27,w203,w36,w134],[w26,w0,w1,w2,w27,w46,w134],[w137,w26,w0,w1,w2,w27,w134],[w243,w0,w1,w2,w27,w36,w145],[w26,w0,w1,w223,w27,w36,w145],[w0,w1,w154,w2,w27,w36,w145],[w144,w26,w0,w1,w27,w36,w145],[w176,w0,w1,w2,w27,w36,w134],[w0,w1,w154,w2,w27,w36,w134],[w26,w0,w1,w129,w27,w36,w134],[w144,w26,w0,w1,w27,w36,w134],[w165,w26,w0,w1,w2,w27,w36,w134],[w2,w27,w79,w110,w36,w145,w157],[w33,w1,w2,w79,w110,w36,w145],[w1,w55,w2,w27,w110,w36,w145],[w83,w1,w2,w27,w110,w36,w145],[w1,w2,w27,w79,w110,w36,w145,w172],[w156,w1,w2,w27,w79,w110,w36,w145],[w185,w1,w2,w27,w110,w36,w145],[w0,w2,w27,w79,w36,w145,w182],[w0,w2,w79,w203,w36,w145,w157],[w0,w55,w2,w27,w79,w36,w145,w157],[w83,w0,w2,w27,w79,w36,w145,w157],[w156,w0,w2,w27,w79,w36,w157]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 268) (nx := stop_x_6) (decHints stop_P 2171 [0x46648b8bcb0d0dcb,0x6c5b05b5b08bbbb8,0xf41f95f6c5b6c0e0,0x6c8b6c8b6c3d6c49,0x7cac8baceceb3ddd,0xb64faccc8bac0e8b,0xac8bbc3d8b8bd2f8,0xbfb2b8b8ba08b0ec,0x8ba4f8bac8bacfb2,0xaa074f3d3dc1f1e,0xc7c05b702bfbfb2b,0x14f8b7c8b7c1eac7,0xfac7c7c84fc5fac,0xf7c37f7c7cf0eacb,0x64fade3f04f63fc1,0xad0ead5f08b8bc5f,0x77acf02bfbfb2b00,0xfccb5f3d3d00ad5b,0xd8ba9f8b3dadcca2,0x8b260df2ead9d9d3,0xebeb06f8b8b7cc3f,0xc8b3d8b8ba9f8b3d,0xba08b08b0ebeb8bb,0x2bfb2b8b2b8b8ba8,0x4f8bec8beb1c8bfb,0xad8b7c8b16f0e8b3,0xc8b2bfbfb2b08ba0,0x84f8b65f0e8bc2fe,0x8bbc8b3d8b8beccc,0x9f7c8bec8b8becec,0xb2b0aa08b8b7c3db,0x5b5beb700eb2bfbf,0x49f41f93f3dad3d0,0xd8b3deb3da3f3deb,0x41f3debebdd3d8b3,0x3b3b33536c6cebeb,0x91e29c3d333b3b55,0x24b223d3d26b6b3d,0x92e23c3c2eb2ab6b,0xfccbcb22ebeb3c9c,0x2c81e2c4d2c4d26f,0xc40f2c0e84d882c8,0xcbcbfcac2ecb47f2,0x40f40f57f2c40f2c,0xdbdb5db35355fcfc,0xb43b43b43443db55,0xd2233b3b33b5db5d,0x553b43b450edb9c3,0xb35355960df26f22,0x9c3d5db5db43443d,0xcf2c8d2c8d2c0d55,0x52c52c33552c2e5b,0xc0d40f40ffc40f0e,0xe2c0d0e5db3b3b2,0xc6c55eb2c3d2c1e5,0xcdbdb0e2c0deb3df,0x42c22c42c43e22c2,0x3beb2c22522c442c,0x3d5ec2500445543b,0xe253d0e540f40f3d,0x52c2cdbdb0e2c0d4,0xe2c42c4ec6c1e9b5,0xec2cebec3c442c40,0x2c55eb77443b3b55,0xb0e5a60df47febeb,0xdebececeb9b9b55e,0xc06c52c757f47cb0,0xd3debfc6c252cece,0xf6b3d3d2240f40f3,0x3d3db4f2eb3d6b40,0xcec2206b003d03d0,0x40f240f3d2eb2e2e,0x40f40febeb23eeb2,0xbeb3c40f3c9c9c22,0xb3e203c00eb0eb0e,0x30c3b60b3b3b50b3,0xdb4bab62e0b2c0d3,0x3b43b0b3b52c0ddb,0xb40b40e0b0e3b40c,0xb3b223b4bab50b50,0x22c0d2cdb0c3b223,0xb1c1d1c1d2e20b1e,0xb22eb4b24b0e2ebe,0xb04b4c22eb4b0e24,0xb4b7b4b4c92290a4,0xb3b9b0b3b9b4c4be,0xb2c0d3cdb0c3b113,0xcdb223cab10b12e0,0x220b0e22c0d0c222,0xb993cab90cbbbb0c,0xe1997b11466490b0,0xec8b8becec6d6d90,0xb7b17b0b0bab7bec,0xbb0cebeb557b1e1a,0xb5153b53b5ebbb0c,0x4b3e164645121b21,0x2c0d2c2c994b0e19,0x23b3b3443432c32c,0xeeb1e28c8c22442,0xf0f9b22a0a04b4b2,0xe2ebeb1c1d1c1d22,0xeb67f0e2ebeb2eb0,0xfebeb7b7bc9f0aa0,0x32d32d2c0d2c2cb3,0xc449b9b3b3b34434,0xc6cdbdbeb3d118c8,0xb6c0bdb0b3b0b3b6,0x1ab0b443b43b3b4d,0xb0cbb0cdbdb4bab1,0x60b1b0e0bdb2c0db,0xab1b111b97b0b91b,0x3b113b3b0b0b3b4b,0xdb6c6cdbdb0b0b3b,0x10b10b7b0bdb6c0b,0xdb0b0cbbbb0c4bab,0xb91b1b940b640b0b,0xddbdb1b0b0e90b1,0x3f4c4c4bab0b0b2c,0xe4cb4f6b6b22d9f6,0xb7babab4c4c2d2d0,0x67f270dfab0e1ab7,0x1122abab24c270df,0x3d3d0e4cab4b4b12,0xb1ab7b7b3d3dab6b,0x5b4c4c4b4bebab1a,0x14c1ccf85ffb5bfb,0xab4c4c21214c4c6b,0xabab91b1b90aa0ab,0xb4c370dfc9f370df,0xabab6bab5bfbfb5,0xe4cab91b1b90aba,0x4beb0eab4b4b3d3d,0xdcf2f0fecababa4b,0xb7b94db3b3fa040f,0xf2a9c06b6b3de9fd,0x3be61e30e65c66e9,0x3c5e69e35e51e61e,0x30e65c66a3c7ba7b,0xe51e61e31e17e61e,0x7ca6e11e69e31e11,0xe3670dffcfd08d8d,0x1e26b7c6bac6b920,0xb7b6b9229c6b9c6b,0xe26b2f9f73f226b7,0x7b9b6b9cd3f6b6b1,0xb7b336632233227b,0xe7b667b22cccc227,0x27b8c8c7bcccc220,0x37b37b8c8c7b995e,0x7bcc7b8c8c7b007b,0xb1b31b1b0e7b1b7b,0xc6b7cac6b5e21b31,0xcac121df7ca1fac7,0x2ac7b7b7cac7b7b7,0x29229c6b9c6b00fe,0x1af6b7b7b0af6b92,0x7b7bcccc07b7b0cc,0xbb0c1b0e7b1b7bcc,0xb1b33b3cab3b0cbb,0x9313993c11466431,0x3c13c3c1ecec6d6d,0xcbb0cecec553c2e1,0xd9390e3595955bb0,0x197b1e13364647b5,0x7f07b97b03997b0e,0xf29c09cc70df6b07,0x1e24b1d1c1c1d77,0x26b7b7b6b0e206ba,0x9c224b2e70df83f2,0xb6b9cd3f6b6b226b,0x3fd3fa09c0a9ca09,0x1c1d70f9b229c9cd,0x36f0aa00e2eb1d1c,0x2d3fd3f22ecf7b7b,0x4afd3f3af2af22eb,0x3bdb0b3b0cbbbb0c,0xb7b91b331b3b443b,0xfdfddbdb1b111b97,0xdbdb0b0b9c6bdbdb,0xfdfddbdb118cdb44,0xbb0cdbdb9c6b3b3b,0x3bdb3bfcfb1fbb0c,0x46643b113bdbdb0b,0xbdb0e9db1b91b1b9,0xcb21df080dfdbdb1,0xb3b3bdbdb9c6b6b9,0xbdb117b7b0b0bdbd,0xb5b9c6bc21df95fd,0xba06b6b4c6b5bfbf,0xb6b996b0e1b6b906,0xf6b6b5afc1f4c4c6,0xb4c4c3c3c36f280d,0x6b1c4f27ffb5bfb5,0xa6b021124c6bab1,0xe6b91b1b6b1b996b,0x9c6b87fecf080df3,0xf7b6b20e124c6b6b,0xc4c6b0e16b6b7b0a,0xc6b6b26b26af04f4,0xc3c2af380df1e6b4,0xbabab1e6b226b6b3,0x4c4c116b7b1af7b6,0x3af480df131df93f,0x270f6baec6b6b9c,0xcfc4af231df0cc6b,0x46f2ca7fdc97f2cd,0xcb2c8dc8fcdc2ecb,0xb88fb8fb2cfbdccb,0xf2cdc20f882cdcf,0x686868cb0e8cbcb2,0x2e8fc26f2b8631df,0x2b68864ddcdc2b2b,0xdcb84d8cb2b2bdc6,0xb680e6fc0e4d2c84,0x1c880df64d84d0ec,0xe6fb8b8bfb1c4da,0xaa664d56f4da664d,0xdf8cbcb866cb88cb,0xb1caa1ca80df6831,0xca6fc2c2cfb8b8bf,0x6fb7faa1e6fc97ff,0x7f56fcb2cdcaa666,0x8b6c7f8bfb5be5fb,0xdcd7f668b86cb2c6,0x88cb5bed66f4da7f,0xcbcb84d8be7f8bcb,0xf661c8ba1c5b6dc8,0x8bdc6dc8b6dcfc57,0xf0e2c0ddc8b3e6dc,0x26c2cecb80dfec20,0x2c40e2c22c42c41e,0xcdcfc229b0e22c44,0xbdbdb57cc9c77fcf,0xbfcfc72244fc73b3,0x579c20f720f9bfc9,0xc9b75773b10fcb0d,0x7ec3b7cb0d3c2c5f,0x74b2cd4ffc97f49b,0x553b5ecf7f0e5757,0x4f575dca7f773b3b,0x9b7ec79b79b559bd,0xecec1b1b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w188,w0,w2,w27,w79,w36,w145],[w185,w0,w2,w27,w79,w36,w157],[w0,w2,w27,w79,w36,w157,w134],[w178,w0,w2,w27,w79,w36,w145],[w0,w1,w2,w27,w79,w36,w145,w244],[w0,w1,w55,w27,w79,w36,w145,w172],[w0,w1,w2,w27,w36,w194,w145],[w0,w1,w55,w27,w36,w46,w145],[w0,w1,w55,w27,w36,w145,w172],[w0,w1,w55,w2,w27,w36,w134],[w219,w0,w1,w55,w2,w27,w36],[w0,w1,w2,w27,w79,w36,w145,w245],[w246,w0,w1,w2,w27,w79,w36,w145],[w83,w0,w1,w27,w79,w36,w145,w172],[w156,w83,w0,w1,w27,w79,w36,w145],[w185,w83,w0,w1,w2,w27,w36,w145],[w83,w247,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w248,w145],[w195,w0,w1,w2,w27,w36,w145],[w83,w0,w1,w27,w36,w46,w145],[w39,w83,w0,w1,w27,w36,w145],[w83,w0,w1,w27,w36,w145,w172],[w156,w83,w0,w1,w27,w36,w145],[w83,w0,w1,w2,w27,w36,w145,w134],[w83,w0,w1,w2,w27,w36,w134],[w219,w83,w0,w1,w2,w27,w36],[w112,w0,w1,w2,w27,w46,w145],[w0,w1,w2,w27,w196,w36,w46,w145],[w0,w1,w2,w27,w196,w36,w145],[w0,w1,w2,w27,w79,w46,w145,w134],[w0,w1,w2,w27,w79,w46,w134],[w0,w1,w2,w27,w79,w36,w145,w149],[w170,w0,w1,w2,w27,w79,w36,w145],[w0,w44,w2,w27,w79,w36,w145],[w0,w1,w2,w27,w249,w36,w145],[w0,w1,w2,w27,w79,w36,w145,w171],[w185,w0,w1,w2,w27,w79,w36,w172],[w0,w1,w2,w27,w191,w79,w36,w145],[w0,w1,w2,w27,w191,w36,w145],[w0,w1,w2,w27,w79,w36,w172,w134],[w146,w0,w1,w2,w27,w79,w36,w145],[w0,w181,w2,w27,w79,w36,w145],[w0,w1,w2,w27,w192,w79,w36,w145],[w0,w1,w2,w27,w192,w36,w145],[w0,w1,w2,w27,w79,w36,w147,w145],[w156,w0,w1,w2,w27,w79,w36,w134],[w250,w0,w1,w2,w27,w36,w145],[w112,w0,w1,w2,w27,w145,w134],[w112,w0,w1,w2,w27,w134],[w251,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w193,w27,w79,w36,w145],[w0,w1,w2,w193,w27,w36,w145],[w0,w1,w2,w27,w36,w252,w145],[w144,w0,w1,w2,w27,w79,w36,w145],[w0,w1,w2,w27,w160,w36,w145,w134],[w0,w1,w2,w27,w160,w36,w145],[w0,w2,w27,w79,w36,w134,w182],[w0,w1,w129,w2,w27,w79,w36,w134],[w0,w1,w2,w27,w79,w36,w134,w149],[w173,w0,w1,w2,w27,w79,w36,w134],[w144,w0,w1,w2,w27,w79,w36,w134],[w0,w1,w2,w27,w160,w36,w134],[w187,w0,w1,w2,w27,w45,w145],[w253,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w203,w36,w145,w182],[w0,w1,w2,w27,w36,w254,w145],[w255,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w256,w145],[w208,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w203,w36,w157,w134],[w178,w96,w0,w1,w2,w27,w36,w145],[w0,w1,w177,w27,w36,w46,w145],[w188,w0,w1,w27,w36,w46,w145],[w0,w1,w2,w27,w46,w157,w134],[w39,w188,w0,w1,w27,w36,w145],[w0,w1,w2,w27,w36,w147,w157],[w156,w178,w0,w1,w2,w27,w36],[w0,w1,w2,w27,w36,w200,w145],[w0,w1,w177,w2,w27,w36,w53,w145],[w0,w1,w177,w2,w27,w36,w134]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 268) (nx := stop_x_6) (decHints stop_P 2154 [0xd94f9b49b49b2c9b,0xf6c6c9b0e3b9b9b3,0xb3d6cdbdbc80df46,0x8f9b3d6c0e9b59b9,0xcec7755dc0d9b3d0,0x2c7fcdc2c773b3be,0x2c779b7fc79b708f,0x2cc720fdc20f77ec,0x9b070272e2553dec,0xf1b01b1b0cc2ec7,0xb72e4f9b0e20eec2,0x449b9b49b6c23b23,0xfecec3b23b229b00,0x1e2ec9b9c9c20f20,0xbc8b22e4f9b2ec9b,0xf56f1b113c13c3b7,0xaa55666b3c0b2c10,0x3a03b03bbb0cbb0c,0xf7b7b3324249391e,0x33551b111b7b7b76,0x32235532335c5caa,0xaf6ba3366a39390e,0xf94f33556b6ba6b7,0x31b0e355335c5c10,0x33c6b3c6b663c31b,0x6b5b1c6bfb5bbda3,0xb206b02aa6bafb5b,0x6b0e26b02e6b4c06,0xb996b7b76f7b6b90,0x7afa0e6ba6b6b116,0x1b3c3c6b6baa1e6b,0xb5bbda6b1e3c1b3c,0x3cafb5b3c5bfb3cf,0xd80df03c203c02aa,0x7b903c0e23c02e3c,0xc8b3ca3c3ca3c93c,0xb31514b9b473becb,0xf73bc8b3c43b87d1,0x441df4b2c980dfb7,0x80df66f30e62c60b,0xc50b65c1b371d4fc,0xb0c60b441df7165,0x5c0b7d0e0b7d0bdb,0xfb0b8b0b1c0bab0b,0xbdb0b665c0bdb5c,0xbda4bab4b0bab0b6,0x3b03bbb0cbb0caa,0xbab0b90b90b0baab,0x11b7b7b0b0b24247,0xc0c0b0ebb0b0c1b1,0x3b0b40b0b3b443b0,0xb1b111b7b0b40b0e,0xf4b7b6c0b6c6cdbd,0xb922320b0b4b4b18,0xcdbdb990b0b990b0,0x60b0bdb0b5c0b6c6,0x4b4b86f4bab0b50b,0xb66555c5cab54b0b,0x992233abab5ab0b0,0xb1b0b0bababaa55,0xdb1b1b0b0b1b1b0b,0xbdb0b5c0b6c6cdb,0xc4b50b5ab0b4bab6,0x4b0b0b54b66555c5,0xaf55ebeb551b1b4b,0x1b111b4b95bfb4b8,0x8afab4b841df110b,0xbfb1cfbab5b4b50b,0x220abab20025b5ba,0xb918f7b4b7b994b0,0xeaabbda941df11a,0x6fab4baabc70dfab,0xbaaba41dfab4bab8,0xbab1e4b1b4b1b4b4,0x25b5b4b0efb4b5,0xa94b7b902204b4b2,0x4ba4b9c4b0ea4bbd,0x630237b7b32b7bab,0x25c5c00227b7b336,0x6c1d1c0e7b4e01e,0xda9af63993db6c6c,0xcbd0cbbabb0caab,0xb4e80df43b6c6cbb,0x9393dbaadbaa46c3,0x1b111b93393b43b4,0x1d60faad41dfaafa,0xb4baaf04b6ba2cc2,0x22777b28f4b8c8c4,0x1d2b1d60fa1c1d00,0xeb0e02000e2eb21c,0xb7afa6b00a0a2cc2,0x8f96f0086fa4b6b4,0x1df9afaa0a1e0203,0x151dfa18f4ba4bd4,0x2c7d8bc8b77a7b7b,0xf14b7bab640b6b3b,0x4b1613b2c611251d,0xd7b5d4b6becbc8b,0x4345453b23b20e2c,0x22c3530e52c22434,0xcbbabbb0caa555e,0xb5ab43b43bbb0cab,0x3b43b4550b90b95a,0xabab1b111b90b7b9,0x3c13cab33b2cbc8b,0xdf6b2cdc8b61b611,0xb410fc7f87d61441,0x10f94f10f290df13,0xbb0c3c0cbb3cbb0c,0xc43c3b43c43b3c3c,0xd3b43b41b31b31e3,0xf1b331b93c7b96d6,0xb6b2ec5b8b3c351d,0xfa11351df8cab75a,0xc463b2c048f1451d,0xab3c10f9cf0ab663,0x3b3b0e2c0d48f13c,0xe52c52c434434545,0x116deb9b9b2c3530,0xc80dfd7f87debbaf,0xebeb5533b4f7f43b,0xbb0c4b0cbb4bbb0c,0xb0b1b554b543b43b,0x4b7b93b43b4550b1,0x40df4b58f1b111b9,0xd644b3ec3b2ce2f6,0xbaf068f64b65d7b5,0x8b0068f58f1a10a2,0xc8c5d78af6bec5b,0xb0b3b003b0cbbbb,0x1b111b90b7b94224,0xb60bdb0b0e60b65c,0xb2b7b4bab4b0b7b0,0xe7b1b1b7b90294b4,0xb00221b1b661b1b0,0x8c8c7b3e25c5c1e2,0x7b4e0951df7b7b,0xaa7b1e00e2ba2b2b,0x7b90e02090a18f7b,0x1e2b3e21b0e7b1b,0x1e21e01e21e2b3e,0xe0b51df7b7bcaf1e,0x3b773b0cbbbb0ca2,0x1b90b7b940b9b411,0xdb0b0e60b65c1b11,0xfe7f4b0e1ab0b60b,0x30b70b6b2c3ba60d,0x6cbb0cbb0cdbdb1b,0xb1b1e1db3b0b3b6c,0x1b111b97b0b91b60,0xbb0cbb0caabda4b1,0x30b37b103b03b7b1,0xe17b121b21b7b10b,0x43b2c997b0e197b3,0x6cdd41f06b0b60b6,0xc05bfb14b951dfab,0x17f61b991b1b91ee,0xbd0cbbabb0caabda,0xb4190df43baabb0c,0xfecec390dfaa4ec3,0x51dfa28f0b30b317,0xb1b9aa3b43b417f4,0xcecaa1ba0e9a1b91,0xecdaf2ccec0e20fe,0xc0ecec2ec2e23dec,0xc00eec20fcc2ec0e,0x22e4fec2ec2ec00e,0xafb4f2d51df9de3f,0xf07e51df6ba6b0ad,0xc8bcaf9d11ff4f96,0xdf4fab6b2ecac2bb,0x161df1eaf7baba06,0xf1a10a278f48fa11,0xf6becbc8b68f361d,0xa02faf7b5d6da41d,0xddd41f706bab6bab,0x8fb51dfab59f38f3,0x5b1cafb5baabda18,0x190df01aafb5bbd,0xfecec390dfaa0ec1,0x51dfab6bab6b390d,0x92ea212188feafa1,0x7f0ea91b1b17f1b9,0x3b60b3b3b7b7b3b1,0xb1e05c5c002bfc3b,0xcbbbb0c7b7b000b0,0xb7b43343443ab7b0,0xc2c0d2c2c1b111b7,0x19b7b220f7b7bfc2,0xc2c0d550b11661df,0x247b1e52cbb0cbb0,0x11b7b7b55640b424,0x3ab3c0cbbbb0c1b1,0x31b7b3c466431b1b,0xb3c3c2c0d2c2c1b3,0xb0cbb0c2c0d553c7,0x46421b21b4b552cb,0xb0c1b111b4b7b556,0x4113b0bdb3b0cbbb,0xb1e11b90b9b940b6,0xcdb0b6c6cdbdb1b0,0xf4b1e10b7b0bdb6,0x10bf9b119b8c29c2,0x56b27b039b5d309c,0x5d3993a5523cccc5,0x2118c8c98f8c8c33,0x9911990b0b90b6c3,0xbdb0e6cdbdb0b0b,0x4b4ba8f4bab0b5db,0x1c1dcccc2210b10b,0xc8c24b22cc221c1d,0x8c4b98f8c6b226b9,0x778c58c5a8f8c4b,0x9b4b8c4b9b8ca08c,0xb592291b51b1b59b,0xb6b3315150b0b55a,0x5abab50e3d1e599a,0x1b55153b3b50eec5,0x214b117b1e15111b,0xb1b17b9b121220e1,0xb0eec9b9b110b0b1,0xbbb0cbb0ccccc2e9,0x390e39b3b9b3b9b9,0x9ba6f9b7b3364649,0x9b9b03631b111b9b,0xb61dfa5ffb5bfb5b,0x9ba0119b9b1b21b2,0x1999b9ba6f7b9b90,0xf116b8c98f8c6b1e,0x19b94f94]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w1,w2,w27,w36,w257,w145],[w188,w0,w1,w2,w27,w36,w134],[w0,w1,w2,w258,w27,w36,w145],[w178,w0,w1,w2,w27,w134],[w0,w1,w2,w201,w27,w36,w145],[w2,w67,w259,w27,w36,w145],[w0,w2,w67,w203,w36,w145],[w260,w0,w1,w2,w203,w36,w145],[w260,w0,w1,w2,w36,w145],[w231,w0,w1,w2,w27,w36,w145,w134],[w231,w0,w1,w2,w27,w36,w134],[w219,w231,w0,w1,w2,w27,w36],[w39,w0,w1,w27,w203,w46,w145],[w187,w0,w1,w2,w27,w46,w145],[w0,w1,w2,w27,w203,w46,w134],[w0,w1,w27,w203,w46,w145,w134],[w0,w1,w27,w203,w46,w134],[w156,w0,w1,w2,w27,w203,w36,w134],[w187,w0,w1,w2,w27,w145,w134],[w187,w0,w1,w2,w27,w134],[w0,w1,w261,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w262,w145],[w162,w0,w1,w2,w27,w203,w36,w145],[w0,w1,w2,w27,w163,w36,w145,w134],[w0,w1,w2,w27,w163,w36,w145],[w0,w1,w2,w27,w203,w36,w134,w182],[w162,w0,w1,w2,w27,w203,w36,w134],[w0,w1,w129,w2,w27,w203,w36,w134],[w173,w0,w1,w2,w27,w203,w36,w134],[w0,w1,w2,w27,w163,w36,w134],[w0,w1,w263,w2,w27,w36,w134],[w219,w0,w1,w263,w2,w27,w36],[w0,w1,w2,w27,w264,w145,w134],[w0,w1,w2,w27,w264,w134],[w265,w0,w1,w2,w27,w36,w145],[w266,w0,w1,w2,w27,w36,w145],[w96,w0,w1,w2,w27,w46,w134],[w96,w179,w0,w1,w27,w36,w46,w145],[w96,w0,w1,w27,w46,w145,w134],[w96,w0,w1,w27,w46,w134],[w0,w1,w2,w27,w205,w36,w145],[w0,w1,w2,w27,w205,w36,w134],[w1,w232,w267,w2,w27,w36,w145],[w0,w1,w2,w27,w46,w224,w134],[w131,w179,w1,w2,w27,w36,w46,w145],[w43,w179,w0,w1,w2,w27,w36,w145],[w179,w0,w1,w2,w27,w46,w134],[w179,w0,w1,w2,w27,w36,w145,w268],[w0,w1,w2,w27,w46,w145,w171],[w0,w1,w2,w27,w46,w172,w134],[w146,w0,w1,w2,w27,w46,w145],[w156,w0,w1,w2,w27,w46,w134],[w0,w1,w2,w27,w46,w269,w134],[w131,w43,w1,w2,w36,w46,w145],[w43,w0,w1,w2,w27,w46,w134],[w0,w1,w2,w27,w46,w268,w134],[w0,w1,w129,w27,w46,w145,w134],[w144,w0,w1,w27,w46,w145,w134],[w0,w1,w2,w27,w46,w134,w149],[w170,w0,w1,w2,w27,w46,w134],[w0,w1,w2,w27,w46,w134,w182],[w162,w0,w1,w2,w27,w46,w134],[w0,w1,w129,w2,w27,w46,w134],[w0,w1,w129,w27,w46,w134],[w173,w0,w1,w2,w27,w46,w134],[w144,w0,w1,w2,w27,w46,w134],[w144,w0,w1,w27,w46,w134],[w0,w1,w2,w27,w46,w134,w270],[w165,w0,w1,w2,w27,w46,w134],[w0,w1,w2,w27,w151,w46,w134],[w207,w0,w1,w2,w36,w46,w145],[w152,w0,w1,w2,w27,w36,w145],[w207,w0,w1,w2,w36,w145],[w0,w1,w271,w2,w27,w36,w145],[w272,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w273,w145],[w180,w0,w1,w2,w27,w36,w53,w145],[w180,w0,w1,w2,w27,w36,w134],[w0,w1,w2,w27,w36,w147,w172],[w156,w146,w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 268) (nx := stop_x_6) (decHints stop_P 2663 [0xbb0cbb0c3d3d9b9b,0xb0b9b3b9b3b9b3d,0x64647babab9b1919,0xb0e17b1b9b7b0b0b,0x1b1b25bfbfb5b1b9,0x9b7b99b09b6b0112,0xd3d9b9b19b2e190e,0xa8fab4b9b3d9b9b3,0xb19bebab0e154bab,0xb9b66bb0cbb0c9b9,0x60e0b0e9b3b0b3b0,0x1b111b97b0b94114,0x1df9b9b1e22e9bab,0xe19100e9b01e9bc6,0xbbc8bbc8b6b3e290,0x1e18b2d0dfbca4f8,0x9c6b3e10e2e4f3e2,0xcbb0c9b9b5e19c6b,0xb6c9b90b96c6cbb0,0xb0b9b9b0b7b0e0b9,0xb1990b9119460b40,0x9b9bc61df9bab910,0x54e85e50e85885e5,0x5e81edc1e2b3e85e,0x1e3ce85881e33e2b,0x1e71e01e55e30e4,0x85c3e4553e01e71e,0x1e71e04450b0b52e,0xe71e01e41e51e800,0x1e35e81e30e85881,0x111b3e05e31e71e0,0xfbfb5b9cdb112c1b,0x906ba02002abab5b,0xbdab6f111bf97b7b,0xb9c1ea9caaababaa,0xfbfb5ba9c5d1b5d1,0x903ca020024b4b5b,0xaa4b4baabda97b7b,0x32205005534b0303,0xc90099000e90b03,0xdb5c0b002bdb4b4b,0xa4b0b0b4e0db0b0b,0x9c1c1d1c1d002e2b,0x9c24b20a9c4b4b,0x4bcc4b05f2e0a04b,0xf91e09904b1e04b0,0xb002ba774b7b4b2b,0x4b9c9c4b220a1e2,0x4b90992e04b0e04b,0x2b0034e4bc6fcc2e,0x9e2b3e00e2ba2b,0x4b9ca24b4b2a0e0a,0xa00b8f9ccc9c9c4b,0xdfa91e0993e0a4e0,0xbcc4bcca4ba4b371,0x99008c5d4b004b74,0xb1b1b0e7b1b1b7b,0x5c1e2b002ba1b1b6,0x71df7b7b8c8c7b5c,0x5e00b0b7b8cab7b4,0x94e0ab7bab7b1e2b,0x2b1b0e7b1b7b90e0,0x8f1e2b3e04e2ba2b,0x7bc8f1e077fababc,0xb7b7b3bf1e0d8f7b,0xbb0cbb0c2d2d1e0a,0xb1b0b0b1b1e12c0d,0xb113b97b4b91b661,0xb0cbb0caabda4b13,0xb4b15d3b4b3b4b1b,0xb161b61b4b101b01,0x2c994b0e194b3e14,0x19b471df202d0b0b,0xdf0b1b991b1b9cc,0xabb0cbb0caabda6a,0xf0bf2c3b2c3bad0e,0xfa4b43436b6b6a0d,0x9aa3434abab4bac6,0xa1bab0e9a1b91b1b,0x1df14bf7b2cc20fa,0xdabab1bf9cab1187,0x7ec1e8fd8f2b8f2,0xcc4bad3bf9dab05f,0xb5bfb5baabda7b5d,0x1bf2a71df2ad0eaf,0xbf01016b6be8f4bf,0x1a1ababaa371dfa2,0x1b6a0df1b992ea6b,0xbda6a0dfaabab91b,0xaa1e6baafb5bfb5b,0xc97b7b90aab00220,0xa3d0eaeb3da3d114,0xdaaeb5d1b5d1beba,0xa1e3caafb5bfb5bb,0x97b7b90a4b00220a,0x8c7b1e2b002ba9ca,0x7b8c8c7b99557b8c,0xe7b1b7b7b4e09933,0xb001b31b1b31b1b0,0xb5e2b3e04e2ba2b2,0xa7b7ba1e06bebeb6,0xb90093e04c7b7b4c,0xa3e0900906b7b7b6,0xbbbb0c1b0e7b1b7b,0x1b661b31b1b3110c,0x53b50e313b93c7b9,0x3c1150e10e52c0d5,0x3b3c5d3b0cbbbb0c,0x3c111b661b31b1b3,0x3c13caabda931399,0xd1c1c1d3c1e13c11,0x6b1e04b0026beb21,0xb6b002e2ba6b7b7b,0xe6b1e0a04b06bebe,0x225bf230776b0e01,0x2b002ba3e6b0e04b,0xb6b4e0eb6b6beb1e,0xb1e2b0033eb6b6be,0xba6b1e0a02a6ba26,0xe2ba2b2bc71df0e6,0xbeb4c1e05e2b3e00,0xa8e04c6b6b4c5bfe,0xc6c6cbdaeb6b6bcc,0xb2c3b6b3bbb0cbb0,0x4640e6b6c14146be,0x6b1b91b1b96c6b0b,0xbaabdaa6b1b6b0e9,0xb4c3d26b2fb5bfb5,0xe6bc71dfa6b10106,0x996ba6baaab16b11,0x6ba6b6b91b1b6b1b,0xcdc2b2b88dbdb2e8,0x1e87d5c5c7d0c88d,0xfbdcdcfb1c2b2b1c,0x1c1debeb222b2b88,0x4b24b1e2eb221c1d,0x4beb4b7b2e2eb4b,0x7b4b7b4b7b22a04b,0xe0f6c2c6ccb7c04b,0xc43b068a0df8a0df,0x1c1c1dd71df06022,0xaa00e20e90e24b1d,0x9f229c7b7b6bf220,0x224b1e24b2e71df9,0xf9c081df225bf9c,0xb55711709c7bf9ce,0xc99334b334b53ebe,0xdebeb9c9c33994b3,0xc24b24b6b1c1d1c1,0x74b38c31e4b6b4b9,0x1b4b94b1b9a04b07,0x34b9931b31b1b31b,0xc0c911993c0b997b,0xb3c6c6cdbdb33c33,0xc1d10b12e0b3c0b0,0x4b4b28c4b21d1c1,0xb4b930f4b4b08c4b,0x4b4b6bebeb9c9c97,0x1b1b774b8c4b4b6b,0xb9c1c1d1c1d002ba,0xe04b7b4e09c24b24,0xb7b4b7b0e04b04b0,0xb62b69f1c2b4b7b4,0xc6cca0df41e02b62,0xc1e06c0069f6c6cf,0xceb6ceb0069feb06,0xe02aeb21d1c1c1d6,0x7b7ba1e04b099090,0xf381df02b002baeb,0xc1e0a04b0aebda0d,0xbaebcca0e04b0ebc,0x2eb6b1c1d1c1d002,0x4b8c4b6b1e0eb28c,0x778c8c04b0e08c8c,0x90091b1b774b8c4b,0x7b8c8c7bcccc4c4c,0xb5d6ba7b8c8c7b22,0xc7b4b4b7b8c8c7b7,0xb7b332e7beb7b8c8,0xc7b2e4b994b6b227,0xb4b8c8c4bebeb9c9,0xe4b8c8c4b4b8c8c4,0xd4b1debeb9c9c7b5,0x4b6b60f4b1c1d1c1,0x7b0e4b6b4b9c24b2,0xb04b04beb50f1e4b,0x4bcd7b4b8bf4ba04,0x1d1c1c1d4b7b1b1e,0xc4b04b994b28c4b2,0x9c9c97b4b94b4b08,0x4b4b6b4b4b6bebeb,0xcc224b7b4beb4b7b,0xe2cc221c1d1c1dcc,0x7b6b226bcc7b27b1,0xb7b4b581df7b6b0e,0xba07b07becf8f7b4,0x6f7b7b9b7b9bf7b7,0xc1d229b9b4b7b4ba,0xdf4b6d6b27b1d1c1,0xaa0abf6b6d4b781,0xf14f1e24c4b4b6bf,0x4cb8f227b0e2981d,0xcbbfb0fb0f1e4c22,0x1c1d4c4c9b4c15f4,0xf6b9db81df6b1c1d,0xc6b6b24c2c81dfb5,0xba07b7b4c6b6b4c4,0x6b4b4b21f21f6b06,0xb7b4b9d6bcc6b05f,0x4b6badadd6f6b4b7,0x9d62fe81df4c3c3c,0x9d091df6b4cf81df,0x191df9da2fadcc6b,0xb9d291df7b7b9dcc,0x6b24c4c26bcbf7b7,0xf7b7b4ccc4c96fcc,0x6f6b4c7b7b4c081d,0xf691dfdbfcca6bae,0x7b7bcc50fd6f6b21,0x1d1e7bcc7b7bcccc,0x6b7b27b4c21d1c1c,0x4b1b7b7b07ba030f,0x7b6d6bcccc4c4c4b,0x4b4b7b7b5d6bcc4c,0xc3c4b7b7bec09f7b,0xb24b6b21d1c1c1d3,0xe4b994b04b6b04b4,0xb4b6b9c9c6b4b1b0,0xb6b4b4b6bebeb6b4,0x4bd6f6b1e4b6b4b6,0xf6b4b4beb09f7b4b,0xb24b6b4b6b0e4bf2,0x6ba4ba6b4b26b4b6,0x30fd6f6b90e4b94b,0x91dfdd22f891df9c,0x1dfdda3f49feb9c9,0xdb91df4b4bddeba9,0xc38f9cc91df7b7bd,0xb7b9c9c4b4b9ceb9,0xb7bebeb4b4beb4c7,0xb09f7b4bebf7bcc7,0x6b1c1d1c1d002ba4,0xb7b7b1e04c27b26d,0x7b4b7b4be91df7b6,0xb777b07b2e0f91df,0xc1d00774b7b4b777,0x4ba6ba2acc21d1c1,0xbcd4baa07b6ba4ba,0x2ba000a1dfcca4,0xa45f45f1a1df02b,0xa1e0cccc00a06b0e,0xc2a1df33f77007b0,0xbfb5b1c1d1c1dccc,0x6bf27b211f11ffb5,0xccbbf7b7bf9b7b9b,0xd97b97b30f7b6bcc,0xb0ebf7b4b4b7b7b9,0xe4b7b7bcc77b7a07,0xe6c1b1b4b7bcd7b0,0xb6dbdb6c0b0b60b0,0xb0b0bdb0bdb5c0b0,0xb7b0b7b1e0b7b0bd,0xcdb0b110e4b8bf4,0x3b110cbbbbdbbb0c,0x93c7b946643b0b0b,0xb2c0ddbdb3b113b,0xe69c11db117b7b0b,0x65c661e12e60b0b8,0xbdb1e12e60b0b1e,0xb1e1ab7b7babdb0b,0xc2d2da6e10b7b0ba,0xd2c112c0dbb0cbb0,0x55946641b221b112,0xbbbb0c4b13b113b9,0xb9466431b1b3110c,0x2c0d553b333b93c7,0xcccccdbdb3c11511,0xbbb7bbb0cbb0c7b0,0xb0b3b0b3b1919db7,0x7b64647b47b6ddb7,0x3b113b7b7b3c3c6,0x1b2115bfbfb5b066,0xe197b7b90a2d021b,0xbab3a1df24f2d2d1,0x70df6d115159c9ca,0x1b3351ebeb5519bf,0x1bfbf17b1133131b,0xc193c1b1b191b4b1,0xb1b3cab11fbf7b13,0xb0becec6d6d111]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w1,w129,w27,w36,w172],[w146,w0,w1,w2,w27,w134],[w0,w1,w274,w2,w27,w36,w145],[w173,w146,w0,w1,w2,w27,w36],[w0,w1,w181,w2,w27,w36,w53,w145],[w0,w1,w181,w2,w27,w36,w134],[w275,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w147,w134],[w0,w1,w2,w27,w36,w147,w149],[w156,w162,w0,w1,w2,w27,w36],[w156,w144,w0,w1,w2,w27,w36],[w215,w0,w1,w2,w27,w36,w145],[w276,w0,w1,w2,w27,w36,w145],[w277,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w216,w27,w134],[w137,w0,w1,w2,w27,w134,w182],[w137,w162,w0,w1,w2,w27,w134],[w137,w0,w1,w129,w2,w27,w134],[w137,w0,w1,w2,w27,w134,w149],[w173,w137,w0,w1,w2,w27,w134],[w137,w144,w0,w1,w2,w27,w134],[w137,w165,w0,w1,w2,w134],[w1,w236,w278,w2,w27,w36,w145],[w279,w0,w1,w2,w27,w36,w145],[w280,w0,w1,w2,w27,w36,w145],[w131,w162,w1,w2,w27,w36,w145,w134],[w165,w162,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w209,w27,w36,w145],[w131,w1,w129,w2,w27,w36,w145,w134],[w165,w0,w1,w129,w2,w27,w36,w145],[w131,w144,w1,w2,w27,w36,w145,w134],[w165,w144,w0,w1,w2,w27,w36,w145],[w0,w1,w140,w2,w27,w36,w145],[w131,w165,w1,w2,w36,w145,w134],[w0,w1,w2,w281,w27,w36,w145],[w131,w1,w2,w27,w36,w134,w182],[w0,w1,w129,w2,w27,w36,w182],[w0,w1,w183,w2,w27,w36,w134],[w208,w0,w1,w2,w27,w36,w134],[w0,w1,w2,w209,w27,w36,w134],[w0,w132,w1,w2,w27,w36,w134],[w282,w162,w0,w1,w2,w27,w36,w134],[w162,w0,w1,w129,w2,w27,w36],[w173,w162,w0,w1,w2,w27,w36],[w165,w162,w0,w1,w2,w27,w36,w134],[w0,w1,w2,w148,w27,w36,w134],[w0,w1,w129,w2,w27,w150,w36,w134],[w0,w1,w129,w2,w27,w151,w134],[w144,w0,w1,w129,w2,w27,w36],[w0,w1,w129,w2,w27,w36,w149],[w0,w1,w129,w27,w36,w149],[w165,w0,w1,w129,w2,w27,w36,w134],[w21,w1,w2,w27,w36,w134,w149],[w131,w1,w2,w27,w36,w134,w149],[w152,w0,w1,w2,w27,w36,w134],[w207,w0,w1,w2,w36,w134],[w0,w1,w138,w2,w27,w36,w134],[w173,w21,w1,w2,w27,w36,w134],[w173,w131,w1,w2,w27,w36,w134],[w173,w144,w0,w1,w2,w27,w36],[w0,w1,w140,w2,w27,w36,w134],[w165,w144,w0,w1,w2,w27,w36,w134],[w283,w0,w1,w2,w27,w36,w134],[w0,w1,w214,w2,w27,w36,w134],[w215,w0,w1,w2,w27,w36,w134],[w0,w1,w284,w2,w27,w36,w134],[w0,w1,w2,w281,w27,w36,w134],[w0,w1,w285,w2,w27,w36,w134]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 268) (nx := stop_x_6) (decHints stop_P 2360 [0xf8db2f8b8d1e33e5,0xe18b8d8b8d8b5a1d,0xb19e352e15e51e31,0xb3c0cf6e1ab8c8ca,0xc3cab3cab3cab8b8,0x3cab03c3c1b3c1b3,0x91f8b2d90e1910ab,0xc8bab8b3c8b79fbc,0x1e18b79fbc34f8bb,0xc2d48f2d3cabab3c,0xc7e1ab3cab3c1e1e,0xc2c0dbb0cbb0c2c2,0xb99ab7b7bec2c3c3,0xab9119466490bab0,0x193c11eab91ab199,0xe3cabfbf7b10cf3c,0x3c3cecec6d6d110,0xffb5bfb5b2d2d066,0xbaf6b6b118a1df44,0x7b902da01b221b2d,0xebeb114b4b1e197b,0xd354b0cbbbb0c19b,0xd993394664350e95,0x57b2c0d55995d115,0x89fbc72f8b2d5d5d,0x2f8bbc8b4b8b6b8b,0x8b4b8b5d8b89fbcc,0x68f2d6b4b4b6b1e1,0xb1e15d4b4b5deb2d,0x194b4b90e4b6b4b6,0x92e15d04b4b05d3e,0xc0e1ebeb9c9c90e1,0x4bfbf17b2e12e4b9,0xe16d9b120e12d191,0x54f2d2d1b1b0b0b0,0xb1cd0b18c8c9c0df,0xdb1b1b110bdb14b0,0xbbbb0cab0b6c6cdb,0xb64113b0bdb3b0c,0xb65c1b111b97794,0xe17b0b60bdb0b0e6,0xc0c0b0ebb0b0c4b0,0x3b3b40b0b3b443b0,0xbdb1b111b90b7b94,0xc0bdb0b6c6c0d0bd,0xb0c4bab4b0bab0b6,0x43b443b0b0b0cbbb,0xb1b111b97b7b9433,0xadb2c0b0b2c0ddbd,0xe2b3e08e2ba2b2ba,0xa4b4ba9c4b4b9c1,0xca1df9cba1df9c1e,0xbea1df4bda1df6e0,0x4ba4b19fa90e0904,0x7bba1df20e7b1e0a,0xb7b07b09b07b9b22,0x1c1d1c1decec22a7,0xbfa1df7b27b1e2ec,0x7b7beb7b7b0b1df7,0xa022a7ba07b07b0,0x2b0fca1dfb0fb0fa,0x7b1d1c1c1d15f9b2,0xaa01b1dfebeb36f2,0xf227b2b0fb0f1e20,0xb1dfb0f3b1df2b1d,0xad0a5b1dfa0adad4,0xf3c9d9dadda1dfa0,0xd1c1d1c1dad75f19,0xaf67f36f21cf2ada,0x7b7b2b1dffa1df2,0xeb7b2cf7b0eeb0aa,0xb7b4b4b7b7b3cfad,0x7b7b07b07b07b4ba,0xd7b1debebc3f43fa,0xdf27b2a7b1c1d1c1,0xeb7b7b2cf7beb9b1,0xba7ba07b07b00e7b,0xd007b7ba7b7b07b7,0x27bab1df21d1c1c1,0xb007b7baa7b0ad7b,0x3c5d7b7bea1df1e7,0xdf7becec65f82f7b,0x4b00e7beb7b7b3b1,0x4b4bebeba4ba0a1b,0xd1c1c1df2f4babab,0xa07b7b2ebbb1df21,0xeeb49f92fadeb0a,0x1dfeb7beb7beb3af,0xea1e2b00fe0a00cb,0xb6f8e2ba2b2b0e05,0x7b7bb6f4afb6fb3f,0xb1df7b7b3cf4b1df,0xdc2b2b882d2c2e8c,0xe84d2d2c4d0c88dc,0xb5c5cfb1c2b2b1c1,0xb0ebb0b0c2b2b88f,0x40b0b3b443b0c0c0,0x10b3b90b7b943b3b,0xb6c6cdbdb3b3b0b1,0xbbb0c4babab0bdb0,0x3343b443b0b0b0cb,0xbdb1b111b97b7b94,0xc6bdb2c0b0b2c0dd,0xc2cbcbccb5b005b9,0x62b0dfdc0dfb0fb,0xb1df10619b22c43b,0xb0cbb0c0b0cdbdbd,0x13bdb0b6c6cbb0bb,0xbab0b0b6c0b0b13b,0x60b40b0b1b0df4b0,0xb13b3b0b93c0b94,0x5b005b05b4bab3b1,0xf25fad8d0ebccc6c,0x1df13c3ec40b0310,0x5b005b5b011706eb,0xcf6cbc6cbcbceb8d,0x614b6b0b4300beb4,0xfdb2cdbdbfb1df10,0x2c0dbb0cbb0c0c1d,0x643b113bdb2c1e0b,0xdb1b111b99b9b946,0xb2b29ffb2b9c6bdb,0x72b62b672b2b702,0xfbcbcfc7bcbc744e,0xbc29f7bcbc70cc29,0x5c0070771e029fbc,0xb0bbb0cbb0c0b0c6,0x6db3b0b3b0bdb66b,0x4110b140b62e0bdb,0x4bab1b111b93c0b9,0xbc5bbcbc8b8bbc7c,0x7c0ebc7c7cecbc5b,0x1dfbc2c1df7cccbc,0xbcbcec7c3dbcbc3c,0xcbc7cabca0bc0bc0,0x4c4cbcbc2d0dfbc7,0xaf6b4c222c1df64f,0xb9bf7b6b0e14c4cd,0xe16b7b7b6b16b6b9,0xc111ffa1df11fab1,0xdfd2ffb5bfb5b4c4,0x116b4c6b24c23c1,0x6b9ba6f7b6b906ba,0x7b581df7b6b1e199,0xb13c0b1df11f116b,0x112ab6b25bfbfb5,0xb9b4b7b994b0ab6b,0x3d3d4c4c1ab2e199,0xbf8f7b4b3d3d6bab,0xd14bebab0e1ab4b7,0xbfb5bfb5bab5b2d2,0xb12122dab3d3d1ca,0x781dfab4bab3daba,0xbab4c1df2dab4bab,0x22ab97b7b90aab0a,0xb5b4b4bebab21ab1,0xc1df74f2d2dfb5bf,0xb906ba06b6b21125,0xd2112996b7bcd7b6,0xbf6d6b6c1df6b6b2,0x3c3c1b1df6d1e6ba,0xdf215f4c7c1dfec0,0xb24c2112d2dec390,0xc2dab4c1dfab2d2a,0x28c1dfc5f4c4c3c4,0x4c114c11f0e4c24c,0xc11f4c4c9b15f11f,0x212d12b1df11f4c4,0x3c7babab116d14c1,0x7b7b9c1df84f2d2d,0xc020a3b1df6d6d4c,0xdfac1df02d215f2e,0xc4c53f4cbc1df4b1,0xc1df37ffb5bfb5b4,0x210e4cd51df1e6bc,0x99b7b90aa04c4c21,0xc11f1cf11fab114c,0xfadc1df06b6bd5f4,0x4cec0df9dec1dfe6,0x1dfacffb5bfb5b4c,0x6b6b4c6b9b4c9bfc,0xb76bdc1df77b7b4c,0xf7b6bf2f6b6b99d6,0xb0d1df7b6b6b7b30,0x1ab6b3c3cadad6b7,0xc4c3c3cab4b0e191,0xfab6b116bab3d3d4,0xb4babd6fab0e4bf2,0xd8bab8b6b4c4ceba,0x4c16babab6b113d3,0xf16b4b4bcd7b6b11,0x4babab6bab6b1d1d,0xab1ab0cfab4b7b7b,0xbcf3f8b2d13c11eb,0xbbc8bbc8b6b8b39f,0xbab8b3d1dfbca9f8,0x6b2d4c6b3e18b7b8,0xb7b7babec2df4f2d,0xec1df6b4d1df2e1a,0xb7b0d1df7babec6b,0xcfab15d1df10cfa,0x10cf4e1ab2cf7b7b,0xf9d19f6bec0ab06b,0x8b3cf1cc070a6d1d,0xb2d5b2d5bbcc3f8b,0xc9c2d22d2ac2dbc5,0x2d4c2d2d39f2d4c9,0xa2b2d2b2d2bc3f6d,0xd79f2d6d2d9cbd2d,0xbc8b8bbc7d1df2d2,0xbcbc5bbc5bbc5bbc,0x9d1dfbcbc7c8d1df,0xcbc3d1dfbc3debeb,0xbc0bcbcebebbc3db,0xbcecbcebabca0bc0,0xdfb5b5b2dbcbc79f,0x2abab2115b1cfb2,0xd2d1e197b7b90a2d,0xb7babab9d1df06f2,0x14d1df14c9c9c117,0x8babc19c9b1df6d1,0xbab6b2daa2dbca8b,0x1e1aab7ba7bab6ba,0xb8b6b8bbdbca8b2d,0x6b1e18b7b8bab8ba,0xe1ab7b7bab6babab,0x2e1aab7b8bf7bab1,0xbad1df2dbc2d2d1a,0x1bd1df16ffb5bfb5,0x117b7b2d78f6b6b1,0x7b7b902da06b226b,0xb1df6d116d4c1e19,0xd2d25b2dbc5b16da,0x4c2d222d2dad1df2,0x2d89f6d2d2b2da2b,0xc2d2dbc65f8b8b2d,0x65f6d2d4c2d2d6d4,0xdfbc5bbcbc5b2d6d,0xaabc09dbc7cbcbd1,0xcbc89fecbc00bcbc,0x2ebc8b8bbccd1dfb,0xc3dbcbceccc9c1df,0xab1bcecbcbcececb,0x1ab6b4b1ab11d1df,0xd3d4c4c3c3c7b4b1,0xebab4b7b09f7b4b3,0xed1df4cdd1df4c4c,0xfd1dfb9ffb5bfb5b,0x1126b6b4cfaf1eab,0x9b6b7b996b0a6b02,0xdf59f2e6b116b99b,0xbab06b0ab6b9cbb1,0xe1df7006babf2f6,0x15bfbfb5bcb1dfcc,0x790a2d06babab6b1,0x7b2d0ea2d2d1e197,0xbda1a110ea4c117b,0xc2aa8b8bfb5bfb5b,0x906ba0116b4c6b24,0xb6ba1e1996b0e76b,0xaa116b7be91df7b6,0x6b25bfbfb5b13c11,0x7994b0ab6b0112ab,0xa8b8bbda1e19774b,0x1df7b4b6bab6baba,0xda14baab114b7bf9,0xecec3eafb5bfb5bb,0xb7b901106babab6b,0xbdaec1eacc011099,0x1cabfb5bfb5bab5b,0x1e1df2ab2abb6faa,0xabec4b4ba2eabeca,0xcd7b4b9011ab10ab,0xb4baab0110994b7b,0xc2aafb5bfb5bbda4,0x1106b6b4c6b6b24,0x110996b7bcd7b6b9,0x3c3caa2e6ba0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 388 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w118,w1,w2,w27,w36,w145],[w1,w4,w32,w2,w27,w36,w145],[w1,w4,w2,w27,w203,w36,w145],[w96,w1,w4,w2,w27,w36,w145],[w33,w1,w4,w2,w27,w36,w145],[w1,w4,w2,w27,w36,w46,w145],[w39,w1,w4,w2,w27,w36,w145],[w1,w4,w2,w27,w36,w145,w172],[w156,w1,w4,w2,w27,w36,w145],[w1,w4,w2,w27,w36,w53,w145],[w137,w1,w4,w2,w27,w36,w145],[w1,w4,w2,w27,w36,w145,w268],[w286,w1,w4,w2,w27,w36,w145],[w1,w4,w2,w27,w36,w145,w134],[w1,w4,w2,w27,w36,w134],[w219,w1,w4,w2,w27,w36],[w1,w2,w16,w27,w34,w36,w145],[w26,w1,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w79,w36,w145],[w153,w1,w2,w27,w36,w145],[w1,w2,w27,w34,w36,w45,w145],[w1,w2,w27,w34,w36,w145,w157],[w1,w2,w27,w34,w203,w36,w145],[w96,w1,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w36,w46,w145],[w39,w1,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w36,w145,w172],[w156,w1,w2,w27,w34,w36,w145],[w1,w2,w27,w34,w36,w145,w134],[w1,w2,w27,w34,w36,w134],[w219,w1,w2,w27,w34,w36],[w26,w0,w2,w16,w27,w36,w145],[w0,w2,w16,w27,w79,w36,w145],[w0,w1,w2,w16,w27,w203,w36,w145],[w33,w0,w1,w2,w16,w27,w36,w145],[w0,w1,w2,w16,w27,w36,w46,w145],[w0,w1,w2,w16,w27,w36,w145,w172],[w0,w1,w2,w16,w27,w287,w36,w145],[w0,w1,w2,w27,w287,w36,w145],[w288,w0,w1,w2,w27,w36,w145],[w289,w0,w1,w2,w16,w27,w36,w145],[w0,w1,w2,w16,w27,w36,w224,w145],[w0,w1,w2,w27,w36,w224,w145],[w225,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w16,w27,w36,w145,w226],[w0,w1,w2,w27,w36,w145,w226],[w184,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w16,w27,w36,w53,w145],[w137,w0,w1,w2,w16,w27,w36,w145],[w0,w1,w2,w16,w27,w36,w145,w268],[w286,w0,w1,w2,w16,w27,w36,w145],[w0,w1,w2,w16,w27,w36,w145,w134],[w0,w1,w2,w16,w27,w36,w134],[w219,w0,w1,w2,w16,w27,w36],[w26,w0,w1,w2,w27,w230,w36,w145],[w0,w1,w2,w27,w230,w36,w145],[w290,w0,w1,w2,w27,w36,w145],[w26,w0,w1,w291,w2,w27,w36,w145],[w26,w0,w1,w2,w27,w36,w175,w145],[w0,w1,w2,w27,w36,w175,w145],[w227,w0,w1,w2,w27,w36,w145],[w26,w0,w1,w2,w27,w36,w145,w228],[w0,w1,w2,w27,w36,w145,w228],[w229,w0,w1,w2,w27,w36,w145],[w26,w0,w1,w2,w27,w203,w36,w145],[w33,w26,w0,w1,w2,w27,w36,w145],[w26,w0,w1,w2,w27,w36,w46,w145],[w26,w0,w1,w2,w27,w36,w145,w172],[w26,w0,w1,w2,w27,w36,w53,w145],[w137,w26,w0,w1,w2,w27,w36,w145],[w26,w0,w1,w2,w27,w36,w145,w268],[w286,w26,w0,w1,w2,w27,w36,w145],[w26,w0,w1,w2,w27,w36,w145,w134],[w26,w0,w1,w2,w27,w36,w134],[w219,w26,w0,w1,w2,w27,w36],[w1,w2,w27,w79,w110,w36,w145],[w0,w2,w27,w79,w36,w45,w145],[w0,w2,w27,w79,w36,w145,w157],[w0,w1,w2,w79,w203,w36,w145],[w33,w0,w1,w2,w79,w36,w145]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 388) (nx := stop_x_7) (decHints stop_P 5985 [0xbb1ecb80c80ccbcb,0x6ecb80ecb89ecb0e,0xdc2b51fe1f2b8668,0x68686868dc61ff1f,0x842fdc2b31f71f2b,0x3b83b855f8583b1e,0xbb0e85e51e81e588,0x55c5bb8cb8cb8bb8,0xcdc5c2b5c2b3e85c,0xe82b3e85c885cdc5,0xe8585b0e8dc0e820,0xe50e83e2b5e85e52,0x5c63b5cfc865c681,0xfc52b5fc5fc5c3b6,0xcb5c81e681e5cdc5,0x585e5cbb5ccb6bb6,0x52ba5adb52e85c68,0x6868685c5c6dc5db,0xb5c26a5c5c625c68,0xaa2b5b602f5c5c65,0x5c5c655c3b6adc2b,0xcb5cbb6bb5ccb63b,0x5c6a5c265c5c60e8,0x5c5c613f5c5b625c,0xc5e586681e50e85b,0xc6885e5c81e681e5,0x6868684e5a558585,0xf83b8adc2baa2b68,0xb8bbbb1e83b0e890,0x2b3e85c88cbcb88b,0xe85b0e8dc0e820e8,0x52b50e890f881e50,0x85cdb5c5dc5dc52b,0xdc5cdc5c2b5c2b3e,0xdc52b52b5852e85c,0xe21d223e2b5e8dc5,0x1c7c53e23b0e23bc,0xf7c03f1c2b1c7cdb,0xbbb1ccb7c1e21ce1,0x51c7c1c7cbb1ccbd,0xb52e251e22ba5adb,0x2b5cdb82b1e2db5d,0xe2522a2ba2b5ca8,0xfdb5b9c1e212f52f,0xe23b25bdb23f9c81,0xb5bb1cbb1ccb53b2,0x52855c55c5850e2c,0xd225b0e562f55b52,0xb1c7c51c5500fe21,0x1e21c51f7cf6f1c2,0xe20e5a551c7c1c7c,0x2ba2b1e21e50e250,0x9b59b59b0e5b3e2a,0xb6d9b6d9bdc9b00f,0xf8b3b9b5b9b9b5,0xfbdbfb500fdb3b9b,0xdfbf1fe5f35ffbdc,0x5bfbfb5bfbe5ffb6,0xbbfbcb8bbbfbcb8b,0xb55bdb5db5dc5db5,0x6ddc22fdc2e5b555,0xc5c8b8dc5bdcdc5b,0x8b91f8b5b5c33f8d,0x28b81f8b26d80f5b,0xb1e53b9b0e572f6d,0xb5bbfbbbfbcb53b9,0x5855c55c5850e5bc,0x5b80f5520e575f52,0x9b59b59b59b59b0e,0xb555b9b59b5b59b5,0x930df07ffbdcfb5f,0xfb930dffb6dfb61f,0x55b5b5e55bfbfb5b,0xb6ddc43fdc5b55b5,0x8b82f8b5b5bdcdc5,0x282281e20e880f5b,0x1c5c3e23b0e23b2e,0x5c1e280e61c81c5c,0xc5cbb1ccb6bb1ccb,0x655c1e286681c5c1,0x3f22fdc2b5c5c65c,0x868682e288288dc4,0x2b5c5c65b5c3e20e,0x1e83b0e8283b85b6,0xe8cbcb88bb8bbbb,0xe8dc0e822e850e8a,0xc5e21e81e20e85b0,0xcdc1e23e81c7c1c7,0x81edc1e21e81cdc1,0xe292fdc0e21e823e,0x9b68fc9bfc9b0e81,0xb9b9b5b2b9bfc9b8,0xdc5c3b9b5c63b9b5,0xc80e6fb8fb5cfb5c,0xc5bfbfb5bfb5cfb5,0x68bbfbcb6bbfbcb5,0x5bdcdc5b2baa2b86,0x868dc5c5c65c655c,0x2badc3e5b885b886,0xdc5c265c625cdc5b,0xe83b0e85cf83b1e8,0xe8cbcb88bb8bbbb1,0xe82b3e850e853f0,0x4c9b4c9b0e85c882,0xb9b5b2b9b2b9b1e8,0x2b3e8fbfcfbfc5b9,0xe85bfbfb5bfb2bfb,0x7e85bdcdc5b1e2b1,0xe5b2b5b0e2b5b5b,0xe23b225b2e25b9e2,0xb2bfb7cfb7c223b0,0x5b1e2fb71f7cc0ff,0x8b1c5b7cfb1cfb7c,0x2bbbfbcb8bbbfbcb,0xf5b0e252f222baa,0x80f5b82f8b91f8b8,0xe3f4c58b81f8b54c,0xb2badc2b5b2dc1e2,0xca82b5c8b82ba5b2,0x80f5b25b225b25b5,0x1c7cde21d2e20e5b,0x31f7cc0f1c2b1c7c,0xa2b1c7c1c7c1e21c,0x3ff3f0e212f222ba,0x2b292f1e273f85f6,0xb25b25b80f22a2ba,0xf5b80f5bfb5bfb5,0x5b280f22b5bdc5b8,0xb2bfb7cfb7c9e20e,0x2b1e2fb42f7c6cff,0xcbd0fcbcb5e22baa,0xba1fd0f0da1f0dcb,0xdcb0dd0fcb83f0dc,0xb0dcbd0f7dcbd0f7,0xc0ecb0dcb0dcb0dc,0x6cac6c7d7dd1f1e6,0xd46c6ceb6ceb6c3d,0xdbb7d80d40d66c60,0x3db1f0d0ac80dbb7,0xbc1f0d5beb00d95f,0xfc6c0ecb5b0d27fe,0x7dacfc6cfc6cfc6c,0xfac7dd1f7deb7dac,0x1f0da5febac93f04,0x4d6fc44d0ecbd0fa,0xdbb7dbb7d84d4fd6,0x14f4d99fa4f04d84,0xf4da2fb5f5b4d0ac,0xa1f0dcbcb5bf5fa3,0xb0dcb0dcbd0fcbcb,0xdcbd0f7dcbd0f7dc,0xc4d0dcb0dcb0dcb0,0xf4d4d7d7d4dfd4df,0xf5f4db2f4dac4d24,0xfcfdfcfdfcac0ecb,0xdf5f7dac7dacfcfd,0xac44f34fac7d32f7,0xccb83f0dcbc2ff5f,0xe860e844cb1e40df,0x477cb77cb3e00e42,0xf2e654f61e80e464,0x4cb448441e71e064,0x8bb6bb80c81e402e,0xb75e05e8bb80c80c,0x3e80ebb3e05b2e75,0xfcbd0fcb6e80c80c,0xccb2bcb2bcb3e8d0,0x1edc1e2b1e8dccbd,0xdcb0dcb3e2b5e8,0xe02b7dcbac1ccb3e,0xe00dcb0dcb2e0cb1,0xac7c1e02b1c1c2b1,0xdfac7c14f0db1f0d,0xcb00a50dfcccca50,0x1c82b7e040e042e0,0xc2b1c2bbb1c82bbb,0x2f0d5b7c3e0cb001,0xdcb0dcb5b0dac7cd,0xd0ffbcb77cb77cb0,0x5b0dcb0dcbdc7dcb,0xc1e72e5bcbcb5bcb,0xbacccccacdcfbfbd,0x5fb50df5b74f0e75,0xb50dfa3f8bc1f8bc,0x5b775b1e70e5b84f,0xfbdcfbdc7740e747,0x8dcbbfb8dc5b775b,0xac75b737f75bbbfb,0xcbd5fec08bd2f8b0,0xe4644fc6c6cfc0e,0xc6cb0e6cb60e8688,0x3e84461e41e71e0f,0x46448441e73e00e4,0x8bb80c80e472e404,0xe75b75e05e8bb80c,0xb0e6fc6cb63e05b2,0x8bb8bb80c8461e4c,0xc4d5b2e75b75e00c,0xe00e86881e44d6c6,0xe03e80e460e41e71,0x3e05e85e48441e73,0x1e024fac6c6cacac,0x1e02b2b1c03f1c2b,0xacfcb6cb1f6ccbac,0x2b3e0ebacccaca9f,0xb2e006f1e02b1c1c,0x42e01d006ceb6ce,0x82bbb1c82b7e040e,0x6f001c2b1c2bbb1c,0xbeb1e0b9f16f0e00,0xd5b6c47feb26f6c5,0xbac14f4d57f3dcb4,0xbb1c82b42e041e0c,0x5b4d006f082bbb1c,0x4d5b3db4f4dbcf3d,0xc2b1e04dacac3dac,0xcac1e02b2b1cf6f1,0xc1c2b3e0160dfacc,0x3d4d0e006f0e02b1,0xb1c2b9e01d003d4d,0xf6c6c450df3e01c2,0xdcfb35ffbdc1e7b2,0x5b775becccccecdc,0xcb8bc1f8bcb450df,0xcfbfbdc1e7c9f67f,0xf75b75b6c3d6cecd,0x75b775b1e75e5bb3,0xbfbdcfbdc7740e74,0xb8dcbbfb8dc5b775,0xec75b7d9f75bbbf,0xf77ccfec08b26f8b,0xa3f8bdcfebcb8bb3,0xdc42e7470e5bcbeb,0xb08b8dcbbfbbbfb8,0xb3f70ebb4f8be9fe,0xfbdc1e74debeb4d7,0xcccccecdcdcfb07f,0xbdc2e75b774f75be,0xb5beb4deb4ddcfbf,0xb1e71e5b75bb3f75,0x75bfbdcfbdc5b775,0xfac75b7f9f75b5b7,0xffb2b1e034fac04,0x7f775b1e02b2bfbc,0xd2f8bcbac75bac73,0xb1e00af121dfcb8b,0xb0e016f002bfbfb2,0x1af75bf9f7d9f775,0x36fb4f8b26f8b77f,0xb2e05b3e00e5becf,0x5b02b3e040e04005,0xbfb82b75b2b71c77,0xb005b05bbbfb82bb,0x3fac0e00e5b75b05,0xc0f1c2b1e044fac9,0xac2afac1e02b2b1c,0x2b1c1c2b1e03af,0x21dffcf4af0e0b9f,0x2bbe01d00c21dfb,0x5b75b7001c2b1c2b,0x75b05b05b75b75b7,0xc2faca5fac07075b,0x2b2bfb6cffb2b1e0,0x5b1e02bfbfb2b5e0,0x330c3e3b1e35e00e,0xdcb5cb0bcbce35af,0xdcb4d660dfcba1f4,0xe3b3ccb4dcb2cb4,0xb5250b20b50b59e3,0x6b6b3c26c3d20b50,0xcb87f3c2c4f6b23c,0xdcb5cb2ccb5cb0d,0x2ccb0d760dfcb83f,0xdcb2c760dfcb6af,0x50e3b0dcb0dcb2cb,0x5231df6c5131df6c,0x6c2a7f6c352c97f3,0xc552c4556c56c525,0x2c242c352c445542,0x56f2c52631df546f,0xfc220e3b2c831df5,0xf2c2fc6cfc6c226c,0x66f22cb7f2ceb240,0xc80b855d7feb2c7f,0xb357dcb0bcb6c6c5,0x3b55131df6c50e30,0xbe7f0b53b0b3b0b,0x40b0b551e0b3530b,0xb0b3b43b4660b0b4,0x50b0440b3b0b3b60,0x9b2ab0b233750b70,0x7d0bcb4bab0b4b0b,0x50b3bcbcb0b0bd1f,0x40b0b3b3b0b0bd4f,0xb0b40b460b0b3b3b,0xb4b0b20bab2333b3,0x56c6c5c80b8559b0,0x55231df6c50e30b3,0xb0b440b530b30b0b,0xab750b7050b04560,0x6c6c1c1d0b1d224b,0x6c0e32327dcb0bcb,0x2f7f0b23b23b23b2,0x50b00e232350b0e,0xe2993b9520b2992,0x6c0b50b59923b23b,0x2208f4b2336c0b0b,0x5b0b5b550b4b0b9b,0x9b7dcb0bcb6c6cfb,0xb3b0b3b56c0e30b3,0x9b30b0be4f0b53b0,0xb50b5750b70e0b3,0xb3b1b110b11b1b0b,0x1b0b3b13b110b3b1,0xb24bab6c0b0b6c1b,0xd5c0b0b65533ab20,0xe0b57dcb0bcb2c0,0x1e0be7f0b552c0b5,0x40e0b660b550b90f,0x20b50b50b50b50b5,0xbab0b4b0b9b2ab0b,0xc5e60b0b1e65c664,0x55e6bb60c0bbb0b0,0xb52c56fc2e650b0b,0xf0b0b60b64b52c5a,0x60b50b50b50b5690,0xb1b690ba660b99e,0xa4babaa4b1b0b161,0x63b60c6bb6bb60c6,0x463b63b6463b6365,0x6161b690e6a691e6,0x1e503fe65c661b61,0xa5e66e52e66e52e6,0xb0b0bd1f7d0bcb3e,0xbfc0b0bd4f50bcbc,0xb0b20bab250b60b0,0x2c0d580b8559b0b4,0x40e0b52c0b50e0b5,0x50b7050b0550b0b4,0xc0d50b0b5224bab7,0xb20b0e27dcb0bcb2,0xb53e2f7f0b222c0,0xb590e2520b0e20b5,0x20b26c0b0b6c0b50,0xb0b53e20b4b0b9b2,0xd60df2cb1f0d2c50,0xc0bbb0b0c2c1e20d,0x5e24b8c8c4bbb2c0,0x50b51e276f6e246f,0x6c1e20b50b54e20b,0x8c8c4b66c40b60b4,0xb10b1b4b3e25224b,0x5bb5bb50c51b0b14,0x23b2929230e2920c,0x525245656545923b,0xc1e53e21b515151b,0x2ace60df7c95fac7,0x1df5e27b8c8c7b1e,0xe50e25221e5ae263,0x53e27b8c8c7b1e21,0xb0bcb2c0d50b0b0e,0x552c0b50e0b9b7dc,0xb50b59b3e0be4f0b,0x110b59b0b0b50b50,0xab6c0b0b6c1b0e0b,0xf8b9b0b5ab20b24b,0xc50b0b59b00f2c00,0xb8bf60df2cc1f8b2,0x1bb10c2e18b8c8ba,0x2c9b50b0b9bbb10c,0x9b8c9b2c00f9b56f,0x50b50b5100f2e1ab,0xcab19b2e1510b50b,0x16140e142e1ab8c8,0x17af190e191f0f2e,0x3b10c1bb1bb10c1e,0x3b13b11b13b13151,0xdf19140e161411b1,0xb1e59b0e190e1441,0xdfbc27f8bbc1e59,0xb1e18b8c8b5d8b07,0x59b831df59b59b59,0x2e16e52e159b59b5,0x2f0f6e15d8c8c5d5,0xb7dcbfcfc1c81c82,0x3b2fc3d23d0e27dc,0x46640b30b30e23b2,0xb665660b0059229,0xc1e26c2278c8c700,0xd6ccb9b3dfc9b226,0x6c3bcbcb6c7dd1f7,0x30b0b33b3b2218f2,0x556c40b4a0b6c454,0x8229b6ceb9b26c22,0xc26c0e26c6c1c81c,0xc7922946640e26c6,0x286feb0e26c278c8,0xbfcfcfb8fb8fcfc2,0xe6b9b6b9b7dcb7dc,0xb9b2c3b2c3bfcfc0,0x8c8c046640b30b39,0x15110b7751b111b0,0xc0e9b6c9b6c770b1,0xccb6c6ceb2fc2eb4,0x3bcbcb6c7dd1f7d6,0x33b3b6c2c8af2c6c,0x4536c0b841df0b6c,0xc40b4941df0b6c45,0xc6c26c3d29b9b556,0xb6c6cfb8fb84c4cf,0xb9b6c6c0e6b9b6b9,0xb111b08c8c046649,0xb22eb3d9b6c6c9b1,0xc170df04ffb5bfb5,0x27dcb7dcbac7cac7,0x23b2e266f6b26b0e,0xab4cab4c24b0e23b,0xa41df4c0b30b54c3,0xab1b1b4c92290aa0,0x54c51b1bab114c11,0xb29af4c0b115110b,0x6cfc6cf0f3d4c3de,0x5e29b2f0f9b1e2fc,0x1cab5b7cacabab7c,0xc93fac7c1cac5bab,0xcac7c1e2ac170df7,0x22c4f22c4f3e2ac7,0x22ab3dab3dbe2c7f,0xb4cabaaf4c0e208f,0xba3daab03dd41dfa,0x1ab28f4c92e2920a,0xd286f1e296fab14c,0xc9bf0f2238f3d4c3,0x4b9b4b9b1e27c9ba,0xf4b1b9bf0f4b1b9b,0xe2f0f2eb9beb9bf0,0xb4b5b7cac4b4b7c4,0xa5fac7cfbac5b4bf,0x287f7e2ac470df7c,0x4beb7e2d7f2287f2,0xaeba4b0eb1e24beb,0x35c31e292e29204b,0x34db3db5e35af536,0xcfc55db3db3db3db,0xb5535337dcb7dcbf,0x20e33b33b3353b53,0x9b6bdb9b2151dfdb,0x630e65c669c251df,0xbb60c6bb60c4e636,0xc2e63fc55af535e6,0x5fc5fc63b0e63b6f,0xb3633633fc5fc5fc,0xb3db3db3463b3463,0x6a0e696e60e3db3d,0xc33ea1b616161b69,0x2e35330c3bb3bb30,0x991e3351dfa33936,0x1b1e3451df1331b3,0x3be61e30e65c661b,0x3c5e6be35e51e63e,0x35383db3a3c6ba6b,0x3db1e3db440e36db,0x2fdb7dcb5573db30,0x53bfdfd7dcbdbcb3,0x33b333b55353353b,0x9bdb6b9b2dbe0f23,0x323db3db39ce0f33,0x392323e3db3db323,0xb670dfa4f227b3db,0x23b2232337dcb7dc,0xdbaf233b33b3323b,0x258f6b233fcdbdbf,0xbdb33e29b6bdb9b2,0x670df7c99fac7c3d,0xc7bbb7b0c7c1e2ac,0xe237b8c8c7bbbac0,0xdb33e290e298e231,0xb3923b3233233db3,0x268f1e27b3db3923,0x8c7b6cc47b67b4cc,0xf951df0e20e37b8c,0xb17b17b1b7b1e2ca,0x30c3bb3bb30c31b7,0x323340e36341e323,0xd1e33e21b0e3131b,0x24d770df8d14f4d8,0x2321e33c8d4d3c1e,0x3c8c8c3c1e29e39e,0xdb0e353db38b33e2,0xb39b3e3db3db3db3,0xb7dcb10fb5f551b9,0x53b53b5539b337dc,0xdb3c6b3c33b33b33,0x333c2db23c6b3cdb,0xb39b00fbc00f8b9b,0xdfbca2f8bbc3db8,0xc2e18b8c8b5d8b87,0xb39b53bb10c1bb10,0x5d9b8c9bec9b00f9,0xf13b0e13b100f2e1,0x33db3db3db3db300,0x1b13b31b13b31331,0x42e170f15d8c8c5d,0xe19170f2e16140e1,0xbb30c1e3b51df190,0x36341e35330c3bb3,0x13390e3daf39340e,0x3f8b8d1e39b1e59b,0x8d8b8d8ba70df8da,0x9b59b59b1e31e18b,0x8c8c5d9e31e159b5,0xb3835c370f6e15d,0x90fdb340e36440e3,0xfcfc5573db303db3,0x3b5535337dcb7dcb,0x33dbdb3db0e353b5,0xb9b2d51dfdb233db,0xc3db9ce51df9b6bd,0xcbdb7d32f7ddbcbf,0xf20e3db3b553bcb,0x35c39bdb6b9b2dbe,0xb340e36440e30b38,0x33fdfd5573db303d,0xc39ce0f33db35535,0x2903db3233231d31,0x24f224b3db322393,0x2337dcb7dcbd70df,0xd2321e3db23b23b3,0x2f4f6b233fcdbdbf,0x35b3fb39b6bdb9b2,0xbab3db373db0e30b,0xfb2f559b9b31b311,0xb39b337dcb7dcb10,0xb3c9b39b0e353b53,0x33c2db23c6b3cdbd,0x46640e23d81c1c83,0xdb36366db3039229,0xcbfcfc2278c8c700,0x3b23b223d27dcb7d,0xfc1e2fc22db3db32,0xdba4349b6b6b9b22,0x2f7dfdcb33a4db4a,0x33b223bcbcbfd7d3,0x6b6b9b2fc223dbdb,0x6640e26c81c1c89b,0x8c7992268f2baf94,0xc0e26c2fdfd2278c,0xb822eaff70df0e2f,0x46649b9bfc6b8fbf,0xb3731b111b08c8c0,0xcb1efc77db31311d,0x3b6b9b6b9b7dcb7d,0x9bfcdb3db32c3b6b,0xf26b270f6b0e9b6b,0xfdb6b4346b6bf70d,0x6bcb336b4db4161d,0xc3bcbcb6b7d32f7d,0xbdb78fdb6b33b6b2,0x6b26be0f29b9b336,0x9b9b6c6b8fbfb86b,0xe16b1b08c8c04664,0xbfdfd4c4c1b1b6b0,0xb9bfc6b9b6b9b6b9,0xe26b5bfbfb5be0f6,0x2951df26b906ba00,0x16b116b1b1b6b992,0x311db36b31b1b6b1,0x34f22361df6bdb31,0xdcbac6b6b7c180df,0x3b23b3e26b27dcb7,0xb3db36b31e6b26b2,0xbe0ff70df2faf6bd,0xe2fc6b6bfd70f6b6,0xc5b6b229b270f9b1,0x2c4f25b7c1c6b1ca,0xfa6ba251df06b1e,0x91e2caf258f2920e,0xdf6b16b16b88f6b9,0x7c6b7cac6b3e2661,0xe2ac180df7c44fac,0x2c4f0e2ac6b6b7c1,0x22e0f6be51df6bce,0xf0e6b0bf6b0e2f4f,0x6b6be0f2eaf1e298,0xf3c1b9b70f22a8f,0x9bac9b70f3c1b9b7,0xf9b3c9b3c9b1e27c,0x5b3c270f2e0f9b70,0x87f25b7cfb3cfbac,0x209ca3ca9c03c1e2,0x3c7cac3c3e292e29,0xac580df7cc2fac7c,0xc3c9c3c8e287f4e2,0xcfccb6af2ccb5e29,0x2ccb6e8cbcb8cb82,0xcba6f2ccb2bfccba,0xf6b61df80e68dcfc,0xd7d6d61df2e6c61d,0x5f1bfdc2baa2b67,0x8686686ac84ecbdc,0x1c6a0e61c60c0e86,0x67d6fb62bf0e6fb6,0xdc2baa2b7d67d67d,0x2bcb3e02bcb2bcba,0x2cb2cb1e02b2bcba,0xca0e0a002bcb2bcb,0xf0e246f221e0a2c2,0xe3bb80dfccccb80d,0x93e02040e044e00,0x2ca90400994090a0,0x2c6f223e00e3b2ca,0xcb77cbdccbdccb0e,0xbdcdccba6fdccb77,0xdccb7cb7cb2cbdcc,0x71df0e7b8f779bcb,0x2cccc2471df2c2c3,0x2c56f2c9b7d8f1e7,0x72277220e3b3bf9b,0x2cc2c29b740e742e,0x1b471b74bf771b77,0x2871df721b74771b,0x3be8f9b2c6f2c277,0x66868686685c680e,0x5786808686868668,0x3b60e45fc5131df5,0x70fc5afc0663b0e6,0x630e6367fc5b8ffc,0x75db70a5adb00e46,0x660363b663b63b6,0xa076670066007667,0x443b1e43b5e4a70a,0x90f881e402e45446,0x1df558e8b61df6e8,0x3e73e00e4590f523,0x1e01e71e0db36635,0x3e01e7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w55,w2,w27,w79,w36,w145],[w0,w1,w55,w2,w27,w36,w145],[w83,w0,w1,w2,w27,w79,w36,w145],[w83,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w79,w36,w46,w145],[w39,w0,w1,w2,w27,w79,w36,w145],[w0,w1,w2,w27,w79,w36,w145,w172],[w156,w0,w1,w2,w27,w79,w36,w145],[w0,w1,w2,w27,w36,w93,w145],[w112,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w145,w292],[w185,w0,w1,w2,w27,w79,w36,w145],[w185,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w79,w36,w145,w134],[w0,w1,w2,w27,w79,w36,w134],[w219,w0,w1,w2,w27,w79,w36],[w0,w1,w2,w293,w27,w36,w145],[w0,w294,w1,w2,w27,w36,w145],[w95,w0,w1,w2,w203,w36,w145],[w0,w1,w2,w27,w203,w36,w45,w145],[w96,w0,w1,w2,w27,w36,w45,w145],[w0,w1,w2,w27,w36,w45,w145,w172],[w156,w0,w1,w2,w27,w36,w45,w145],[w0,w1,w2,w27,w36,w45,w145,w268],[w0,w1,w2,w27,w36,w145,w182],[w0,w1,w2,w27,w203,w36,w145,w157],[w96,w0,w1,w2,w27,w36,w145,w157],[w0,w1,w2,w27,w36,w46,w145,w157],[w39,w0,w1,w2,w27,w36,w145,w157],[w156,w0,w1,w2,w27,w36,w157],[w0,w1,w177,w2,w27,w36,w145],[w188,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w53,w145,w157],[w295,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w157,w134],[w178,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w67,w27,w36,w145],[w0,w2,w67,w27,w36,w145],[w0,w1,w32,w2,w203,w36,w145],[w231,w0,w1,w2,w27,w36,w145],[w96,w0,w1,w2,w203,w36,w145],[w0,w1,w2,w27,w203,w36,w46,w145],[w0,w1,w27,w203,w36,w46,w145],[w39,w0,w1,w2,w27,w203,w36,w145],[w39,w0,w1,w27,w203,w36,w145],[w0,w1,w2,w27,w203,w36,w145,w172],[w156,w0,w1,w2,w27,w203,w36,w145],[w0,w1,w2,w27,w36,w269,w145],[w187,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w145,w296],[w220,w0,w1,w2,w27,w203,w36,w145],[w220,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w203,w36,w145,w134],[w0,w1,w2,w27,w203,w36,w134],[w219,w0,w1,w2,w27,w203,w36],[w0,w1,w263,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w264,w145],[w297,w0,w1,w2,w27,w36,w145],[w96,w0,w1,w2,w27,w36,w145,w221],[w0,w1,w2,w27,w36,w145,w221],[w298,w0,w1,w2,w27,w36,w145],[w96,w33,w0,w1,w2,w36,w145],[w96,w0,w1,w2,w27,w36,w46,w145],[w96,w0,w1,w27,w36,w46,w145],[w39,w96,w0,w1,w27,w36,w145],[w96,w0,w1,w2,w27,w36,w145,w172],[w96,w0,w1,w2,w27,w36,w145,w134],[w96,w0,w1,w2,w27,w36,w134],[w219,w96,w0,w1,w2,w27,w36],[w0,w1,w232,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w46,w224,w145],[w179,w0,w1,w2,w27,w36,w46,w145],[w179,w0,w1,w2,w27,w36,w145],[w39,w0,w1,w2,w27,w46,w145],[w0,w1,w2,w27,w36,w46,w145,w172],[w156,w0,w1,w2,w27,w36,w46,w145],[w0,w1,w2,w27,w36,w46,w269,w145],[w43,w0,w1,w2,w27,w36,w46,w145],[w43,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w46,w145,w268]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 388) (nx := stop_x_7) (decHints stop_P 6016 [0x67d8685c5c7d865c,0xb6a80df66c61df4e,0x597f5543b53b4543,0x65371df5a650e60e,0x90f654450e3b646,0x651e675a71df705a,0x6a6655bf5a53630e,0x55c6aa66b63c6a6a,0xc3bb3bb30c35c56,0xf660e35c33bb30c3,0x65c65c66a80df654,0x33b343433b35c65c,0xe36e56652e353343,0x934333b33b3b3341,0x3131b390e3c71df3,0xd71df3e360e31b0e,0xc6a6a0e3e71df2e3,0x3c6b6bf6b3c66b63,0x867d5c7d5c8081df,0x663b446c43b3b6c8,0x36543b3b63b44db,0x65c7281df7bf70aa,0xc6880df66d61df5e,0x6c0e652c6ca7f6c2,0xdb1e6fc471dffca6,0x8bf381dfaa2e60b5,0x81df64b6a6ab6a66,0xbbbf8f5c0c0baa65,0xb0c0c880df6bb0bb,0x660b3b540b4db3b0,0xb90b453b0b3b640b,0xb9ababf0b781dfa,0xf5c61b4b10b14b1b,0xc0b5c0b65c90f690,0x66880df664f665c5,0xf0b55c65c65c65c,0x90f56c66590f50b9,0xb0e60b54b59c5ab5,0x50bbbf5981df0b50,0xb0bc81df5b81df0b,0xd6f4b66c64b66c6a,0x22f81df4babe81df,0x1d2b1d03fa1c1d00,0xe26c27d87d81c,0xb23b46f6c23b2e02,0x1dfa300a0db2cc23,0x500981dfa0b30bd7,0x906a0404040021e0,0x191dfa9091df0a09,0x6abf0ba60b6291df,0xcbf0504b8c8c4b6a,0x87691dfdbf700e6f,0x3b2209f253b87d7d,0x535344006054003b,0xf705891dfa536366,0xfa1c1d002275991d,0xe2521c1d2b1df6,0x35300a052cc2e020,0x90020e050bbfa535,0xf003c8c8c3c900,0x5b35f1bffb5b77dc,0x6c6c7d87d8fb5bdc,0xc3b77cccc0e79b77,0xdb2c3b6c3b56f6c2,0xf0b30be71df5bf37,0xb1e7577b81df381d,0xab8c8cab74746d79,0xf1b11a91df11b1b7,0xdf116c91df3cb91d,0xbf07ebf63c611281,0xb87d7d857e91df0d,0x773b3b55f91df553,0x6366535344776754,0x1df01a1df0a1df53,0x5ffb5b775575052a,0x7755fb5bdc5b07f0,0x577d8f755cc0e79b,0x7c81df8bf5353537,0xd8c8c5d6d79b0e75,0x3e273a1df1b111b5,0x60c6bb60c67e01e6,0xe01e28e01e21e6bb,0xc8c7bfbf630e6365,0xb63e063e025e07b8,0xbba5c0c61b616161,0x900c0c2b6bb5cbb,0xaabf7baa37b90404,0x9003b03b3b20903,0x1b7b17b17b1b7b06,0xe05c5e05c65c63e2,0xe023e01e25c65c60,0xb0e0091df3e01e20,0xf5a1dfce07b8c8c7,0x9b665c69b1e06a1d,0xb10c2e11e63e71e6,0x76b9b2c9bbb10c1b,0x7172e15d9b8c9b1e,0xe132e15d8c8c5d1e,0x172e11e77a1df130,0xc80e1a190e19173e,0x43b3b78867d5c7d5,0x281df8a1df53b447,0x60aa01b7743b3b45,0xdc662bf0e67765c7,0xa0e79b77fcb7f766,0x666b76774bf72cfc,0x679b77a91df581df,0xa0e7116768c65d77,0xc11bb1bbbb110c17,0x1313b141413b10c0,0x13b11b130e19a1df,0xe1aa1df1911b13b,0x9bdc65cf5c9b0e19,0x15c65c63e75c65c6,0x9b1e76b9b4c9b72e,0x8c5d2e72e15d9b8c,0xe172e12e72e15d8c,0x5bc0fafb5b002272,0x87d872b2b7fb5b2b,0xf7222e0200266f7d,0xbc6fec23b1e2871d,0xfd6f6ba6b0a23b23,0xbf573a1dfebf70cb,0x43e020020ba1df5d,0x1df0a09906a04040,0xb711a11a1b1b795a,0x16da1dfca1dfa1b1,0x70771e06a611a1,0x2b5b2b3e01e2b3e2,0x2b1d2b5b2bc0fa1c,0xe2c7f221e2b1e01c,0x2ea1df228e021e00,0xf2ea6bfa0e0a000e,0xa1df0e0e6f00e81d,0x2b1df1b1df0b1dff,0x9900a7e020e0200,0xb1dfa906a1df0a0e,0x27222e700aa1a1a3,0xe71b70e07001e70e,0x1e2b3e2070771b0,0x2b6cfafb2b5b2b3e,0xf221e0fb2b5b2b5b,0xe0aae021e00e2d7,0xe0f81df2ea081dfa,0xe8fc8892e094e023,0x83e4bb80c8bb80c5,0xb3b5fc50bfc0b55e,0x1e03e4fcdb3b0b60,0x43b41e73e06e41e7,0x7171b792e0903b2e,0xbb30c33e05e41b71,0x41e30e8588bb30c3,0x43b0e3533b35e83e,0x3933b3b2e4343b1e,0x31b0e3131b390e30,0xe41e71e01e40e353,0xe05e44e30331e430,0x85e454432e465e43,0xb663b2e501fe8fc8,0x73e00e41e71e0db3,0x2bfc3e01e73e01e,0xc5c85c81ccb1ccb0,0x5002c3b2c3b00a0f,0x4500b30b32e052e0,0x94b1df0fc0990040,0x1df7bfc67b0b22fc,0x509b8c8c9b220b5b,0x1c1ccb7c8f1cf700,0x900905003b553bcb,0xb2253532cf7b5323,0x5c85c800559b58c9,0x453531e051e051e0,0xd6d76b6b70050040,0xccbfb5bfb5bcccc6,0xb9bab9b6dcc1ccb1,0xb30b32c3b8c3b0ea,0x6d78c70e9b59b50,0x7b98c8c9b9bfc08c,0x17b23c21b111b7b9,0xccb553cf3c7b1121,0x9b9b3b553bcb1c1,0xf7b5323957b905fc,0xc558c52253539b1d,0x9b5ccfb5bfb5bccc,0x9b5353555d55d9b5,0x8c9b9b6d78c79b55,0xc1b1b8c0e18c1b8c,0xb1ccbfb8fb8002bf,0xb8c3b0e09b1e01cc,0xf58c5eb8c8c6b2c3,0x9b09b1e0404a90d,0x721b111b0909009b,0xe200777b112117b2,0xd2f8b2c8b2c8b6b3,0xc2e11e28bb90df2c,0xc6f3e2bb10c1bb10,0xb1cf6b122e1214e2,0xe132e19bf11e2ec6,0x142e11e2ab1df130,0xfc1e12122e16140e,0x85c8fb5bfb5b77dc,0x3b2c3b77b8f7fc5c,0xcc9c0e752e75772c,0xc27474570b30b357,0x1b11fc11b1b728c8,0xb11fc110b9b9bfc,0xc01cf07bb1df9b9b,0xb553b5bfbfb5b579,0x1b111b258c275773,0x59b9b531311539b3,0x1e751e75c85c8775,0x74745353575cc775,0x2257cb1df06b076b,0x1c1dfb5bfb5bcccc,0xe23b23b2cc221c1d,0xe2522cc9c4b24b1,0xc0b30bdb1df8c355,0x8c0fc78c7eb1df8,0x92922fb1df8c252a,0x8c1b118c11b1b8c2,0x9b0b118c110b9b9b,0x223b5bfbfb5b229b,0x1b1b52575fc7223b,0x31311539b31b1151,0xd1c1dcccc229b9b5,0xc3c23c1e2cc221c1,0x8c5353535522525c,0x292922a08c00c1df,0xe1b3b2e13b2e10e,0x2e13b1e11c1df3e1,0x55b9b55b555b3b3b,0x90df5b74fdc5b55b,0x59b1e18b5b8b5b7d,0xb59b759bd8f5759b,0x3e11e575570e1b59,0x2c1df6e15d78c715,0xbb30c3bb30c33e9b,0x90df8dc5f4d8d1e3,0xb119b4d8d4d8d4de,0xb331b33b31b33b39,0x41e39b116e9b0e39,0xe33c1df39340e363,0xe31b33b33b31b390,0x94f0e312e3db1df3,0xb119b11f94f4c1df,0xb9b9b15c1df19b9,0xb0c9bbb0bbb9b0c,0xe13b9b1b0b1b9b3b,0xb49b9b0b69b40b0,0xb99b9b0b6c1df9b9,0xb9b3b13b3b9b11b0,0xf6c50b0b53e9b1b9,0xcf90df8cf84fc80d,0x19bab8cff90dfab6,0xf1e9b0b9b0b9b9b1,0xb50b59b115e9b3b,0xb0c1df5eb1df0b5,0xc3dab0b150e19b9b,0xc1df19b9b119bab6,0x5bfb5b77229b9b17,0x23b23b271c81c8fb,0xdf8c79c58c57271e,0x40e27223d8c8c4c1,0xb111b29292272747,0x9b9b611011609b01,0x9bbb9bbb9b0c9b22,0x9b3b71b71b73b70c,0xe130e9b8c1df9b3,0xb11b790e9ba9b99b,0xe71e63e9b1b73b13,0x9b771e9b71171e63,0x1ea2e71171e9b0e7,0x771a1771e13e7117,0x8b5b8b5b225b225b,0xb70a0df5b37fdc5b,0x1e11c2e15b125b25,0x10e1b4e2871df3e2,0xbbb1df7113b0e13b,0x1df10e2fb1df2276,0x21e1517c1df2e15c,0xe192e1a2e101271e,0xb10e1b9c1df12191,0xb0c9b9113b0e1993,0x1b2920c9bbb9bbb9,0xbac1df9b39b921b2,0x140e9b69b49b30e9,0x2923b213b199220e,0x5fac7cac7cac7c3e,0x19b1e2ac1a0df7cd,0x22118e2e8f3e29b1,0x9b1e29ccb1df9cec,0x9b1e29b2c1df119b,0x2119c1df12129b11,0x838833e855f51e82,0xb80c80c8bb5bb80c,0xe4331e5335e83e4b,0xb5333b5335e75e08,0x4737303030e45443,0x792e090443b43b0e,0x33e05e41b717171b,0x3e40e8bc1df88388,0xe4cc1df4453535e8,0x71e01e4737303030,0xe40e85883e05e41e,0xcc1df45449e81e33,0x71e050b0b51e31e4,0xc1dfdc1df443441e,0x3e01e71e05e38e4e,0xe60c6bb5cbb5c0c6,0xb2c3b54db4db3b50,0xcfcdb92c3b530e63,0x1db1b2c9db5b1df2,0xcfc6fc5c61bdb12c,0x66fc6fc665c65c65,0xe7f555c65c65c65c,0x2c52c52c1e655fc5,0xb5db5db6652c52c5,0x6fc6fc6fcdb5db5d,0xca0d1dffc1dfa6fc,0x3e40e353e31d1df9,0x81e36685c685e30c,0x61e378680868680b,0xe47557055060b0b,0x760b7060b04e3a33,0xb0b2b2bdba70a6b0,0xb81c1d0b1d002b0,0xb20dbdb0b0bdb5c8,0xa0303db0b0b5db20,0xb4b0e039f03030e0,0x60b040404330b4b0,0x99493d1df00b0990,0xb4b0b4b9904040e0,0xb7004d1df4b0330,0xb3e00e2ba2b2b74b,0xb0b2b1e02b0b0b2,0xb0b2db0e0a002e2b,0xbdb0b0bdb1e0db20,0xe042e0a004bdb9c4,0x94090a0093e0a040,0xb4b0b4b904009,0x6d1df5d1df0e039f,0x835c30b4b0b4b1e0,0x3030034304335353,0x1d0032b2b35573ab,0x52520535531c1d1c,0xb30339f0330302e3,0x8cab3c900933ab3a,0x4353532b32b3003c,0xb3ab3039f1e04030,0xe2b3e052b2ba2b5a,0x250e0a001e2b1e01,0xa0df5cc51e0a25ab,0xaaba90e096e00e35,0xb0b5b77dcdb3e0ab,0xb9b7db5c80b8fb5,0xe7373db0b0b5db0b,0x74330e73773ab0b0,0x70bab0bab60b7474,0x1b1b41b110b11b1b,0xb07ab1b1b7414117,0x35353835c0e3ab00,0x573034b377343743,0x59b75fb5bfb5b775,0x1e34b7370e37559b,0xb111b4b8c4b5d337,0xb1e65c6677d1df1,0xc0bbb0b0c67e060b,0xdb0b0bdb1e6bb60,0xbfc63b0b60b3b65e,0x4b0b4b8e04bdb8c4,0x1b63e063e063e00b,0xbb5c0c61b0b1610b,0x7baab3b7b0c6bb5c,0x4040903bab5b1df,0x1b7b0609030e0909,0xb6a5c61b7b17b17b,0xe05c5e05c65c65c2,0x1dfababfc5c65c60,0xc7b0e04b1df3e0d5,0xe03d1df3e07b8c8,0x8d1dfae07b8cab7b,0xb1e65c661e09d1df,0x10c2e11e63e760b0,0xdb0b0bdbbb10c1bb,0x3b2e1abdb8cab1e7,0xb0bab1e7fc13b0e1,0x172e11e7172e10ba,0x680e1a190e19173e,0x437434435fc4b586,0x765c70b0a4b01b77,0x7fcfc662d7672e67,0x776770ba4b0e760e,0x7a0e7110b768c65d,0x13b10c1bb1bb10c1,0x1411b13b0e1ad1df,0x911b131711b11b14,0x5c60e190e1bd1df1,0xe75c65c65cdc602f,0xb4b6b72e15c65c63,0xe15d8c8c5d1e76b4,0x72e14b8c4b5d2e72,0xb002ba72e172e12e,0x5c872b2b7fb5bfb5,0xdf7fc1df2a20a5c8,0xd1df51cf57c8fbb1,0x5d1df04b0e06b00c,0xb30b377d1dfab700,0xa099004043e06b00,0x11ab1b1b798d1df0,0xdfdd1dfa1b1b711a,0xe06a0b11a110bed1,0x4e2ba2b2b0070771,0xb5b2b1c2b5b2b3e0,0xbabc8f1e2b1e01c2,0xab2a0e0a00e51dfa,0xc8f1e00d1dfa2aba,0x1e00e1dfc8ffd1df,0x6d1df04d1df4e0a,0xab2e1dfab1e1df1e,0x1df0a0e0999e0a00,0xb1a1ab3e1dfa909d,0xe71b71e0ae700aa,0x4e2ba2b2b070771b,0xb5b2bfb2b5b2b3e0,0x9c4b4b9c1e0fb2,0x1dfa24ba4b2a0e0a,0xe092e0aae0a5e01d,0xb5c0c65c5655c692,0xc66365c3bb5c0c6b,0xc65c65c65c66fc6f,0x36e51e6533552e35,0x51e63b5433b53b54,0x51b590e52cf5953b,0x53535535631b5151,0x66c66c66c66c5353,0x5e1dfeba4e1df4ca,0xe0365c35c2b6a5c6,0x6bb5c0c6bb5c0c67,0xb5055e035535c65c,0xb58c5aa3b52cf7b3,0x3904303303303037,0xe094e07b38c3904,0xf6e1df0e00e33e09,0x7b17b1b7b1e07e1d,0xc3bb3bb30c31b7b1,0x302e33b0e3533b30,0x5c661b0e3131b303,0x1e31e67e01e30e6,0x36363be09e31e55e,0x3e35d38c370e3535,0x5768687765c1b737,0x734340e36c70e32e,0x333c06b076b74747,0x365c35cdc613f5c6,0xb10c2e15c65c63e7,0xc51e73553bb10c1b,0x3b0e13b2e1715d58,0x5d38c373738e1df1,0x1b1431b143133133,0x11b0e11b172e11e7,0xe1df190e19172e17,0x30c3bb3bb30c1e39,0x39372e33b0e3533b,0x30e65c6613390e3a,0xe71e31e11e63e71e,0x6e11e79e31e11e51,0xe353e3ec1df4347,0x5885e439e45e30e4,0x71e01e35e81e30e8,0x531d31c33e05e31e,0x8c3003930900e323,0x5c80032b2b3554b3,0x3a0331e535535c8,0x4046c36c30302e3,0xb6b700ae1df6b033,0xa02535232b32b376,0x6c36c30e09030930,0x5e2b7e052b2ba2b5,0x5cc5be1df56c55e0,0xe32e040042e0eb,0xb1e0de1dfce1df0e,0x9343949336ceb6ce,0x32ae303342e346e3,0xe03e51e392e39303,0xb3be01e55e01e2b7,0x8c370e39b3535b3f,0x77557731b311bab3,0x36c70e31e55c85c8,0x6b076b74747372e,0xb4c25bfbfb5b333c,0x6e1df06b906b0026,0x16b116b1b1b79900,0x13116b36b31b1b71,0x7002baee1df6b6b3,0x6b6b75c85c872b2b,0xf06b006b04c56b57,0x36b376b6b700ce1d,0xe066b0404043e06b,0xb1c2b5b2b0070771,0x4e1dfa26b5b2b1c2,0xf0a0900a1e02aa6b,0xb16ba6b991e07e1d,0x2ba2b2bfe1df6b16,0xb3d3d6b1e2b7e04e,0xa0e04c6b6b4c5e06,0xe0de1df0ae1df2e0,0x71b7700a8e01e6b1,0x5b2b072e0be71b0e,0xa23c5b2bfb2bfb2b,0xa1e02aa3c5e1df,0xe04e2ba2b2b92e09,0xae0a8e03cebeb3c7,0x1dfbb80c1e890f88,0x1e8bb80c80c8bb0f,0xf5d4f550e45e83e4,0xb3b53e73e03e4590,0x43b0e43b590fdb6d,0x7171b792e090443b,0x5e41e71e01e41b71,0xd0b0b2c6c6c223e0,0x3e26c221c1d0b1d0,0xb226c0b0b276f0b,0xc00b06c0b0b6c3e2,0x1f1df4b250b20b26,0xb4b0b4b0b4b3b1e2,0x20b1d1c1c1d0b4b0,0x3290adb02320e923,0xf224b8cdb4b3b229,0x20ddbdb2c8a0dfac,0xfdb0e276f0b4e20b,0xbdbe0f0e2522be1d,0x4f1df9c2523f1dfd,0xdb0c2cdb9cdb9c22,0x2276f20cdbbb2cbb,0xb42c3b229299223b,0x9230e2924db62c6d,0xe21bdb12c1db1b2c,0x2ca9f0d2c5dbdb53,0x2c0d2c1e20d8a0df,0xdb500fe2f7f0e20d,0xc1e2db5db51e2db5,0xe33e29ce0f5f1df9,0xdf330c0e91e30e95,0x1e3251d5520e36f1,0x1d0aa0df1d06f2b0,0xe33c1d4d1d4d1d0b,0x5252520b20250321,0xb01e30e90e339f33,0x4b0b3c3c08c06c00,0x5b0b5b6c6cdbdb0b,0x9b0bdb1c1d0b1dfb,0x6c0bdb20b2db0b0b,0xe0b34b30e0b3ab3,0xab336c00b06c70b7,0xb90b94b4b7f1df4b,0xb1b0b8f1df0b7b90,0x110b91b91b110b11,0xd31c0e31b1b0b919,0xb993034b0e323531,0x550b330f4b390e34,0x9b53fb5bfb5bebeb,0x4b34b1e34b0e59b5,0xb8c33eb74b74b0e3,0xe10b1b4b4b9f1df4,0xb6002bdb1b1b0b0,0xbdb1c1d0b1d5c0b,0xe0db20b2db0b0bdb,0xb00b060b8e00b1,0xaf1df4b03d1df0b,0xb0b4b0b4b0b4b41e,0x2a6c21d1c1c1d0b4,0x930900b39909030,0xb002ba4b8c8c4b40,0xda0df5c65c669f02,0xb3f1df6c6cfc0a6c,0xe060b4e06c1e0a00,0xcf1dfeb06c04b1,0xb6bb60c66ceb6ceb,0x3b0e6fc63b60c6b,0x30e0900604090904,0x5c661b616161b690,0xe62e069f062e04e6,0xc4e0600fc6c6cfc1,0xceb6ceb4e06001ef,0xfb8002ba3e068e06,0xbeb6d1c1d1c1dfb8,0xeb28c25f1df9b8c9,0x40b30b30e08c1e0,0xf8c08c04b04b1e04,0x1b111b090900df1d,0x770b118c110b778c,0x0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w1,w2,w27,w46,w145,w134],[w0,w1,w2,w27,w46,w134],[w0,w1,w2,w27,w36,w46,w145,w149],[w0,w1,w2,w27,w36,w145,w149],[w170,w0,w1,w2,w27,w36,w46,w145],[w170,w0,w1,w2,w27,w36,w145],[w0,w1,w44,w2,w27,w36,w145],[w39,w0,w1,w2,w27,w299,w36,w145],[w0,w1,w2,w27,w299,w36,w145],[w39,w0,w1,w2,w27,w36,w145,w171],[w0,w1,w2,w27,w36,w145,w171],[w173,w0,w1,w2,w27,w36,w145],[w39,w0,w1,w2,w27,w36,w145,w172],[w39,w0,w1,w2,w27,w36,w145,w268],[w180,w0,w1,w2,w27,w36,w145,w172],[w180,w0,w1,w2,w27,w36,w145],[w156,w0,w1,w2,w27,w36,w172],[w0,w1,w2,w27,w36,w53,w145,w172],[w222,w0,w1,w2,w27,w36,w145,w172],[w222,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w172,w134],[w146,w0,w1,w2,w27,w36,w145,w172],[w146,w0,w1,w2,w27,w36,w145],[w0,w1,w181,w2,w27,w36,w145],[w156,w0,w1,w2,w27,w300,w36,w145],[w0,w1,w2,w27,w300,w36,w145],[w156,w0,w1,w2,w27,w36,w147,w145],[w0,w1,w2,w27,w36,w147,w145],[w156,w0,w1,w2,w27,w36,w53,w145],[w156,w0,w1,w2,w27,w36,w134],[w0,w1,w2,w27,w36,w145,w270],[w0,w1,w235,w2,w27,w36,w145],[w0,w1,w2,w216,w27,w36,w145],[w0,w1,w301,w2,w27,w36,w145],[w137,w0,w1,w2,w27,w134],[w0,w1,w2,w27,w36,w268,w134],[w0,w1,w236,w2,w27,w36,w145],[w0,w1,w2,w223,w27,w36,w145],[w0,w1,w302,w2,w27,w36,w145],[w162,w0,w1,w2,w27,w36,w145,w134],[w162,w0,w1,w2,w27,w36,w145],[w0,w1,w129,w2,w27,w36,w145,w134],[w0,w1,w129,w2,w27,w36,w145],[w144,w0,w1,w2,w27,w36,w145,w134],[w144,w0,w1,w2,w27,w36,w145],[w165,w0,w1,w2,w27,w36,w145,w134],[w165,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w134,w182],[w162,w0,w1,w2,w27,w36,w134],[w0,w1,w129,w2,w27,w36,w134],[w0,w1,w2,w27,w36,w134,w149],[w173,w0,w1,w2,w27,w36,w134],[w144,w0,w1,w2,w27,w36,w134],[w0,w1,w2,w27,w36,w134,w270],[w165,w0,w1,w2,w27,w36,w134]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 388) (nx := stop_x_7) (decHints stop_P 4494 [0xd2fa0df1d52f60f2,0xf1d16f2b06b1d4b1,0x1d60f1d4b1d0fa0d,0x60f4b1d1d60f8c1d,0xb224b2260f1d7b1d,0xc229c24b202cbf06,0x27b2cd4b22fb1df8,0xe1df6b5d1df4b04c,0x7f1df4bcd4b0e90c,0xdf36bcd4b9f1df4b,0xff1df4b37b4bef1,0xdf1df8c00eb004b0,0xcd4bcc07b0cd4b00,0x102df4b002df4b1b,0x1b1bcd7b1b1bcd4b,0x60f20e91b4b37b4b,0x60f1d2fa0df1d12f,0xdf1db9f2b060f1d,0xf1d60f1d60f1d0fa,0x4f2208f2260f1d60,0xdf21f1df202e6f0f,0x302df2202df24f1,0xfae1df6d1df4d1df,0x2df402df0e90de1d,0x2df602df002df50,0xf00af1df00802df7,0xa02df0902df0cf1d,0x2df002df1bb02df,0xbbc6c6cdbdb1bcd6,0xc1d0b1d0b1d8b0b0,0xb0bdb0bdb03f0b1,0x7b0b6c0bdb20b2db,0x6c0b0b6c50f5e0b,0xbc02df0b6c00b00b,0x4b4b002df4b7b0b7,0xbcd4b0b8f1df0b7b,0xbdb0b4b1b0e0b110,0xb6b8b7b0dfbc81f8,0xdfbc26f8b6c8b0b0,0x2e18b7b8bab8b7b0,0xb1bb10c1bb10c10c,0xdbdbfdbdb0b0bdbb,0x13b2e1ab7b7bab6c,0x6b0b6bd02df13b0e,0x2e1cd10b7b0bab0b,0x42e1ab7b7bab150f,0xe1e02df16140e141,0x1c1d1e18b0df1cd2,0xb0399328c4b21d1c,0xb9334b4b994b08c4,0xbeb9c9c0b0b1b4b4,0xb2d4b9c8b4b8bbce,0xb4beb4b4b8c9c4b4,0xb4b4beb0b0b1e4b7,0x4b102df4b7b4b7be,0x10c1cd4b0b110b0e,0x2df13b10c1bb1bb,0x1b191911b13b0e1f,0x31e2f19140e16141,0xdfbc23f8b2d0e191,0xbbc8b4b8b6b8b9b0,0xb5d8b9b0dfbc47f8,0x6b4b4b6b1e18b7b8,0xb7b5deb2d691df2d,0x4b6b4b6bcd2e15d7,0xb5dcd2e14b7b4b5d,0xc53e2cd6e15d7b7,0xd2c3553bb50c5bb5,0x1e20dab0df2c57f0,0xe2321e30d2c0d2c,0xb29923ae209f2233,0x245656545933b223,0x31b515151b592e29,0x3d1e253532323535,0x35c33e2bb0df3d4c,0xb30340305e353536,0x1c1d1c1d0055ab3a,0x390e30352520553,0x9009003301e39390,0xe65c66003c8cab3c,0xc6bb60c63e036630,0x35531e61e0bb60,0xfc63b0e63b60e06,0x93033033fc5fc51e,0xab3ab30303409340,0x161b692e098e00e3,0x53ab38b33e01b616,0x1df7b3ab3ab0e353,0x3d551b3c33c3e36f,0x5252531c1d1c1d3d,0xab03939337b1e3ab,0x5333c97b93c7b3c0,0x8b35cb0dfbc62f8b,0xb0dfbcbcf8bbc3ab,0xc2e18b7b8bab8bc,0xdf53553bb10c1bb1,0xb2e1ab57b5ec5991,0x3ab3012df13b0e13,0x1fab36f1df7b3ab,0x1b1931b193133133,0x40e142e1ab7b7bab,0xf190e19101f2e161,0x3bb3bb30c1e38b0d,0x41e33b0e3533b30c,0xe5133e2f3340e363,0xdf8db4f8b8d1e33,0x31e18b7b8b8d8beb,0x7b5dde352e15e51e,0x5b3fb321f6e15d7b,0x30b373ab0e39b353,0x50f3c31b0e311b1b,0x531c1d1c1d3d3d55,0x3c0e3ab1e3ab5252,0x7b93cab3c0ab03c3,0xc4c9b8fbfb8333c9,0x111b08c4004009b8,0x77ab31311ab3731b,0xd6b1c1d1c1d002ba,0xb3008c0e04c28c26,0x9003c03c0e0ab3a,0xb3115bfbfb5b0e09,0x3cdb3c73cdb731b1,0xbdb3b19b1b311bab,0xb0b3c113c10f67fd,0xc19b0e153e19b110,0x113c113c3c13c113,0xcdbbb3cbbdb0c3c5,0xb1b9b1b3c3b50e10,0xc4db63c6db43c3b9,0xdb3cf3c112dfdb93,0xc9b3b9b30e13b9b9,0xdbdb59b00f2c00f2,0xd2c0df2cc9f0d2c5,0xb9b119b0d2c0d2c0,0xb2c9b500f9be4f59,0x1e19b2c9b2c9b2c9,0x9bdb5db5db5db59b,0xdf212df6d9b5115,0x2df19b9b119b6df7,0x30e1b5e370f9b131,0xc0e1b0e3412df3e,0xfdc5b1e3555b555b,0x5b8b5b73c0df5bb3,0x11e575571e31e18b,0xab78c70e1b5e352e,0xb77dc22f512df6e1,0xc9b1c81c8fb5bfb5,0xb3212df28c2ec9b8,0xab7ab3e78c770b30,0xb7b97b978c0e7474,0x611011603c01b111,0x9b5bfbfb5b8c763c,0x3c1131b1b39b3c6c,0xf4171b311bab3c8c,0xc113c5c11677dc33,0x711ab7170e1770b3,0x60c6113c113c74e1,0xe6fc63b60c6bb6bb,0xe1471b71b7473b0,0x730e11b790e6a696,0x71e63e74e65c661b,0xfc1e73c6c6c3c711,0x6c3c0e760e71171e,0x71e1763e71176c3c,0xf5b91f8b5b771a17,0x5b8b5b8b5b8b4c0d,0xb5b74c0df5bd9fdc,0x1e11c2e15b18b5b8,0xb72debf76babab6b,0x12df2e121ab8c8ca,0xdfabab76bab71e13,0x310e1b01fabab7f1,0x78c7711311612df1,0x1e192e1a2e101ab7,0x10e1b712df101f19,0xfbfb5b91130e1991,0x31b1b39b3cab9b5b,0x111b1b3c1173cab7,0xecec6d6d913c1b33,0xb0b3c113c3c113c,0xe13c113c13c0e13c,0xc3c512df5e13c3c1,0xb3c0cabbb3cbbab0,0xbab3cf3c812dfab3,0xc93c1b3c1b3c93c3,0x3c0e14ab63c6ab43,0x3c3912df0e19901f,0xb0df10f72f9cf6d9,0x9cfec3cabab3c6d8,0xbabec8b0df10fccf,0xbab3c3c113cab7b7,0xabec6de91dfec3ca,0xab3c3c113cab7b7b,0xb3c8f1df7b3cab3c,0x2df11fb0df3c01fa,0x113cab7b7bab3c51,0x11712df101f13c3c,0x50c59b1e59b01f3c,0xd2c3553bb50c5bb,0xd2c0d6c0df2cdcf,0x9b52e39b119b0d2c,0x9b559bf91df59b33,0xb51b39b1e19b59b5,0x456565451b33b9b3,0x3b9b90e59b1df595,0x3535353533b9b1e1,0xb6deba12dfeb9b31,0x9b1b12df19b9b119,0x75e35353635c3f0f,0xb7755134b34b3473,0x159b59b75fb5bfb5,0x113311e31b31b337,0x711b111b4b8c4b5d,0xc63e736630e65c66,0x1171e6bb60c6bb60,0xe63b60e767735537,0x7117fc5fc5fc63b0,0x471b3471b3733733,0x2e70e373134b34b3,0x11b796a0e69671e1,0xb34b3771a171b71e,0x3e34b34b0e353534,0xb55412df1394b34b,0x9b59bfb5bfb5bebe,0xb711e31b31b33515,0x1e11b4b1e1335d74,0xe2f75fe2f51b1b4b,0xfe2feb34b4b35e2f,0x7b7b5debe2fe2fe9,0x5d0c4bbb4b0c5d5d,0x1df535534b114bbb,0x4b3b55d57b5eb52a,0x5c12df5d3b59b1df,0xb34b3cd4b11c1df1,0x394b1b34b334b334,0xd4b3412df1394b1b,0xb64b45d5d7b7b5dc,0x4b0e34b114b65d44,0xcd4b11d12df121f1,0xcd4b0e1e12df194b,0x8ca12df281c1c899,0x30397b7b94774772,0x3f78c004b363664b,0xc9bfb5bfb5b77dc4,0xc74b34b378cec9b8,0x1b78c775d75d2e78,0xe15b0e11c0e11b11,0xe10e1b20e1b12df0,0x2df21f119100e1a0,0x5b994e191991e1d1,0x5b8b8c0df5b82f8b,0xf5bf9fdc5b8b5b8b,0x1e18b5b8b5b78c0d,0x2d3a1df76b2d4c6b,0x12df2e15d8c8c5d7,0xdf8c5d76b7d1df7f,0x2df3e121f5d8c9f1,0x1b1e15d778c77102,0xc2e17e04e65c660e,0x2dfc6bbb10c1bb10,0x13b0e13b2e15e06b,0xdf130e132e15e0fc,0x3e102e1013e0122,0xbb80c1e82881e101,0x41e8bb80c80c8bba,0xe218f220e45e83e,0x2c3a0e27223e03e4,0x43b49432c222dfaa,0x7171b792e090943b,0x2e41e71e01e41b71,0x80c5e8a883e01e40,0xdb5e83e4bb80c8bb,0xb0ba0b3bdbdb0b0b,0xe71e01e4322dfdb3,0x92e4941e73e06e41,0x1b717171b792e090,0x81e0422df70e05e4,0xb30c3bb30c30e858,0x3533b35e83e41e3b,0xe41e71e01e43e33b,0xb390e3039392e491,0xe30333e41b0e3131,0xe0422df00fe05e44,0xf2b21b0e01b00e90,0x2b1d2b1d22b1d92,0xf286f22b1d2b1d3e,0x22df2522df21e0ea,0xdf822df722df1e06,0xb22df2e0a22df922,0xb2b5b2b2b5ba2b5b,0x5b05b005b005b2b5,0xd4c6b1e172e15b10,0x1e172e1215e06b2,0x72e1710e0df1df3e,0x40e1410e1b3e01e1,0x1b710190e19190e1,0xf8891140e199410e,0xbc22dfbb80c1e85c,0x3e41e8bb80c80c8b,0x8af2c9b0e48112e8,0xe173e03e42c5cf9b,0xdf2d941df2c32d71,0x43b43b41b432cd22,0xb71e13b792e0901b,0x105e471171e01e43,0xb80c5e853f880010,0x8112e83e4bb80c8b,0x78fdb0b841df0bdb,0xb3b0b941df0b3bdb,0x71171e01e4e22dfd,0xe41b471e173e06e4,0x71e11b792e0901b2,0xe85880010105e41b,0x1e3bb30c3bb30c30,0xb3533b38112e83e4,0x171e01e40e351e33,0x3931b2e41b1e471,0xe41b0e3131b390e3,0x105e40e312e30333,0x6b115bfbfb5b0010,0x1b1b90a2d06b4c2d,0xb1b29919911b1b29,0xc0df121df223b121,0xe20d112cac117cd,0xc114c24c3e1223e1,0xb0fcc0df24c114c4,0x2032df11b0f15f11,0xd0c2c0e1215f1211,0x2c0e10c2dbb2cbb2,0x32d9af2c132df2d3,0xb29242d62c62d42c,0x29199213b2921b21,0x2c0d2c0d2c3e23b2,0xe20ddc0df2c0af0d,0x2120e1de29b119b1,0xb1e2b0f4ccd1df4c,0x1e29bf12df1115f9,0x4c4c2212129b119b,0x9d25f1affb5bfb5b,0xb24c24d118d19f11,0x4c1154c114c6b4c6,0x6b0e1b6b906ba011,0x6b9919911b1b6b99,0xdf7b6b50f16b1b1b,0xe16b3e16b6b7bef1,0xadec0df30f6b3130,0x9d332df11ad19f11,0xe50e13c19f130f11,0x1e3bb30c3bb30c33,0x8d4d25f8d77f4d8d,0x33b33c113c4d8d4d,0x516e50e351e33b35,0x39340e36341e3551,0x331b39331b31b1b3,0xe330f4e31b339399,0xadad9d1e3612df14,0xc130f13c3c113c9d,0xc6b25bfbfb5b30f3,0xb1b994b0a6b01124,0x19911b1bab91b1b4,0x4c4c316b1b1b6b99,0x1dd41f11dd4cf36f,0xdb4c114c6b4c41f1,0xb7bff1df7b4b4c11,0xbeb3e16bab3e16b4,0x32df116cf2f113de,0xe14bf2f150f11ab5,0xc6bbb0bbb6b0c0b0,0xaf0b632dfdb3b0b0,0xb66b40b0e13bdb9,0xb1b0b1bab90b46b6,0x4b919950f11b0b9a,0xfdde3f41fdb1bf2f,0x1f6c6b0b0b6bdb4c,0xdddab6c4cfddecf4,0x1df0bdb4b114babd,0xba1dfdbfafdb0ba4,0x14babdb59fab6cdb,0xf0bab0b6b0b6b4b1,0xe1f2f4b0b50fab50,0xb6c3dab0b1022df0,0x4b150f14b4b114ba,0x2aec25bfbfb5b50f,0xe1b79116baec6b,0x1b09919911b1b099,0x29f02b002ba4101b,0xc71170a5c1167117,0x170cc6b0032df11f,0xe0532df11332df71,0x101103e1003e1071,0xc6bb6bb60c60e107,0xf6363b0e6fc63b60,0xb70900e130e6832d,0x99011b09001b01b1,0x2e04e65c661b0091,0x1efc71172e029f06,0xe061e071174e0600,0x100100e17e071172,0xc8bbc8b6b3e20010,0x28b932dfbc2af8bb,0xf3e21c2e15b2e11e,0x6b123e1214e2ea1d,0x202df22ec6bfd1df,0x32df2e1a32df10e2,0x22df1e2c32df2e1b,0x121121a2e102e125,0x1c2d5b7c0e19c1df,0x88f4c0e15b2d1cac,0xdf2d96f4cd32df2d,0xaf32dfa2d0b0fe32,0x6e2921b21b29202d,0xc3afac7cac7cac7c,0xc117c1e2acdc0df7,0xe1df4c120e1de2a,0xc0e2302df22b0f4c,0x24c142df11042df4,0x2df11b0f2622df1e,0xdf3f25f4c15f2224,0xd1c25f5b6b4c25f9,0x6b9d25f6b1c6b5b9,0x9dad25f9d4afad9d,0x42df4c26b25f112e,0xaaf4c6b88f6b24c3,0x4cfa1df4c0bf6b4c,0xdf14c9d4c11f4cad,0x6b0e1042df4c1a32,0x96b0ada6ba442df0,0x1b6b1b1b542df30f,0xf642df6b9930f9d,0xf6bad6b1e1df6b5,0x6b502df30f402df3,0xf1742df130f9d30f,0xf9d642df6b11842d,0x1ad9d722dfadad30,0xd19f30f30f942df1,0xb8ba42dfbc63f8b2,0xbcfcf8bbc8bab8b6,0x18b7b8bab8bb42df,0xc0f11c2e11d15b2e,0xd0b1df2d6babab6b,0x122e1ab7b7babec2,0xbab6bab6bc42df2e,0x101fab7b002df7ba,0xf2e1842df1742df,0x822df7b7b01fab15,0x2df1a2e10102e1ab,0x712df101f11cd1d4,0x2df0e15b0e11c3e1,0x1a0e130f1120e1e4,0xe1d12df21f1100e,0x8bf42dfbc85f8b2d,0x21df8bbc8bbc8b6b,0x7b8b5d8b052dfbcb,0xf2d6b2d4c6b1e18b,0x5d7b7b5dec2d1b1d,0xb2e1df6b142df2e1,0x5d7b602df7b5dec6,0x1f5d1152df2e121f,0xf2e15d922df7b7b2,0xb1cab1c6b5bab121,0xfab252df6b2ab5b6,0xaba6b0ab0e126b96,0xb1bab9950fab06ba,0x2df6b9ab1b1bf2fa,0xfdd73f41f4c30f64,0x1f3d6babab6b4c4c,0xdab3d4cfddc21df4,0xab6b41f11ddabddd,0xdf3d98f6babd41df,0xab4c59fab3d4c2b1,0xeab6bab6b4c114c,0xfab802df50f702df,0xe1642df6b50fab50,0x3d3d50fab1152df0,0x352df113daba22df,0x2ba2b2bf2f50f50f,0xb1c2e15b2e17e04e,0xe122e15e06b2d4c6,0xe0902df3e0452df2,0x52df2e1552df2e10,0x1101103e1013e06,0xc2b1c2b5b2b0e171,0xea752dfa2a5b2b1,0x52df0ea852df0ea2,0x1b01b1ba0900e19,0x4e2ba2b2b0e0990,0xb112b2e029f02b2e,0xa00a8fb6f38fb6f2,0x1e0242df11b6f4e0,0x42df0e0a02df0e0a,0xb22df4e0352df119,0x700100e10e0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 215 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w1,w4,w2,w27,w36,w145],[w1,w2,w27,w34,w36,w145],[w0,w1,w2,w16,w27,w36,w145],[w26,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w79,w36,w145],[w95,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w45,w145],[w0,w1,w2,w27,w36,w145,w157],[w0,w1,w32,w2,w27,w36,w145],[w0,w1,w2,w27,w203,w36,w145],[w96,w0,w1,w2,w27,w36,w145],[w33,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w46,w145],[w39,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w145,w172],[w156,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w53,w145],[w137,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w145,w268],[w286,w0,w1,w2,w27,w36,w145],[w0,w1,w2,w27,w36,w145,w134],[w0,w1,w2,w27,w36,w134],[w219,w0,w1,w2,w27,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 215) (nx := stop_x_8) (decHints stop_P 1900 [0xbe1f5ebbde3b0e0c,0x271f61ff1f51f6eb,0x2f55f80f242f31f,0x2f80f252f13f280f,0xf262f23f280f81f1,0x1fd0f33fd0f22f80,0x75f2ebb4d0f72f49,0x7d0f82f70d0f43f0,0xe3f01ebb453f92f4,0xe0c785f63f70f3f,0x73f05ebb74740404,0x1fcb3e3b83f70a1f,0xccbbbd1f0ccb5cbd,0xdfcb33fd1fcbbb50,0xcb2cbd1fcbd1f560,0xbb1f3e3bd1fcbd1f,0xe3b95f3b3bb1f3b3,0x52504f227f5c1f5b,0x5a4fa5f45f0f593f,0x5a2fb5f92414f99f,0xf5b2f24f1b592a3f,0xf2c2f44f21bf0f34,0xfd2f2f0f64f54ff0,0xb32f0c3c5ff0f274,0xe3bb1f3b0ccbbb3b,0xacfd5f337f84f431,0x39216f306fa9f934,0xb70f47f326fb9f1b,0x2fcb3cb32f33e3b1,0xcb32fb70dfcb91f3,0x32fcb32fcb2cb32f,0x357f3ce3bb1f0e3b,0xf367f323b4f3bcf,0xfd9f70f2b3fc9f27,0x70f2e9fdcf270fcc,0xf845c85c83e3bf9f,0xfbb60c84680df872,0xc680df0c8bb121d,0xb3b785c8085c8bb6,0x3b43b3b46e3b95f3,0xe3b1af2e3b0af3b,0x2afecf36f4677f64,0xf04af3afd5f6a4f6,0xafc21df70b21dffc,0x74742040240e3b75,0x61b79087fac4f690,0x1b7231df131df6af,0x40c446f70a7f97f0,0x3b0c0c44bb4bbbb4,0x6f0e4631df0e43b4,0x1b490e404940e3b5,0xe41e83e3b1b0e474,0xf448e3b44e3b5e83,0x2e41e71e00e4831d,0xbaccb3e3b3e01e40,0x790dfcb43f2b0acc,0x20ccbbb20ccb1e90,0xaf3e3baccbaccbbb,0xe3b2e93b1e90e3b0,0xf0e21e9066fb7f01,0x7fc7f9bf2216f2a2,0x240c4f2401e99bfd,0x3e93b999bf0e7f02,0x3e3b1b0e2d4f21b2,0x5bc90df5bc90df5b,0xf5b7c90df5b82fdc,0x10c5b1e1b25bc90d,0x1af3e3bbb9b0c1bb,0xf7f71b3b3b1bae3b,0x1e1b276fe4f2708f,0xb2f1441df9b1b7af,0xb2786f218f9b47f1,0x8af9b416af1471e1,0x1920e1b841df1b1b,0xe3b941df9b91d4f,0xb4bb40c40e851f88,0xe43883bb40c40c4b,0xaf4a41df43b45e83,0x1e43553443b43b49,0x1e42a0df441e71e0,0xb0e4741b490e4049,0x737303032e4aaf41,0xdf8f1f5c83e05e4,0x892f845c85c85c3a,0x60c8bb60c843a0df,0x1ffc785c8085c8bb,0x1df4677f6457ffcc,0xffc3b6a4f63bfc83,0xcf7f70fcb7f0d41d,0xf02e428f64aaf47f,0x251df151df38f96,0xdf67451df351df7,0x6907474040428f2a,0x58f61b790bafa48f,0xfcaf01b7951df68f,0x3bb60c3daf70b51d,0xf3d51df53b30c8bb,0xa0df28f60e43b5d5,0x390f4f3e51dfa933,0xb778f3161dfeaf1b,0x35c2a0df861f5c81,0x42a0df853f84385c,0x643553785c8085c8,0x447508f70566f046,0xffaf34361df428f6,0x4730bf30661df388,0x70a8f98f07474040,0x4bb4bbbb440c4a6f,0xe4b61df43b40c0c4,0x491e43a0df443b0,0x881b0e4741b490e4,0xf90f5e83e44e871f,0xe436f44bcf90f27,0x4361df2e41e71e0,0xf03f23e05e41e71e,0xd03f1d27a0df1d31,0xa0df1de3f2b003f1,0x1dbb03f0c1d1e907,0x3f1d03f1dbb03f0c,0x2fcf0b4f2204f220,0x2a2fc61df3b21e90,0xd2e4f21bfd61df3b,0x9088ffaf38f96f0c,0xc6f2bfcd2e905f1e,0xf4048fb8f401e9cd,0xcd0d8f0471df371d,0xe94bf3bf0e905f99,0x1dfe8f871df1bcd1,0xbf6f0c31bcd5bfa7,0x71df53b30c1dbb3b,0x1df430e93b216f3c,0x5f940f4f3e71dfd7,0xbf3081df6bf1b390,0xd42ff6f21bfb0df7,0xb031df6f320c0df1,0xd1e900c0df1df3f2,0x322523f6f1df6f1,0xf276f21e902b21df,0x3251df151df3fb0d,0x30e905f0e90661df,0xf01e9fb0df3281df,0xf5b3e9fb0df0381d,0xb00f1c0df5b55f35,0x63fdc5b35f5b35f5,0xf5b35f5b71c0df5b,0xc1bb10c5b1e1b35,0x7f00f93f00fbb35f,0x7f00f700fc21df76,0x3b00f1e1b01f00fc,0x7581df8bf3b1b2f1,0xf2bf01f70bf351df,0x1bf8f1e1b01f281d,0x1e1b01f7781df72e,0x981dfabf4158f147,0x1901f0e1bbbf1b1b,0xbc81dfb81df91e8f,0xb3bb07f0c3f8f1b1,0x47f3d6f53b30c5bb,0xdfe81df430e1b3b5,0x91df934778f3f81,0xf1b921f7bf3191df,0xdf5b02f07f5b1bf8,0xfdc5b35b07f357c0,0xb07f5b77c0df5b85,0x5af735531e1b07f5,0xaf1b1b21f5d7f575,0x6f373451df30e1b7,0xe1bf8f0e1b21f3c,0xbf3e1b21f7291df7,0x822b813f5c80e1bc,0xc81e94080845c85c,0x2785c8bb00c8bb00,0xb01e94004c9f244f,0x7286f2003b0c4f03,0x4f048f0e01e94004,0x97291df781df700f,0x3e949904042e941e,0x40c41b0e0e6f01b0,0xb40c0c44bb4bbbb4,0x1df0e43b0e4dbf43,0x1b4941e909f0e469,0x44e852f881b0e474,0xb3f2c2f21e81e93e,0x1e91e472721e91e4,0xe91e40e940e91e7,0x812f5c81e9891df7,0x4787845c85c85cdc,0x1bb10c81e1b085c8,0x4d9ffc54ffcbb70c,0xb71e1b0fce7f0477,0xf04774773b16af13,0xf1771e1b0381dfd8,0x1e1b04047778f158,0x900e1b991df4e1b4,0xc441b1b7791e6f1,0x40c0c44bb4bbbb44,0xe43b0e4a91df43b,0xe1bc91df0e4b91df,0x881b41b90e404940,0x1e1b1e83e44e881f,0x1e4ccf5cf64f5cf,0x1e1b1e01e41e1b1e,0xe1b02e1b40e1b1e4,0xbc0df5b23fc0f5b0,0xf2b5bc0f5bc0f5b2,0xe1b1e90bc0df5b73,0xc5b1b1b1d1bc0f0,0x2d2f2bbc0f0c1bb1,0xe1b1e90297f0dcf,0x13b21b1b21b841df,0xf0e91dfebf3b1d4f,0x1b0e93bf99098fca,0xdf1b1bcbf1bbbf0e,0x7bf1e8f10a1dff91,0xb971e92a1df1a1df,0x1b1b01b991df0e1,0x9fbf3a1df41e6f14,0xf20e91b991b1b4e,0xf1d2bc0df1d62fc,0xdf1da1f2b0c0f1dc,0xf1dc0f1d1e90bc0,0x902a7f0e9f274f2c,0xf06a1df25a1df21e,0xe94bf990a8fb51d,0xf9a1df8a1df7a1df,0xdf09891df1e9aa1d,0x9ee1b99ca1df0ba1,0xdf5b22f6cf5b91b,0xb5b6cf5b6cf5b25d,0x21e905d0df5b83f2,0x1e90246f0f9f2c5f,0x5e90a6fdaf0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 23 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w27,w36,w145]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 23) (nx := stop_x_9) (decHints stop_P 50 [0xc51f6e0ce1f0c0c,0x1f3b61f3bf1f3b8e,0xf3b93b42f931f3b7,0xf52f13f02f1b3b55,0xf62f1b923f81f912,0x2f1b991f33f91b22,0x1b982f43f91b75f7,0x92f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xffe2f0e2ffe20323
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 5) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128098__k13

theorem PEqualNP.Outside.V_meta_128098__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438564682154509091 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438564682154509091 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128098__k13.upper, PEqualNP.Outside.V_meta_128098__k13.lower⟩
