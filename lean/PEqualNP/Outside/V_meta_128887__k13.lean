import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128887__k13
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


def wBank : List (List Nat) := [[0xffffffffff00ff00,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c0,0xffffaaaaffffaaaa,0xffffaaaaff00aa00,0xaaaaaaaaaa00aa00,0x3030303030303030,0xffaaffaaffaaffaa,0xa0a0a0a0a0a0a0a0,0x5555000055550000,0xff30ff30ff30ff30,0xff0aff0aff0aff0a,0xaaaaaaaaaa0aaa0a,0xf0f0f0f0f000f000,0xfff0fff0fff0fff0,0xffff0000ff000000],[0xffffffaaff00ff00,0xaaaaaaaa,0xf0f0f0f0,0xf000f0,0xf0f0f0f0f000f00,0x5f5f0a0a5f5f0a0a,0xfafafafafafafafa,0xffa0ffa0ffa0ffa0,0xf000f000f000f0,0xffff0000ff00,0xc4c4c4c4c4c4c4c4,0xaa00aa,0xa0a0a0a0a0aaa0aa,0xaaaaaaaa0a0a0a0a,0xfffffffff0f0f0f0,0xcc00cc00cc00cc],[0xf5f5f5f5f500f500,0xffc0ffc0ffc0ffc0,0x3a3a3a3a3a3a3a3a,0xfffffffffff0fff0,0xaaaaffffaa00ff00,0xff00ff00000000,0xaa00aa00aa00aa,0xffccffccffccffcc,0x5050505050505050,0xffffff00ffffff00,0xffaaffaaff0aff0a,0x505000f050f0,0xffff0a0affff0a0a,0xeaeaeaeaeac0eac0,0xfafafafafaf0faf0,0xffffffffaaaaaaaa],[0x444400cc44cc,0xffffffff0a0a0a0a,0xaaaaaaaaaaa0aaa0,0xfafafafa,0xf0f0b0b0f030b030,0xa0a0a0a0aaa0aaa,0xffaaffaaff00ff00,0xf5f50000f5f50000,0x5f5f5f5f5f005f00,0x5555555555005500,0xaaa0aaa0aaa0aaa0,0xccc0ccc0ccc0ccc0,0xb0b0b0b0b030b030,0xffffaaaa,0x5050505050f050f0,0xffffaaaaffaaaaaa],[0xcececececececece,0x4444444444cc44cc,0xaaaaffffaaaaffaa,0xf0a0f0a0f0a0f0a,0xff00ff00fff0fff0,0x5555000055ff0000,0x3330333033303330,0xff3aff3aff3aff3a,0xffffffffff0aff0a,0xffffaaaaffffaa0a,0xffffaaaaff0faa0a,0xaa0aaa0aaa0aaa0a,0xc0c0c0c0c0c0c0c,0xfffffafafff0faf0,0xffffeeeeffcceecc,0xffff0a0aff0a0a0a],[0xffffaaaaffffaa00,0xffffa0a0ffffa0a0,0xa2a2a2a2a2a2a2a2,0xbababababa30ba30,0xf0c0f0c0f0c0f0c0,0x5a5a5a5a5a5a5a5a,0xf0a0f0a0f0a0f0a0,0xf0f0a0a0f0f0a0a,0xffff00aaffff00aa,0xfff0fff0,0xfff00000fff0,0x550000aa55aa,0xffff0a0aff000a00,0xf5f5a0a0f5f5a0a0,0xfafafafafa00fa00,0xf0f0f0f0a0a0a0a],[0xfcfcfcfcfcfcfcfc,0xcccc0000cccc0000,0xffffeaeaffc0eac0,0xf0f0a0a0f000a000,0xf0f0f0f0f050f050,0xaaa0fff0aaa0fff0,0xf0f0a0a0f0f0a0a0,0xffff0000ffffaaaa,0xf0f00000f0f0,0xfff00000fff00000,0xffffaaaafff0aaa0,0xfffffffafff0fff0,0xffffbabaff30ba30,0xffaaffaaffa0ffa0,0x5500550055aa55aa,0xf5c4f5c4f5c4f5c4],[0xf0f0f0f0a0a0a0a0,0xf030f030f030f030,0xf0f0e0e0f0c0e0c0,0x4444444444c444c4,0xeeeeeeeeeeceeece,0xffffffbaff30ff30,0xff300000ff30,0xf5a0f5a0f5a0f5a0,0xf0f0f0f0f0faf0fa,0xffc4ffc4ffc4ffc4,0xeeeeeeeeeecceecc,0xc000c000c000c0,0xfff0aaa0fff0aaa0,0x5f5f00005f5f0000,0xffffaaaa00000000,0xa000a000a000a],[0x2222222222222222,0x5550555055505550,0x4400cc00cc,0x5555000055f50000,0xa0a0ffffa0a0ffa0,0xaaaaaaaaa0a0a0a0,0xc0c0c0c0c0ccc0cc,0xaaaafffaaaaafffa,0xff00ff00ffaaffaa,0xa0a0a0a,0xaaaa0000aaaa,0xcccc0000cccc,0x8888888888888888,0xffffccccffffcccc,0x3232323232323232,0x3333000033330000],[0x4444444444444444,0xeeeeeeeeeeeeeeee,0xffffaaaaffa0aaa0,0xf0f0f0b0f030f030,0x5500550055005500,0xffa0ffa0ffaaffaa,0xaaaaaaaaaaf0aaf0,0xffffffeeffccffcc,0xc400c400c400c4,0xff300000ff300000,0x5555000055ff00aa,0x55550000f5f50000,0xffffffffffa0ffa0,0xaaaaffffaaa0fff0,0xffffaaaaff55aa00,0xffffaaaaffff0a0a],[0xaafaaafa,0xff00ff00aa00aa,0xff00ff00f000f0,0xafafafafaf00af00,0xfffaaaaafffaaaaa,0xff550000ff550000,0x30003000300030,0xa000a000a000a0,0xaafaaafaaafaaafa,0xaaaaaaaafafafafa,0xffffffffffaaffaa,0xffffffffffff0000,0xee00ee00ee00ee,0x404000c040c0,0xffbaffbaff30ff30,0xfff0ffb0ff30ff30],[0xf0f0f0e0f0c0f0c0,0xffffffeaffc0ffc0,0x5000f000f0,0xf0f0f0f0ff00ff0,0xe0e0e0e0e0c0e0c0,0xffffaaaaffffaaa0,0xffffffffffc0ffc0,0xfa00fa00fa00fa,0xcfcfcfcfcfcccfcc,0x44444444c4c4c4c4,0xaaaaaaaaaafaaafa,0xffff000055550000,0xf0f0f0f0fafafafa,0xfffff0f0fffff0f0,0xaeaeaeaeaeaeaeae,0x2a2a2a2a2a2a2a2a],[0x8a8a8a8a8a8a8a8a,0x5454545454545454,0xf0f00000f0f0000,0xaa00aa00aa00aa00,0xff00ff10ff30ff30,0x101000301030,0xaaaafafaaafafafa,0xffb0ffb0ff30ff30,0xffffaaaaff000a00,0xffffffaaff0aff0a,0xffffffaaffa0ffa0,0xa0a0a0a0afa0afa,0xf0f0a0a0f000a00,0x3f3f3f3f3f303f30,0x55550000555f0000,0x5555000055f500f0],[0xff5fff0aff5fff0a,0xa0a0ffffa000ff00,0xfafafafafa0afa0a,0xffff00cfff000000,0xfa00fa,0xffffffffff30ff30,0x2a002a002a002a,0x3a003a003a003a,0xce00ce00ce00ce,0xa0a0a0a0a000a00,0xffffffff3a3a3a3a,0x5f5f5f5f5f0a5f0a,0xff0aff0affaaffaa,0xa0affff0a0aff0a,0xc0c4c0c4c0c4c0c4,0xff00ff00ff0aff0a],[0x5f0a5f0a5f0a5f0a,0xa0a0a0a0a000a000,0xeeeeeeeecececece,0xffffaaaa5f5f0a0a,0xafafafafafaaafaa,0xfa00fa00fafafafa,0xff00ff00fffafffa,0xff00ff00ffa0ffa0,0xffceffceffceffce,0xa0a0a0a0,0xc8c8c8c8c8c8c8c8,0xffaaffaa,0xace0ace0ace0ace,0x3333333330303030,0xaaaa0a0aaaaa0a0a,0xaaaafafaaaaafafa],[0xff50ff50ff50ff50,0xffffffff00aa00aa,0xccccccccc0c0c0c0,0xf0f0f0f050505050,0xf5f5f5f5f5f0f5f0,0xffffffff00f000f0,0xffffffffa0a0a0a0,0xfc00fc00fc00fc00,0xcc00cc00cc00cc00,0xbbaabbaabbaabbaa,0x3300330033003300,0x8080cccc8080cccc,0x5d5d00005d5d0000,0xffffa2a2ffffa2a2,0xececa0a0ececa0a0,0x808080808080808],[0x4c4c4c4c4c4c4c4c,0xa8a8a8a8a8a8a8a8,0xf2f2f2f2f2f2f2f2,0xf8f8f8f8f8f8f8f8,0xccc0fff0ccc0fff0,0xeee0eee0eee0eee0,0xfffcccccfffccccc,0xf5b0f5b0f530f530,0xaaaababaaa3aba3a,0x550000a055a0,0xa0a4e4e0ace4ece,0xf0a5f0a0faa5faa,0x5510551055305530,0xf0a0f5a0f0aaf5aa,0xffffaaaaff30aa20,0xffffaaaaffc0aa80],[0x444400c044c4,0xc4c400c4c4c4,0xcfffff0000ff00,0x3f3f3f3f3f003f00,0x4040404040c040c0,0xffffa0a0ff00a000,0xc8c8c8c8c8c0c8c0,0xbababababa3aba3a,0xeaeaeaeaeacaeaca,0xaaaaffffaa80ffc0,0xffffaaaaff0aaa0a,0xffffff0aff0aff0a,0xffffffaaff0fff0a,0xffffeeeeffcfeece,0x5f5f0a0a,0xaaa0fff0],[0x5a005a005a005a,0x5f000a005f000a,0xcf00cf00cc00cc,0xa3a0a3a0a3a0a3a,0xfa3afa3afa3afa3a,0xf5f50000f5550000,0xffff0a0affff0aaa,0xf0a0f0a0f000f00,0xf0a0f0a0faa0faa,0xf0f0f0a0f000f00,0xf5f0f5f0f000f00,0x5050505050fa50fa,0x55445544f5c4f5c4,0x555500005f5f0a0a,0x555f000a555f000a,0x5f5f00005f550000],[0x5f5f00005f5f0a0a,0x5f5f000a5f5f000a,0xffffffff5f5f0a0a,0x5f5f5f5f5f505f50,0xffffa0a0ffffa0aa,0xaa3aaa3aaa3aaa3a,0xffffffffaaa0fff0,0xff44ff44ffc4ffc4,0xaaaaaaaaaa80aa80,0xafafafafafa0afa0,0xf0a0f0a0f000f000,0xf0a0f0a0f0aaf0aa,0xf0f0f0a0f000f000,0xf0f0f0f0f0aaf0aa,0xf0f5f0f5f000f000,0xff5f000aff5f000a],[0xff5faa0aff5faa0a,0xfff5aaa0fff5aaa0,0xffffa0a0ffa0a0a0,0xcfcfcfcfcfc0cfc0,0xf0faf0fa,0xfffafffa,0xaa00aa000a000a,0xf000f000fa00fa,0xff00ff000a000a,0xa2a0a2a0a2a0a2a,0xc0c0c4c4c0c0c4c4,0xcfcfcececfcfcece,0xf0f0f0f0f0a0f0a,0x44c444c444c444c4,0x555f0000555f0000,0x55f5000055f50000],[0xa0a0a0a0a0f0a0f0,0xaa00aa00aa0aaa0a,0xaa00aa00aaa0aaa0,0xffffaa0affffaa0a,0xeeceeeceeeceeece,0xffffaaa0ffffaaa0,0xaaaaaaaa000a000a,0xcacacacacacacaca,0xfafafafafaaafaaa,0xf0f0f0f0f0a0f0a0,0xff0fff0faa0aaa0a,0xff0fff0fff0aff0a,0xffaaffaa0f0a0f0a,0xfff0fff0aaa0aaa0,0xfff0fff0ff50ff50,0xfff0fff0ffa0ffa0],[0xfaeafaeafaeafaea,0xfa32fa32fa32fa32,0xfac8fac8fac8fac8,0xff33ff33f030f030,0xff33ff33ff30ff30,0xffeaffeaffeaffea,0xffccffccf0c0f0c0,0xffccffccffc0ffc0,0x50505050,0x50005000500050,0x5555505055555050,0x5555555550505050,0xaaaaa0a0aaaaa0a0,0xf050f050f050f050,0xf0f05050f0f05050,0xf0f0fafaf0f0fafa],[0xf0faf0faf0faf0fa,0xfafafafa00000000,0xfffafffafffafffa,0xffffffff50505050,0xfffffffffafafafa]]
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
def n0_d2_0 := decStates n0_I wBank 9 1 [3]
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
def n1_d3_0 := decStates n1_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x1e1e1e1e1e1e1e1e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x10]
def n2_QM : List Nat := [1,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x2e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,0x20]
def n3_QM : List Nat := [1,2,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20]
def n4_QM : List Nat := [1,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d2_0 := decStates n4_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 := lowSearch n4_B n4_l2 (by decide +kernel)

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
def n5_d3_0 := decStates n5_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x8e8e8e8e8e8e8e8e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x80]
def n6_QM : List Nat := [1,0x10,0x20,0x40]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x9a9a9a9a9a9a9a9a
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n7_B n0_B n0_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,0x10,0x80]
def n7_QM : List Nat := [1,4,0x20,0x40]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := decStates n7_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0x2e0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0xacacacacacacacac
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x20,0x80]
def n8_QM : List Nat := [1,2,0x10,0x40]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d2_0 := decStates n8_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 := lowSearch n8_B n8_l2 (by decide +kernel)

def n9_T : Nat := 0xbebebebebebebebe
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n9_B n0_B n0_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,0x10,0x20,0x80]
def n9_QM : List Nat := [1,0x40]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 3 6 2 4 0x555 0xfff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n9_d3_0 := decStates n9_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0x1e0]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 := lowSearch n9_B n9_l3 (by decide +kernel)

def n10_T : Nat := 0x246024602460246
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0xff00ff00ff00ff,4,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n10_B n1_B n1_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[0,2]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,0x40,0x200]
def n10_QM : List Nat := [1,8,0x10,0x20,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d4_0 := decStates n10_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 2 [0x5e0]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 := lowSearch n10_B n10_l4 (by decide +kernel)

def n11_T : Nat := 0x2ce02ce02ce02ce
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n11_B n4_B n4_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,0x40,0x80,0x200]
def n11_QM : List Nat := [1,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d3_0 := decStates n11_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 1 [0]) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 := lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0x2ee02ee02ee02ee
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200]
def n12_QM : List Nat := [1,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d3_0 := decStates n12_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 0 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 := lowSearch n12_B n12_l3 (by decide +kernel)

def n13_T : Nat := 0x2fc02fc02fc02fc
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n13_B n3_B n3_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[1]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200]
def n13_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d4_0 := decStates n13_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 2 [0x8e0]) n13_cfg (LevelN_nil true n13_T 3) rfl rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 5 := lowSearch n13_B n13_l4 (by decide +kernel)

def n15_T : Nat := 0xaca0aca0aca0aca
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n15_B n8_B n8_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,8,0x40,0x80,0x200,0x800]
def n15_QM : List Nat := [1,4,0x10,0x20,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d3_0 := decStates n15_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 1 [0]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 := lowSearch n15_B n15_l3 (by decide +kernel)

def n16_T : Nat := 0xaea0aea0aea0aea
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800]
def n16_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d3_0 := decStates n16_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 0 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 := lowSearch n16_B n16_l3 (by decide +kernel)

def n17_T : Nat := 0x828e828e828e828e
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[3,2,1],true),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xcccccccccccccccc,3,[3,2,0],true),(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n17_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n17_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n17_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n17_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 8) n17_B n5_B n5_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,2,3,7,9,15],[0,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,0x80,0x200,0x8000]
def n17_QM : List Nat := [1,0x10,0x20,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0,3,1,4,2,5]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 9 1 [0x521e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
def n17_d4_0 := decStates n17_I wBank 9 1 [0x4c1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 1) (nx := n17_x3) (decHints n17_P 5 [0x23150]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
def n17_d5_0 := decStates n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 := levelStep_fast (nl := 1) (nx := n17_x4) (decHints n17_P 18 [0x31243141125429e0,0x112]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 := lowSearch n17_B n17_l5 (by decide +kernel)

def n18_T : Nat := 0x82c682c682c682c6
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0xaa00aa00aa00aa,3,[1,2],true),(0xf0f0f0f0f0f0f0f,4,[0,3,1],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 1) n18_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n18_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n18_B n5_B n5_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[1,2,6,7,9,15],[0,3,4,5,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,0x40,0x80,0x200,0x8000]
def n18_QM : List Nat := [1,8,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0,1,2]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d5_0 := decStates n18_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 9 [0x2e021e01e1de0]) n18_cfg (LevelN_nil true n18_T 4) rfl rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 := lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0x82ce82ce82ce82ce
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[3,2,1],true),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaa00aa00aa00aa00,3,[1,2],true)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n19_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n19_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n19_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 9) n19_B n0_B n0_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,2,3,6,7,9,15],[0,4,5,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,0x40,0x80,0x200,0x8000]
def n19_QM : List Nat := [1,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0,2,1,4,3,5,6]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d3_0 := decStates n19_I wBank 9 2 [0x1ee2e521e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 0 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxHeartbeats 0 in
theorem n19_len3 : 2 = n19_d3.length := by decide +kernel
def n19_d4_0 := decStates n19_I wBank 9 3 [0x1807df02e4c1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 2) (nx := n19_x3) (decHints n19_P 8 [0x15114430]) n19_cfg n19_l3 n19_len3 rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxHeartbeats 0 in
theorem n19_len4 : 3 = n19_d4.length := by decide +kernel
def n19_d5_0 := decStates n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 := levelStep_fast (nl := 3) (nx := n19_x4) (decHints n19_P 14 [0x12121e1512362be0]) n19_cfg n19_l4 n19_len4 rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 := lowSearch n19_B n19_l5 (by decide +kernel)

def n21_T : Nat := 0x888e888e888e888e
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n21_B n6_B n6_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[0],[0,2],[2]],[1,2,3,7,11,15],[0,4,5,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,0x80,0x800,0x8000]
def n21_QM : List Nat := [1,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d4_0 := decStates n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 2 [0x2e0]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 := lowSearch n21_B n21_l4 (by decide +kernel)

def n22_T : Nat := 0x88b888b888b888b8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n22_B n8_B n8_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x8000]
def n22_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d3_0 := decStates n22_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 1 [0]) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 := lowSearch n22_B n22_l3 (by decide +kernel)

def n23_T : Nat := 0x88ba88ba88ba88ba
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,0x10,0x20,0x80,0x800,0x8000]
def n23_QM : List Nat := [1,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d3_0 := decStates n23_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 0 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 := lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0x8aee8aee8aee8aee
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n24_B n6_B n6_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[1,2,3,5,6,7,9,11,15],[0,4,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x800,0x8000]
def n24_QM : List Nat := [1,0x10,0x100,0x400,0x1000,0x2000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d4_0 := decStates n24_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 2 [0x3e0]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 := lowSearch n24_B n24_l4 (by decide +kernel)

def n25_T : Nat := 0x8bee8bee8bee8bee
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,3,[0,3,2],false),(0xff00ff00ff00ff00,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n25_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 4) n25_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n25_B n4_B n4_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[1,2,3,5,6,7,8,9,11,15],[0,4,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x800,0x8000]
def n25_QM : List Nat := [1,0x10,0x400,0x1000,0x2000,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 63 10 6 64 0x41041041041041 0xfffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0,1,2,3,5,4]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d3_0 := decStates n25_I wBank 9 1 [0xf91e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 0 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
def n25_d4_0 := decStates n25_I wBank 9 1 [0xfa1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 1) (nx := n25_x3) (decHints n25_P 5 [0x32104]) n25_cfg n25_l3 n25_len3 rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
def n25_d5_0 := decStates n25_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 := levelStep_fast (nl := 1) (nx := n25_x4) (decHints n25_P 15 [0x2e143531112119e0,2]) n25_cfg n25_l4 n25_len4 rfl (by decide +kernel)
def n25_d5 : List (List Nat) := n25_d5_0
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := n25_l5_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 := lowSearch n25_B n25_l5 (by decide +kernel)

def n26_T : Nat := 0x9ade9ade9ade9ade
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0x5555555555555555,3,[2,1,3],false),(0x33003300330033,3,[0,2],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n26_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n26_B n7_B n7_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[1,2,3,4,6,7,9,11,12,15],[0,5,8,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,0x10,0x40,0x80,0x200,0x800,0x1000,0x8000]
def n26_QM : List Nat := [1,0x20,0x100,0x400,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[1,0,2,3]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d5_0 := decStates n26_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 14 [0xfe0130121210101,0]) n26_cfg (LevelN_nil true n26_T 4) rfl rfl (by decide +kernel)
def n26_d5 : List (List Nat) := n26_d5_0
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := n26_l5_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 := lowSearch n26_B n26_l5 (by decide +kernel)

def n27_T : Nat := 0xa8eca8eca8eca8ec
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d3_0 := decStates n27_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 := lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0xa9cca9cca9cca9cc
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,0,8)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0x3333333333333333,4,[3,0,2],false),(0xf0f0f0f0f0f0f0f,4,[1,0,3],false),(0xff00ff00ff00ff00,4,[1,2,0],true)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n28_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n28_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n28_B n2_B n2_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[2,3,6,7,8,11,13,15],[0,1,4,5,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,0x40,0x80,0x100,0x800,0x2000,0x8000]
def n28_QM : List Nat := [1,2,0x10,0x20,0x200,0x400,0x1000,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0,1,2]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d5_0 := decStates n28_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 11 [0x22e17e03e21e11e0]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 := lowSearch n28_B n28_l5 (by decide +kernel)

def n29_T : Nat := 0xaaceaaceaaceaace
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[1,2,3,6,7,9,11,13,15],[0,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n29_QM : List Nat := [1,0x10,0x20,0x100,0x400,0x1000,0x4000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d3_0 := decStates n29_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 0 []) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 := lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0xaaecaaecaaecaaec
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n30_QM : List Nat := [1,2,0x10,0x100,0x400,0x1000,0x4000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n30_d3_0 := decStates n30_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 0 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 := lowSearch n30_B n30_l3 (by decide +kernel)

def n31_T : Nat := 0xabeeabeeabeeabee
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n31_B n9_B n9_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n31_QM : List Nat := [1,0x10,0x400,0x1000,0x4000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n31_d4_0 := decStates n31_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 2 [0x7e0]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 := lowSearch n31_B n31_l4 (by decide +kernel)

def n33_T : Nat := 0xaccea000accea
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xffff0000ffff,4,[1,0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n33_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n30_B n30_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[1,3,5,6,7,10,11,14,15,17,19],[0,2,4,8,9,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,0x20,0x40,0x80,0x400,0x800,0x4000,0x8000,0x20000,0x80000]
def n33_QM : List Nat := [1,4,0x10,0x100,0x200,0x1000,0x2000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 2 2 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[0,1]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d5_0 := decStates n33_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 6 [0x1100]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 := lowSearch n33_B n33_l5 (by decide +kernel)

def n34_T : Nat := 0x82828ece82828ece
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,6,14),(4,2,18)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0xaa00aa00aa00aa,4,[4,2,1],true),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xffff0000ffff,5,[1,0,3,2],false),(0xff000000ff0000,4,[0,1,2],false),(0xaa000000aa0000,3,[1,2],true),(0xcccccccccccccccc,4,[4,3,2,0],true),(0xff000000ff000000,4,[0,1,2],false),(0xff000000ff00,4,[0,1,2],false),(0xf000f000f000f,3,[0,1,4],false),(0xf000f000f000f00,3,[0,1,4],false),(0xaa00aa00aa00aa00,4,[4,2,1],true),(0xcc00cc00cc00cc00,3,[4,2,0],true)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 17) n34_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 2) n34_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 24) n34_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 9) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 10) n34_B n4_B n4_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(2,[(0,1,3)]),(9,[]),(10,[]),(1,[(2,1,2)]),(2,[(2,1,2)]),(1,[(2,1,2),(2,0,4)]),(2,[(2,1,2),(2,0,4)]),(11,[]),(12,[]),(2,[(1,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[1,2,3,6,7,9,10,11,15,17,23,25,31],[0,4,5,8,12,13,14,16,18,19,20,21,22,24,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,0x40,0x80,0x200,0x400,0x800,0x8000,0x20000,0x800000,0x2000000,0x80000000]
def n34_QM : List Nat := [1,0x10,0x20,0x100,0x1000,0x2000,0x4000,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 19 19 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[0,6,4,3,10,5,1,8,15,16,11,13,19,14,21,23],[12,24,22,20,2,25,26,28,9,17,18,7,27,30,33,36],[40,41,29,37,38,42,34,35,43,32,31,39]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d3_0 := decStates n34_I wBank 9 1 [0x149f64c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 0 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
def n34_d4_0 := decStates n34_I wBank 9 6 [0x138a4fc27149164e,0x689afd29138c252,0x3f85e61]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 1) (nx := n34_x3) (decHints n34_P 1 [0x1b]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 6 = n34_d4.length := by decide +kernel
def n34_d5_0 := decStates n34_I wBank 9 25 [0xfc048b27931164f,0x230025e26004b6ff,0x16cc20127808025b,0x1309e5226178104c,0x21005e5f130bc61,0x185184f800fd7e3f,0x184104f600f9803f,0x13e023f290f8a43f,0xfe043f0d0fcc202,0x103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 6) (nx := n34_x4) (decHints n34_P 95 [0x10100681721271b5,0x582b0005274b1005,0x360806058098273b,0xa443e14a4a065272,0x2b82b320652736b4,0xb2b81b3b2b88b7b8,0x606084b60720682]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxHeartbeats 0 in
theorem n34_len5 : 25 = n34_d5.length := by decide +kernel
def n34_d6_0 := decStates n34_I wBank 9 10 [0xfc983f008fd162f,0x207e8c1f8187e80,0xc03f308bc043f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 := levelStep_fast (nl := 25) (nx := n34_x5) (decHints n34_P 370 [0x3e511557e23331e2,0xc1e211b18b222522,0x6c113b0420c2e20,0x404b32231e060900,0x90005ab907b6b2e0,0x8c1c0007c3b05550,0xb6665b011449c,0x41140b5b7bbb3223,0xb5b5b0b1bcb5b0b,0x1e0601041ac10001,0xe02c000133122213,0x1000110590551e11,0x1666104111ccbc,0xe141114a33122213,0x43bdc400014a441,0xb0010032231e0609,0x405901e53c90004,0x531e0604000ec114,0x40004002c0334222,0x5550400054c90bb,0x4110b44a6b40fc04,0x4144132230664600,0x113c1e34a448b5ca,0x33db257525ab54c5,0x771db21cb15c7e32,0xbeb0100d2777db22,0x1ebfb10b5e141f,0xbeb3221233106616,0xf]) n34_cfg n34_l5 n34_len5 rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
def n34_x6 := toC16 n34_d6
set_option maxHeartbeats 0 in
theorem n34_len6 : 10 = n34_d6.length := by decide +kernel
def n34_d7_0 := decStates n34_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_0 : LevelN true n34_T 7 n34_d7_0 := levelStep_fast (nl := 10) (nx := n34_x6) (decHints n34_P 50 [0x60008b0ab07b06b,0x4b3bcbbb02039b0,0xb031b221c306669b,0x69b0660322306669]) n34_cfg n34_l6 n34_len6 rfl (by decide +kernel)
def n34_d7 : List (List Nat) := n34_d7_0
theorem n34_l7 : LevelN true n34_T 7 n34_d7 := n34_l7_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 8 := lowSearch n34_B n34_l7 (by decide +kernel)

def n35_T : Nat := 0x828ed2de828ed2de
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0x33003300330033,4,[0,4,2],false),(0xaaaa0000aaaa,4,[3,2,1],true),(0xff00ff00ff00ff,6,[1,0,4,2],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xffff0000ffff,6,[2,1,0,3],false),(0xff00ff00ff00ff00,6,[0,2,1,4],false),(0xcccccccccccccccc,4,[3,4,2,0],true),(0x5555555555555555,4,[1,2,3,4],false),(0xcccc0000cccc0000,3,[3,2,0],true),(0xf0f00000f0f,3,[0,1,3],false),(0x3300000033,3,[0,2],false),(0xf000f000f000f0,3,[4,0,1],true),(0xaa000000aa00,3,[1,2],true),(0x55005500550055,3,[1,2,4],false),(0xaaaa0000aaaa0000,4,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n35_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 2) n35_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 18) n35_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 9) n35_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 17) n35_B n3_B n3_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[1,2,3,4,6,7,9,12,14,15,17,18,19,23,25,31],[0,5,8,10,11,13,16,20,21,22,24,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,0x10,0x40,0x80,0x200,0x1000,0x4000,0x8000,0x20000,0x40000,0x80000,0x800000,0x2000000,0x80000000]
def n35_QM : List Nat := [1,0x20,0x100,0x400,0x800,0x2000,0x10000,0x100000,0x200000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 15 15 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[0,1,6,11,3,9,5,2,12,7,10,8,4,14,13,16],[18,15,19,17]]
def n35_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n35_d6_0 := decStates n35_I wBank 9 5 [0xfc0c3f400fc023f,0x1807e08]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 158 [0x4131066011022013,0x1003133832e131e1,0x41211e0602052320,0x2e02a2e1900101e1,0x21e0291122b1088,0x1e02050b14411e06,0x6650110220135505,0x131192e141510056,0xb121920515583b11,0x33031e0202000a0,0x1442411206021e]) n35_cfg (LevelN_nil true n35_T 5) rfl rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
def n35_x6 := toC16 n35_d6
set_option maxHeartbeats 0 in
theorem n35_len6 : 5 = n35_d6.length := by decide +kernel
def n35_d7_0 := decStates n35_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_0 : LevelN true n35_T 7 n35_d7_0 := levelStep_fast (nl := 5) (nx := n35_x6) (decHints n35_P 48 [0x1071016b15b04b10,0x708b07b01b1141,0x41b1707670104006,0x1070144]) n35_cfg n35_l6 n35_len6 rfl (by decide +kernel)
def n35_d7 : List (List Nat) := n35_d7_0
theorem n35_l7 : LevelN true n35_T 7 n35_d7 := n35_l7_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 8 := lowSearch n35_B n35_l7 (by decide +kernel)

def n37_T : Nat := 0x8882d8d28882d8d2
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false),(0xaaaa0000aaaa,4,[2,3,1],true),(0xf0f00000f0f,4,[0,1,3],false),(0xa0a00000a0a,3,[1,3],true),(0xff00ff00ff00ff,6,[0,2,1,4],false),(0xffff0000ffff,6,[1,2,3,0],false),(0xaa000000aa,3,[1,2],true),(0x3300000033,3,[0,2],false),(0xff000000ff0000,4,[0,1,2],false),(0xff000000ff00,3,[1,2,0],false),(0x33003300330033,4,[0,4,2],false),(0xff00ff00ff00ff00,4,[1,0,2,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xaaaa0000aaaa0000,4,[2,3,1],true)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n37_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 1) n37_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 1) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n37_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n37_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n37_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 17) n37_B n2_B n2_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[1,4,6,7,11,12,14,15,17,23,27,31],[0,2,3,5,8,9,10,13,16,18,19,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,0x10,0x40,0x80,0x800,0x1000,0x4000,0x8000,0x20000,0x800000,0x8000000,0x80000000]
def n37_QM : List Nat := [1,4,8,0x20,0x100,0x200,0x400,0x2000,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 15 15 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[1,2,3,0,4,6,13,7,15,10,14,5,16,9,8,11],[12,19,17,18,21,20,22]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d4_0 := decStates n37_I wBank 9 1 [0x7118d063]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 1 [7]) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxHeartbeats 0 in
theorem n37_len4 : 1 = n37_d4.length := by decide +kernel
def n37_d5_0 := decStates n37_I wBank 9 2 [0x1c462b838d043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 := levelStep_fast (nl := 1) (nx := n37_x4) (decHints n37_P 14 [0x9872b79e256e1211,8]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxHeartbeats 0 in
theorem n37_len5 : 2 = n37_d5.length := by decide +kernel
def n37_d6_0 := decStates n37_I wBank 9 8 [0xf5003f130dcd02f,0xc5e601fa307a80,0x1c37]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 := levelStep_fast (nl := 2) (nx := n37_x5) (decHints n37_P 216 [0x223e10002e11e01,0x1022022021011022,0x1e183b11157751e,0x1fe05003e21e504,0x12213033025e01e2,0x303331e0a0604654,0x303636323231e03,0x56561e23332022,0x2e021e03e201fe0a,0x21e03e2de0be3033,0x33312220202232e0,0x100149641e133131,0x1e5122102fe0a16,0x3e27e0102212213e,0x94e12113e2111211,0x2e184e143e11b94b,0x15b]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_d6 : List (List Nat) := n37_d6_0
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := n37_l6_0
def n37_x6 := toC16 n37_d6
set_option maxHeartbeats 0 in
theorem n37_len6 : 8 = n37_d6.length := by decide +kernel
def n37_d7_0 := decStates n37_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_0 : LevelN true n37_T 7 n37_d7_0 := levelStep_fast (nl := 8) (nx := n37_x6) (decHints n37_P 50 [0x44020138b7b06b3,0x3ab30b009b0001b4,0x41bb41030b343431,0x44008110b04]) n37_cfg n37_l6 n37_len6 rfl (by decide +kernel)
def n37_d7 : List (List Nat) := n37_d7_0
theorem n37_l7 : LevelN true n37_T 7 n37_d7 := n37_l7_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 8 := lowSearch n37_B n37_l7 (by decide +kernel)

def n38_T : Nat := 0x8888b8ba8888b8ba
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,1,17)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xf000f000f000f0,3,[4,1,0],true),(0xffff0000ffff,4,[0,2,3,1],false)]
set_option maxHeartbeats 0 in
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n38_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 8) n38_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n29_B n29_L (by decide +kernel)
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[1,3,4,5,7,11,12,13,15,19,23,27,31],[0,2,6,8,9,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,0x10,0x20,0x80,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n38_QM : List Nat := [1,4,0x40,0x100,0x200,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[0,1,2,3,4,5]]
def n38_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n38_d4_0 := decStates n38_I wBank 9 2 [0x468bc0c3b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n38_P 0 []) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxHeartbeats 0 in
theorem n38_len4 : 2 = n38_d4.length := by decide +kernel
def n38_d5_0 := decStates n38_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 := levelStep_fast (nl := 2) (nx := n38_x4) (decHints n38_P 14 [0x1320135014210]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 := lowSearch n38_B n38_l5 (by decide +kernel)

def n39_T : Nat := 0x888ebabe888ebabe
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := [(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,4,3],false),(0xff00ff00ff00ff,6,[0,1,4,2],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xffff0000ffff,5,[0,2,3,1],false),(0x5500000055,3,[1,2],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xf000f000f000f0,3,[4,1,0],true),(0xff000000ff,4,[0,1,2],false),(0xff000000ff0000,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3,4],false),(0x555500005555,4,[2,3,1],false)]
set_option maxHeartbeats 0 in
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n39_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 16) n39_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n39_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 16) n39_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 4) n39_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 16) n39_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n1_B n1_L (by decide +kernel)
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[1,2,3,4,5,7,9,11,12,13,15,17,18,19,23,27,31],[0,6,8,10,14,16,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t := mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,8,0x10,0x20,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x20000,0x40000,0x80000,0x800000,0x8000000,0x80000000]
def n39_QM : List Nat := [1,0x40,0x100,0x400,0x4000,0x10000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 13 13 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_P : List (List Nat) := [[1,7,3,11,2,0,4,5,12,8,6,10,9,15,16,17],[18,13,14,19,20,21,25,26,28,29,23,22,24,27]]
def n39_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n39_d4_0 := decStates n39_I wBank 9 9 [0x18c1c8e29a355847,0x382c9039038c08f,0x11cd23b238398253,0x4181c47828dc1d04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n39_P 9 [0x14910b7010]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxHeartbeats 0 in
theorem n39_len4 : 9 = n39_d4.length := by decide +kernel
def n39_d5_0 := decStates n39_I wBank 9 17 [0x2387eac1ba455857,0x11cc08f278388c57,0x240bc0e4815c1c8f,0xfc1c812bb047e16,0x235224f070ecaebe,0x14c1c69238392257,0xe3014c1c16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 := levelStep_fast (nl := 9) (nx := n39_x4) (decHints n39_P 109 [0x1b407b26076ba974,0x778b1b11b112ba91,0x73b1b1090b112b17,0xb104a479404b3b80,0xa9b0976b0b835b91,0x11ba5b1bab197717,0x17b997003b7110b1,0x99004b9171e17447,0x1911442b1]) n39_cfg n39_l4 n39_len4 rfl (by decide +kernel)
def n39_d5 : List (List Nat) := n39_d5_0
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := n39_l5_0
def n39_x5 := toC16 n39_d5
set_option maxHeartbeats 0 in
theorem n39_len5 : 17 = n39_d5.length := by decide +kernel
def n39_d6_0 := decStates n39_I wBank 9 8 [0xfd203f478bc983f,0x2345e601f8587e91,0x1c37]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_0 : LevelN true n39_T 6 n39_d6_0 := levelStep_fast (nl := 17) (nx := n39_x5) (decHints n39_P 257 [0x23643a4030053fb5,0x1e60033003066322,0xb36e8388835e6222,0xb15b1b10b31b3134,0x64374039055531b0,0x3359b55356632223,0xb85535355578b883,0xb76b74470990888b,0x5559b57cb622647,0xb7055812b3930905,0x221266847748000d,0xb1000300ab595096,0x2264aa400eb90304,0xb80b8181838bb36,0x2620b30b313131e2,0xdb008b7cb77e23e1,0xeb001e10c7a7000,0x4005b2e13baa1c00,0x1e12c1000100]) n39_cfg n39_l5 n39_len5 rfl (by decide +kernel)
def n39_d6 : List (List Nat) := n39_d6_0
theorem n39_l6 : LevelN true n39_T 6 n39_d6 := n39_l6_0
def n39_x6 := toC16 n39_d6
set_option maxHeartbeats 0 in
theorem n39_len6 : 8 = n39_d6.length := by decide +kernel
def n39_d7_0 := decStates n39_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_0 : LevelN true n39_T 7 n39_d7_0 := levelStep_fast (nl := 8) (nx := n39_x6) (decHints n39_P 40 [0x54545054b52b53b5,0x8b261e406b5b0652,0x460204409b407b62,0x1e]) n39_cfg n39_l6 n39_len6 rfl (by decide +kernel)
def n39_d7 : List (List Nat) := n39_d7_0
theorem n39_l7 : LevelN true n39_T 7 n39_d7 := n39_l7_0
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 8 := lowSearch n39_B n39_l7 (by decide +kernel)

def n40_T : Nat := 0xa9abcceea9abccee
def n40_R : List Nat := [0,1,2,3,4]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := [(0x3333333333333333,6,[4,0,2,3],false),(0xf0f0f0f0f0f0f0f,6,[1,0,4,3],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0x55005500550055,4,[1,2,4],false),(0xffff0000ffff0000,5,[3,2,1,0],true),(0xf0000000f000000,3,[0,1],true),(0x3300000033000000,3,[0,2],true),(0xf000f000f000f,4,[0,1,4],false),(0x5000500050005,3,[1,4],false)]
set_option maxHeartbeats 0 in
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n40_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 24) n40_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 24) n40_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n0_B n0_L (by decide +kernel)
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[(0,1,3)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[1,2,3,5,6,7,10,11,14,15,16,17,19,21,23,24,27,29,31],[0,4,8,9,12,13,18,20,22,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t := mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x8000000,0x20000000,0x80000000]
def n40_QM : List Nat := [1,0x10,0x100,0x200,0x1000,0x2000,0x40000,0x100000,0x400000,0x2000000,0x4000000,0x10000000,0x40000000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 10 10 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_P : List (List Nat) := [[3,5,0,4,1,7,2,6,9,10,8,12,11]]
def n40_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n40_d5_0 := decStates n40_I wBank 9 1 [0x30d8453]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n40_P 8 [0x57155571]) n40_cfg (LevelN_nil true n40_T 4) rfl rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
def n40_d6_0 := decStates n40_I wBank 9 3 [0x18637048fd843b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_0 : LevelN true n40_T 6 n40_d6_0 := levelStep_fast (nl := 1) (nx := n40_x5) (decHints n40_P 79 [0x51e74445115175e1,0xe37511151e351119,0x666104114277206,0x30117003012e072e,0xe08006660033a317,0x92e57e805f]) n40_cfg n40_l5 n40_len5 rfl (by decide +kernel)
def n40_d6 : List (List Nat) := n40_d6_0
theorem n40_l6 : LevelN true n40_T 6 n40_d6 := n40_l6_0
def n40_x6 := toC16 n40_d6
set_option maxHeartbeats 0 in
theorem n40_len6 : 3 = n40_d6.length := by decide +kernel
def n40_d7_0 := decStates n40_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_0 : LevelN true n40_T 7 n40_d7_0 := levelStep_fast (nl := 3) (nx := n40_x6) (decHints n40_P 19 [0xb0301e60b61e41e2,0x1e696e4de21]) n40_cfg n40_l6 n40_len6 rfl (by decide +kernel)
def n40_d7 : List (List Nat) := n40_d7_0
theorem n40_l7 : LevelN true n40_T 7 n40_d7 := n40_l7_0
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 8 := lowSearch n40_B n40_l7 (by decide +kernel)

def n41_T : Nat := 0xa0a0f5b0a03af53a
def n41_R : List Nat := [0,1,2,3,4,5]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,8,24),(5,1,33)]
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := [(0x3333333333333333,8,[2,0,3,5,4],false),(0xcccccccccccccccc,8,[0,2,3,5,4],false),(0xff00ff00ff00ff,8,[0,2,5,4,1],false),(0xffff0000ffff,8,[2,3,5,1,0],false),(0xffffffff,8,[0,2,3,1,4],false),(0x33000000330000,4,[0,2,5],false),(0x8888,3,[2,3],true),(0x303,3,[0,3],false),(0xff000000ff0000,6,[0,2,5,1],false),(0xffff,6,[3,2,0,1],false),(0x8800000088,3,[2,5],true),(0x88000000880000,3,[2,5],true),(0x33330000,4,[0,2,3],false),(0x3333,4,[2,0,3],false),(0x30300000303,4,[3,5,0],false),(0xf0000000f00000,3,[1,5,0],true),(0x33333333,6,[2,0,4,3],false),(0xcccccccc,6,[0,3,2,4],false),(0xff000000ff,6,[0,2,5,1],false),(0x50505050,3,[4,1,3],true),(0xf0f00000,3,[1,3,0],true),(0xffff0000,6,[0,2,3,1],false),(0xc0c,3,[0,3],false),(0xffffffff00000000,6,[2,0,3,1,4],false),(0xff,3,[0,2,1],false),(0x33003300,3,[4,0,2],true),(0xffff00000000,4,[2,3,1,0],false),(0xcccc00000000,3,[2,3,0],false),(0xcc00cc00,3,[4,0,2],true),(0xcccc0000,4,[0,2,3],false),(0xff0000,3,[0,2,1],false),(0x11111111,3,[2,3,4],false),(0x88880000,3,[2,3],true),(0x3300330000000000,3,[4,0,2],true),(0xf0f0f0f0f0f0f0f0,6,[1,4,5,3,0],true),(0xc0c00000c0c,4,[3,5,0],false),(0xcccc0000cccc,6,[2,3,5,0],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,5,4],false)]
set_option maxHeartbeats 0 in
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n41_B n39_B n39_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n40_B n40_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n35_B n35_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 3) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 3) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 19) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 20) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 4) n41_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 20) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n38_B n38_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 34) n41_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 10) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 18) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 19) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 40) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n41_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 6) n41_B n27_B n27_L (by decide +kernel)
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(3,[(0,0,3)]),(16,[]),(17,[]),(18,[]),(2,[(2,1,4)]),(2,[(0,1,4)]),(18,[(0,1,3)]),(19,[]),(20,[]),(21,[]),(4,[(2,0,1)]),(2,[(2,0,1)]),(2,[(0,0,1)]),(22,[]),(0,[(1,2,3)]),(1,[(1,2,3)]),(23,[]),(24,[]),(25,[]),(26,[]),(8,[(2,1,2)]),(27,[]),(28,[]),(29,[]),(23,[(1,1,4)]),(0,[(1,2,3),(0,4,5)]),(1,[(1,2,3),(2,2,4),(3,1,5)]),(1,[(2,2,4),(1,2,3)]),(23,[(3,1,2)]),(18,[(2,1,2)]),(8,[(2,1,2),(2,0,4)]),(18,[(2,1,2),(2,0,4)]),(18,[(1,1,2)]),(30,[]),(1,[(1,2,3),(3,1,5)]),(0,[(1,2,3),(3,0,5)]),(2,[(1,1,2)]),(2,[(0,1,2)]),(2,[(3,1,2)]),(4,[(3,1,2)]),(0,[(3,1,4),(1,2,3)]),(0,[(3,1,4),(1,1,2),(1,2,3)]),(0,[(1,1,2),(1,2,3)]),(2,[(3,1,2),(2,0,5)]),(31,[]),(32,[]),(2,[(2,1,2)]),(2,[(2,1,2),(2,1,4)]),(2,[(2,1,2),(2,0,5),(2,1,4)]),(0,[(1,2,3),(1,0,1)]),(2,[(2,1,2),(0,1,4)]),(2,[(2,1,2),(2,0,5),(0,1,4)]),(2,[(2,1,2),(0,0,2)]),(21,[(2,1,2)]),(2,[(2,1,2),(2,0,5)]),(2,[(1,1,2),(0,0,5)]),(2,[(0,1,2),(2,1,4)]),(2,[(0,1,4),(0,1,2)]),(2,[(0,1,2),(2,0,2)]),(2,[(0,1,2),(2,0,5)]),(0,[(1,2,3),(0,1,5)]),(0,[(1,2,3),(1,0,2)]),(0,[(1,2,3),(3,1,5)]),(2,[(0,1,4),(2,0,2)]),(2,[(2,0,2),(2,1,5),(0,1,4)]),(2,[(0,1,4),(0,0,2)]),(2,[(0,1,4),(0,0,2),(1,5,6)]),(2,[(0,0,1),(0,1,4)]),(2,[(0,0,2)]),(2,[(0,0,2),(2,0,1)]),(4,[(1,1,2)]),(2,[(2,0,2)]),(2,[(0,0,1),(2,0,2)]),(2,[(2,0,2),(2,1,5)]),(4,[(0,0,2)]),(0,[(1,2,3),(3,0,1)]),(2,[(0,0,2),(2,1,5)]),(0,[(1,1,2),(3,0,5),(1,2,3)]),(2,[(2,0,1),(1,2,5)]),(2,[(0,0,1),(1,2,5)]),(33,[]),(34,[]),(0,[(3,1,4)]),(0,[(1,1,4)]),(1,[(1,0,4)]),(35,[]),(36,[]),(37,[]),(3,[(3,2,4),(0,0,3)]),(4,[(2,0,2)]),(3,[(3,2,4)]),(3,[(3,0,4)]),(0,[(1,0,1)]),(1,[(1,1,2)]),(2,[(2,0,2),(0,1,5)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(1,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,1),(3,3,5)]),(1,[(0,0,1)]),(0,[(1,0,2)]),(0,[(3,0,1),(1,0,2)]),(0,[(3,1,4),(1,1,2)]),(0,[(1,1,4),(1,0,1)]),(1,[(2,0,3)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[1,3,4,5,8,10,12,13,14,15,17,19,20,21,29,31,36,37,39,40,42,44,45,46,47,53,55,61,63],[0,2,6,7,9,11,16,18,22,23,24,25,26,27,28,30,32,33,34,35,38,41,43,48,49,50,51,52,54,56,57,58,59,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t := mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,8,0x10,0x20,0x100,0x400,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x20000000,0x80000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x20000000000000,0x80000000000000,0x2000000000000000,0x8000000000000000]
def n41_QM : List Nat := [1,4,0x40,0x80,0x200,0x800,0x10000,0x40000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x4000000000,0x20000000000,0x80000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 122 122 34359738367 29 35 34359738368 0x100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_P : List (List Nat) := [[10,15,5,14,8,6,7,23,12,25,2,33,24,4,34,3],[0,11,1,97,32,99,40,13,100,19,16,96,37,101,35,17],[36,22,29,27,60,21,49,28,98,38,102,46,107,20,18,103],[9,87,62,26,113,114,109,84,52,70,76,125,30,128,123,129],[54,31,127,53,134,122,158,189,59,411,83,124,131,197,85,132],[133,126,182,141,210,153,152,171,200,175,217,135,130,196,145,148],[150,157,179,194,170,199,185,282,378,304,75,192,190,188,142,144],[138,136,139,151,165,162,154,155,172,203,224,166,191,169,174,201],[221,218,376,253,254,61,388,56,116,184,186,216,143,137,146,140],[149,178,198,234,167,193,202,183,47,214,225,284,377,287,257,281],[268,322,58,51,163,220,215,209,211,206,164,156,177,205,227,229],[230,176,226,222,213,244,255,258,283,313,295,237,329,315,321,347],[349,270,276,288,305,414,354,346,74,379,613,160,159,208,187,219],[180,195,161,147,233,207,223,232,413,248,267,293,345,412,441,350],[251,277,302,286,311,312,328,235,236,320,247,370,341,271,275,399],[291,294,306,317,323,343,342,358,385,409,416,50,111,212,173,168],[204,231,298,410,238,239,279,361,45,371,382]]
def n41_d3_0 := decStates xRoots6 wBank 9 14 [0x622d90a082d8acc2,0x14d00201c6808400,0x4010780c3208e200,0xc406188041a030c,0x30d002028186201,0x3430524342240107,0x2040b8d0c10202c,0x121046040d4933]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n41_P 1 [0]) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxHeartbeats 0 in
theorem n41_len3 : 14 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 14) (nx := n41_x3) hs n41_cfg n41_l3 n41_len3 rfl
def n41_d4_0 := decStates xRoots6 wBank 9 48 [0x1334414050084d10,0xa041a04cc905070,0x20d0246481014133,0x82314080a0918a0,0x1981035208c53581,0x20315a6601018c5,0x363031408c656998,0x300807040c104021,0x5490c08d02030606,0x2e30314080b1818,0x40ad022d8ac8702,0x49020d056648100e,0x34d82b2340872159,0x5023105662988564,0x90921c080a1598,0x116cc502020b663,0x7001440c65b21c08,0x3c780500a1000050,0x1440142002805100,0x60500a2048050140,0xc702805100011,0xa2000570140288,0x41a004c90002818,0x40090b21c090a234,0x4031980b100140c8,0xd806814446c0101,0x101873330400511,0xc350003c0625110,0x7168250400032,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 := n41_g4 (decHints n41_P 53 [0x2f90f040f070f10,0xf01f002f70f020f,0xf0a0f051f41f11f7,0x40f020f00070fa0,0xf53b030fa0f0,0xf541f00055000f,0x12f61f00f40f]) (by decide +kernel)
def n41_d4_1 := decStates xRoots6 wBank 9 48 [0x1541000071691504,0xe1a0aa080003808,0x4208041a020c9000,0x403821020201c040,0xc60225438631340,0x170160531808070e,0x3c062100405814c6,0x31e0310800124,0x5030c60200818660,0x66040080c318082,0x9c0406198043a03,0x620800248281882,0x4038c8c60000c14,0x3c5c3c3247896264,0x70118a0432008c90,0x54438121a438102,0x21b487020a88764,0xeca0210ec90210e,0x5314082d23420922,0x48d3618c8d078d85,0x314080a3198a6231,0x4578d0c50201c68,0x1068648400834314,0x43243c041a1924d0,0x200250d0c9118106,0x10e464840087231,0x1340420044998a4d,0x20045818a6b0800d,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_1 : LevelN true n41_T 4 n41_d4_1 := n41_g4 (decHints n41_P 18 [0x1f00501f11f51f00,0x1f0240f40f61f6,0x90f0]) (by decide +kernel)
def n41_d4_2 := decStates xRoots6 wBank 9 17 [0xd314d61001ac101,0xa0025028c502028,0x28115e4298808073,0x6c0218a00022bcc,0x10c53a9b0086284,0x629d420043142062,0xa750210ab108010,0x28421c62800ea043,0x6a31562108798a7,0x23880d14b84]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_2 : LevelN true n41_T 4 n41_d4_2 := n41_g4 (decHints n41_P 12 [0xf5e023e05530f201,0]) (by decide +kernel)
def n41_d4 : List (List Nat) := (n41_d4_0 ++ (n41_d4_1 ++ n41_d4_2))
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := (LevelN_append n41_l4_0 (LevelN_append n41_l4_1 n41_l4_2))
def n41_x4 := toC16 n41_d4
set_option maxHeartbeats 0 in
theorem n41_len4 : 113 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 113) (nx := n41_x4) hs n41_cfg n41_l4 n41_len4 rfl
def n41_d5_0 := decStates xRoots6 wBank 9 48 [0x80d99c041806ccd,0x6cc7020083666810,0x68281a1b35420040,0x40109a30041804cc,0x4000a0084d110281,0x304cd9050502668,0x26830100c1333438,0x700a133640e05048,0x40998e0a0284cd51,0x266694c264e81c4,0x31c08070998e0401,0x4d1684c9d0801026,0xc14134149c04099,0x133808300899a000,0x20401044cd020202,0x42488810601233,0x668100c12334000a,0x1c040919a0401048,0x699a000182824829,0x50801104628082a3,0x564819ac20034120,0x4008b231c200300,0x2b5699a0415b14cd,0x40cd0012a2066810,0x68100230334082b1,0x2041819a04040c0c,0xc0cd0f010606693,0x28100e303144604,0x8303140004038c1,0x80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 := n41_g5 (decHints n41_P 163 [0xf02f1e0503f10515,0xa0f101b0f0a0f001,0xf166130f1616616,0x613f00f96f0113,0x2f071f06000a0f61,0xf223f0f4f01e4f02,0xf22505922500f1a6,0x2b6f2070f70f61,0x205f220b20f2e02,0x2e4f06600240f20f,0x12f015f32f33f210,0x2cf11f41f43f81f0,0x9f209f02f081f022,0xb63f253f3cf225f1,0x6f0291f02c6f90f0,0x22090f02e6f202d,0x1e0200229f28051f,0x22]) (by decide +kernel)
def n41_d5_1 := decStates xRoots6 wBank 9 48 [0x61599a04008accb,0x2cce020205665810,0x3810042b334080c1,0x41598e04038acc,0xacce27010566684,0x5b31c085b21c08c6,0xa0027c44cd00010,0x6864ad000281a764,0x219414002d0c99a2,0x16094c20a000503,0xa300005448c500,0x50300518000e00c,0x302002818028c034,0x300550240140c014,0x503005500002c0a0,0xc0300518000d80,0x2220002888028c00,0x208050c0011c4401,0xf028f8028503c0a,0x800038081201510,0xa0c000386812015,0x70a80506001dc120,0x502002880000,0x518000f00a0146,0x10140286000a605,0x4e078680a014301e,0x3c0a01338b805009,0x500a0c0402804ce2,0x63602805060782c0,0x2280f17014028503,0x280530000280a01,0x5014028800014,0x40080131c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_1 : LevelN true n41_T 5 n41_d5_1 := n41_g5 (decHints n41_P 175 [0x15f35f96f02000,0x71f012f11f045f0b,0x4f073f45f0243f02,0x1fbb33f02f4f002e,0x55f00042f004404,0x4473f52f051f1e,0x664e0200060260,0xa1fa3f93ff6f83f,0x62f0c3fa3f0b3f,0xf3b100c3f93fb0f0,0x3f000d3f00c1f0b1,0x1083f602e10100d,0x62f00b1f07f63b61,0x6b65f0d03b03b00,0x3b6003b0072fbb,0xf6b0f000a0f63b60,0x62fa1fb3f06b0c3,0xb75f66206b8e06b,0]) (by decide +kernel)
def n41_d5_2 := decStates xRoots6 wBank 9 48 [0x13c4000a0680511,0xa100051105080,0x5005112402802788,0x280288800620,0x402688008e013c49,0xe2400a0c0023,0x3523c0007048d506,0x286a6a8106a47970,0x76618e056593c000,0x2000502428828100,0x50c700028101444,0x2932144140807,0x664c8001e0a0a20a,0x2afd0c03acc97032,0x29b80c8a03c040,0x10c0005c70064440,0x300c86000920c03,0x6683464063640003,0x80d0319a0431818,0x2018c5001280c668,0x1000400806414200,0x4445480016200322,0x111b80304088e80a,0x5500034446c8000a,0x64ba222a40047111,0x500080446c880445,0x12cd33404248999,0x39a280f02c50cd00,0x49061cd0c0003128,0x1830e686000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_2 : LevelN true n41_T 5 n41_d5_2 := n41_g5 (decHints n41_P 135 [0x10a1f0685f10063b,0x101100b0fb3f100,0x10100c3f0185f111,0x7f0602145bc00b0b,0x662017f0682f0201,0x11611ec1116a20df,0x6f23f96f39f03bec,0xf49f25e3f27f0269,0x7f37f00f3f2221a6,0xa3f85f257f225e04,0x1311000500310030,0x3e1f6f3b0f6f3b2e,0x4f59f95f2893f85f,0x4f5b0df0]) (by decide +kernel)
def n41_d5_3 := decStates xRoots6 wBank 9 48 [0x162093a0037104d5,0x387c6b03c5c41335,0x71f20c041f11e003,0x3038f906001400,0x228003a031288a00,0xe82506000080a6e,0x70101412a200054,0xc00058141283000,0x602506000a818094,0x38c812830000e0,0x5090002c04094140,0x681282800f00204,0x66800540931c000b,0x420b049ca0016824,0x7025063c82c12728,0x38c99c830000e2,0x506000a818834180,0xa906638000e0c41,0x4551000076798e00,0xa45418000701014,0x18002d2299a00058,0x24d19a00038b88a8,0x1366384134438000,0xe080aa0c0015,0x1a0a99a0001054cd,0x54c70002c2a63800,0x38002e1531c00d00,0x4ad37854ad080548,0xa9d8790a95a210a,0x46038682a7601c04,0x70a9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_3 : LevelN true n41_T 5 n41_d5_3 := n41_g5 (decHints n41_P 66 [0xf02bb014f13f000b,0x4492f092f024f024,0xc1f009c007007000,0xb0b40413e0d3f0,0x306762e0770011,0xc1f0b0bd3f0c1f0,0x3e]) (by decide +kernel)
def n41_d5_4 := decStates xRoots6 wBank 9 48 [0x38354000a040e111,0xe0401020cd00028,0x1010638102e083,0x4084449a04041961,0x4000a042229c0002,0x607010214411,0x70420c0403820c6,0x708f8a8708f00010,0x4238000a0e1aa040,0x438670fc38570103,0x6950e20c001f,0x1c31800030387106,0x1a000bb44c70800c,0x5d086380004843,0x2040e91ec80e91e0,0x110a47800141d35,0x20299a0f1e014cd,0x1a0f1b0080a82810,0x69280a4783e2c053,0x40d029aa0f16814c,0x14d50031c0a6a82,0x600884053b000ae,0x7805450000221015,0xe5302a2800038,0x53b02c0d01015180,0x3f010150c1f8080,0x50038080aa200,0x4180003038080aa2,0x20029ac00058dc0a,0x3480a4f02c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_4 : LevelN true n41_T 5 n41_d5_4 := n41_g5 (decHints n41_P 144 [0x5f683f200683f6b0,0xf0bd1f004034f12a,0xb06b00e1f0000ba2,0x34f110034f0c1f6,0x2f045fe1f0090f2e,0x20117f45100b0b4,0x10b0b2e167f30f11,0xf0b67f0b110b0b11,0x10bbc19cbc111717,0x3b1422f20469f20,0x2cb14f05421f6602,0x88b5f28244f5b1f,0xf52006144fb5f628,0x6f00062f006b0507,0xa3f0f]) (by decide +kernel)
def n41_d5_5 := decStates xRoots6 wBank 9 48 [0x27814ce27814ae,0x2c0a8303c1605318,0x1401605418002c0,0x28a000060b02a0c0,0x45a0545000075a01,0x23c003c061b20003,0x5800028186a81018,0x22e0c370003c061,0x44300049010310c0,0x45e0613c00018081,0x124540c418080c23,0x3000062a0620c00,0xe0c418004903831,0x7020030618c00018,0x13a0310c00460186,0x19d018860009,0x106447800140c35,0x71920c00050c8d5,0x3038c906002d4,0x300848668d92c4b8,0x668000e021220ab,0x40e0d1218e000d09,0x2c486382c4853,0x142431400171218e,0x1274cd10c64ad000,0x6c8000e9d31c000,0x1aa0d2993a00170f,0x2b8a66a8006c53,0x1a0233408630119a,0x20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_5 : LevelN true n41_T 5 n41_d5_5 := n41_g5 (decHints n41_P 118 [0x3b072fc20df3b3b0,0x72f72f65f1e03b00,0x65b0df95f3b3b92f,0xf60203b10d422f20,0xe659f95f3b623fb0,0x71f71f3b663b6772,0x6f71f0dc5f04fb2f,0xde4f02ff4f0d0d9,0xf67c776777c5fc5f,0x3bb0f6b2fb2f0de4,0x1c63b61c6639f4cf,0xfc0f1020c0f421f,0x614f00665e022e0c,0x285cf20006b000]) (by decide +kernel)
def n41_d5_6 := decStates xRoots6 wBank 9 48 [0x233400033200909,0x1a0025008cd0013c,0x185c04828013c023,0x4828100e02314000,0x80231400040380,0x3340010020090508,0x3b868d5000fd0c,0x1cc6638009e1a334,0x423c08070698e040,0x8f078d85c63810c,0x211e482e11e312e,0x380b29d240423e34,0x782cc70017016639,0xb29c080b21c004,0x5c8700010166381,0x40b98e040b94e04,0x28c70027c5463800,0x3800062a31c00491,0x33698e005a9b4c,0x1cc7268100e6380,0x63800940731c4604,0x11b2798e003501c,0x10c70813408638,0x44388c200431cd61,0x10e008e128c70812,0x331c206a21c209e,0xca0800cc764840]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_6 : LevelN true n41_T 5 n41_d5_6 := n41_g5 (decHints n41_P 140 [0x222034fa5f2203f,0xf021e08055f0254f,0xf02002e24e0df277,0xbb0d0803f052f79,0x4a2fd1f63f475f62,0xf01e1072f441165f,0xa5f449072f175f25,0xf69f989fa2f53f00,0xfe1f21f21f22f22,0x44621f020c0f020c,0x65c025c0220f02,0x46d5f4467c67c666,0x9f1101449c007004,0xf64675f2074440f9,0x4d1fa2]) (by decide +kernel)
def n41_d5_7 := decStates xRoots6 wBank 9 42 [0xd1693a00172d0d9,0x1e2d3341e2d2b4,0x31699a00280b4cd0,0x4d5000d85a6a8000,0x522d354000716,0x4d020d0ad020d08d,0x34087223400041a1,0x500010e466810e45,0x6b031420034998,0x2d40003050350508,0xd00028406a82840,0x219a6c0215a6c021,0x569880846800d80,0x19a0031010cd3101,0xf13808669349c04,0x3a4a334464e0219a,0x1828c56982885004,0xa294080a21400d,0x28c500010147281,0x431400472540004,0xa9708010c508138,0x84006629d420033,0x1ad2e1001a0ab]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_7 : LevelN true n41_T 5 n41_d5_7 := n41_g5 (decHints n41_P 235 [0xf3cf24fb5f44f44f,0x287f2a9f222e6f19,0x5229f81fc6f22002,0x1fd6fb9f61f91f,0x97f33fe5f002284e,0x5f2200222cb9c600,0xf664f223e02b6f60,0x3f3e02012049f0f1,0x7ff5f00f3f2215fe,0xf5cf254f57f51e04,0x202e5f3e277f0043,0x5152218e0112e020,0xe050161629e05001,0x18e0110022000552,0x47f00135f127f22,0x225e050170f158e,0x57f0100f149f5e02,0x3b1003b0110224e0,0x1e2097f1e010101,0x665e04e20f1f1e02,0x6cf0047f37f022,0x9f24e0df00662cb0,0x2299f64f222c]) (by decide +kernel)
def n41_d5 : List (List Nat) := (((n41_d5_0 ++ n41_d5_1) ++ (n41_d5_2 ++ n41_d5_3)) ++ ((n41_d5_4 ++ n41_d5_5) ++ (n41_d5_6 ++ n41_d5_7)))
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := (LevelN_append (LevelN_append (LevelN_append n41_l5_0 n41_l5_1) (LevelN_append n41_l5_2 n41_l5_3)) (LevelN_append (LevelN_append n41_l5_4 n41_l5_5) (LevelN_append n41_l5_6 n41_l5_7)))
def n41_x5 := toC16 n41_d5
set_option maxHeartbeats 0 in
theorem n41_len5 : 378 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 378) (nx := n41_x5) hs n41_cfg n41_l5 n41_len5 rfl
def n41_d6_0 := decStates xRoots6 wBank 9 48 [0x90da1a0d0306cdd,0x3e0d0486ccf00008,0xc101b438701b2,0x41b3341a020d9ba0,0x400030106d0d0780,0x686cd7018343667,0x364f8a41a1b35c0e,0x186cc70206c8f100,0x68c800141b354200,0x4021337800060084,0x99ae060a04cd902,0xd02818266e81c28,0x4266e800060609a,0x341c0a090999e052,0x2450999e00038242,0x14266e870264f81,0x1333ca0050999e02,0x2e360284cd701814,0x4814266b81c0a133,0x213378f405099ba2,0x4d0d1204c8f0b01,0x47978264f8000602,0x30384d070204c,0x13509d00028266a8,0x2658f95e158f15e0,0x450d0187c241143,0x1082422768000409,0x60808a1c380893e,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 := n41_g6 (decHints n41_P 355 [0xbc056c2f7cf61f1,0x53b3b03b130f051,0x1fd9f58cf1ae03b,0xf11bb200200b060b,0xb00030f005058a1d,0xfa0f1e001f0000,0x1df0771172002070,0xc00700070007006c,0xc2e0611601c000f9,0x61f0001c6e026b21,0x1011b82f01c5e01c,0xf1620f06cf20f40f,0x611f1616111b669c,0xacf11611ec1112f1,0x20f6102f25f00ec,0x41f115fe9f21ba7f,0x1f6bb00690f00f9f,0x63f06f0bcf000af5,0xf0011f111600651f,0xc61af0540df00681,0x540df67c00881df3,0x7c1e051fc20df006,0x66003c6600060ccf,0x1e60b6dcf63fdcf6,0x53f2af21b74f067c,0xb000bbbb011b16f0,0xb0b0b2002d2fecfb,0x41f53f5c73f115cb,0x5c45f70f33f5c5c,0x3f6eb1df43af0fcf,0x81df471df6000667,0x626b260023b0663,0x1c02f615f40f6110,0x1c6663b612f1c116,0x10011001153b13b0,0x590802258cb152e,0x32f]) (by decide +kernel)
def n41_d6_1 := decStates xRoots6 wBank 9 48 [0x1133c0003010450d,0x448f100449f01834,0x13540621089da040,0x9d3da809d000282,0xc01092320250,0x60921a0a00848f9,0x490d120488f0000c,0x7978244f80006020,0x20305048ed020488,0x28246a80c42123b,0x3333804091999a00,0x3a03010cccd01820,0x533c4233274a8332,0x50d0a8f48f040547,0x1747a4780c04081e,0x35918e1001a08c5,0x1060568106046840,0x41591e00020c0cd0,0x82b33c082b2bc0,0x3b15a0a0c1d8e500,0x6c628001476395aa,0x380a010c9dc00051,0x50c95e0002804328,0x32838006a1933c6,0x340c1943400070a,0x19434003e0c99e00,0x2e080ca0e0001020,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_1 : LevelN true n41_T 6 n41_d6_1 := n41_g6 (decHints n41_P 606 [0x2002990635f2cb25,0xe0444005054511bb,0x5f0000b00032f441,0x11605cb9943f1e03,0x7e0200026b252e05,0x11601c5e0660001c,0x1150110101161001,0x742f111b11100101,0x655f1b1f21b42f3,0x6dcfcbcb0063c600,0x52f21b67c660b655,0x2002251df00bb1b1,0xf5545c1445c5c499,0x989f83f5c5c55f52,0x55351df006b1f329,0x2f606120220023b0,0x501c60c61c66b1f4,0xae17101e13e01100,0x5e10011151e1010,0x1e044009900462e1,0x1119901a1f5e0a1f,0xdf6e21e101011440,0x2cb209c0605e29d1,0xbc6c3f61e209c09c,0xdf76000671e2b3f2,0x441e620060226f71,0x607f6114c1df5c64,0x62fbc1165c667c1e,0x6f05e23d1df6e25c,0xb22295f220a3f09,0x79ff6f0b1e20a0f0,0x24d1df1e224f220b,0x843f0800251e2022,0xd1df7e28889f93f8,0xb0024cf1e202225,0xb0b70f04f0b0a0f0,0xcf00065fbb228220,0xb0f02219fd2fecf3,0xf1145c5c40b0b200,0xc1f34f5ce1f92fd3,0xb110b79f17f5c5c,0x45c1402bb05c67f,0x15c0b0b45c1402bb,0x312022011101101,0xc3b64e055e06201,0xe05000b20df1c022,0x3b285e0551e02023,0xb20df1c003310c1,0x1200200222001c2e,0xe1df002000200012,0x2219e011008e1df9,0xb20df0013b171f2,0x6b3bbb03c6b63c00,0xbb1b2f3b20454040,0x51df023b2f41df02,0x6b46b0]) (by decide +kernel)
def n41_d6_2 := decStates xRoots6 wBank 9 48 [0xe064cf0e064af,0x1432868080a193b4,0x1c0a1941800020,0x2828001a020ca1a0,0x41a1941c00070106,0x31c000b0c98e0003,0x5064e50005c32,0x25ac768001419314,0x66b8fa016b972210,0x15c159095e559017,0x6a82c12983b42a26,0x4a150f95a0005a60,0x282db05a80c2e1f3,0x2010c1d6000a488d,0x60f105004307885,0x182ae46182e44201,0x60e5018283072854,0x536442b72d406210,0x48f110949d110044,0x31c0002509aa1512,0x3b64d70000d44,0x18028c0540c013a4,0x18200c014a000080,0x27c0000a0600a380,0xa0600a70050300,0x4640005030051800,0x6009d2000681802,0x10018027c974]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_2 : LevelN true n41_T 6 n41_d6_2 := n41_g6 (decHints n41_P 548 [0xf4af2cb145140140,0x4f0f51df26c282c5,0xb0e0b0000b3b282e,0x3b2201e20ec3b003,0xb44014410688023b,0x44004400991e13b3,0x1e021c21e099ec3b,0xc13b0001c03b6b6b,0x222003b01c06611,0xe021c0212121c020,0xc06b2e06b116b6b2,0x1c011c1b2f221001,0x114d11770df23b0,0x11014d7b7b1102e1,0x26f8e071e0440110,0x223b11001011f4f0,0x3b8822113b3bf4f1,0x35e04ab3e03001,0x17b7b013e0dbdb0,0x19c1016118080110,0x166111616118811,0x20131e100111300,0x31112231e100111,0xe030011011311101,0x111dbdb22014e031,0xb221110112010103,0x115b5b6e2313aba,0x1502e1010115011,0xe0440501e1011212,0x1e07001e2885e071,0xb1611161e411013b,0xdf070b04d0f201b,0x111e01e52e0300cf,0x1e1010100050030,0x1123f6011611e3f1,0x151e10184f011051,0x6e5fec694f2e1311,0x707073307020fc0f,0x50b6f4e07052e075,0xb003f682f069f6b0,0x5f00027f13f14f06,0xe053e06b0a5f1e00,0xc0f664f1ecb7f6b1,0x1e15154e10136f01,0x1100349f1c7f1110]) (by decide +kernel)
def n41_d6_3 := decStates xRoots6 wBank 9 48 [0x13e400200300519,0x31030051924018,0xa624800018028c8,0x303005110002c0c0,0x4f90488802748001,0x36844013e48e2200,0x22009b20011004f9,0x51c018880274800,0x28f8028d0000a410,0x2870007c0136c000,0x120143400050480,0x340900a1a0001,0x13b4000b0480507,0x5a2104804ed37824,0x102402961e412013,0x60386812014b00e0,0x41201418ee09009d,0xa4500a1c0003,0x3900a38021c804fc,0x381a1c804fc00008,0x4805160006872014,0x5000540267800163,0x42a013b84e15009d,0x97c001c004de03,0x28b001b601379b6,0x2810013e00007040,0x14700002028051c0,0x205009bc000d0140,0x1bc001b814028703,0x781402670800a01,0xa014381e05009dc,0x78]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_3 : LevelN true n41_T 6 n41_d6_3 := n41_g6 (decHints n41_P 319 [0x3f06a6f15af301df,0x87f1100354f10511,0xb082f14fb9f111b7,0xe10101157f3f1101,0xf011011f5f105af2,0xdf0700105111003,0x1e050011003003cf,0x7f3fc7f151022f4d,0x301df2e101011050,0x69f011011f5f122f,0x1184f01011051110,0x65cf3b62e101136f,0x6606af6075f021f,0x21df0a2f246f07af,0x7f0e2f0d1f2d7f0f,0x531df00431df004d,0x26f631df032028af,0xaafa2f009af0202,0xf0e7f0b5f44f0d1f,0xf0010b0b044f00d1,0x60f7f6063e0a2f77,0x6b3b003b003b1e06,0x5f0e2f0f21df0400,0xaaf00431df0040b,0xba06b006b23fb5f0,0x110101133e101006,0x6f03b061011e3f61,0xf6c0fccfa9f03b6e,0xb013f861df00761d,0x1df0d6f00a9f0bb9,0x97f21f1e0c6f00c6,0xe0e6f091f02cf75f,0xf3b60bba61df3b3b,0xbbb61d]) (by decide +kernel)
def n41_d6_4 := decStates xRoots6 wBank 9 48 [0x500a1c4802804de,0x50028050e000b0,0xa2c000181402870,0x602805160002c0a0,0x40003814028b0006,0x51a000a40a0145,0x20014028e0005c05,0x5e001e80a0147000,0x3c48012bc000c009,0x7010050d00090026,0x20003808028a8001,0x5150003c340143,0x190026d8000e1a,0x38012bc0077009ae,0x7804cf0017002679,0x12bc080123c004,0x50700010026781,0x5c026b8001e0b,0x14013d420030098e,0x9720005004d5000,0x25c8c414013e6480,0x1e20a05804f12380,0x2802688001401,0xc3537400a3009bc,0x29ba00048d4cf000,0x7004946a67800043,0x24c3533c000f1a99,0x1a9ae00018d4cf00,0x570001c6a6b801b8,0x291a9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_4 : LevelN true n41_T 6 n41_d6_4 := n41_g6 (decHints n41_P 486 [0x29f6bd61df0d014f,0xdfbb91f6be61dfbb,0x1df3bec3b91f0f61,0xf03f861df761dfd6,0x3b2cfa5f063b6d6,0x97f0006000b0bc3b,0xb67c00ec7c00ec7c,0xcb00b3c82f60d0d3,0xb3c00cb3c0d81df,0xb3c0e81dfb81df0,0xe6f0e0f23b00077f,0xf23b00a2f02f0f00,0x24a1df00a9f05a1d,0xa04a1df03b60d1f0,0x4ea1df26b044f06b,0xdf26b6b9aa1df4b0,0x29f0bba1df004fa1,0xb1df5a1df066b,0x1122110012010c6f,0x1df144111b1df114,0x1091f1010110b1ca,0x92f111a3f0110101,0xb93342b1df201f1f,0x16bb43b1df20091b,0xdf43b00091f0b1bb,0x606b0a600d6f00b1,0x161e122110012010,0x76101011bc18c1df,0xf1f07f19c0010110,0xdf1c511c106b03b1,0x10103142f1506cd1,0x2110011ee1df0121,0xdd1df11c101126b,0x100e5f01101e3f1,0x11010140f164f2e1,0x54f87f1e10111010,0xf3f14d1011101011,0x110111011011f5f,0xf0610154f1101011,0xf54f5187f106b0f3,0xe0101ae0b6f3e049,0x1f5f010e3f0116b1,0x6f1b9f10116b1100,0x3e005f0001012e0a,0x225106b1015e011,0x225637f45bc657f,0x4a4f0b006b45054,0x5a4fa47f6454e0df,0x40437f040b]) (by decide +kernel)
def n41_d6_5 := decStates xRoots6 wBank 9 48 [0x3a47b746f0032c9f,0x39ae0012130cf003,0x3814868b0000f2,0x5150001c04434540,0x158866b8000ede21,0x2835c0036219ae00,0x5ce9023308f0001e,0x6840072931ccc062,0x4144640009030510,0x1e060a21a000401,0x4640007030511500,0x90a21a00010a028,0x7048510700008,0x108286790828578,0x8a8001e020a21a0,0x50c1445400070105,0x23c0e0d0a1ae0003,0x28678fc285781028,0x5c00170a1ae001f8,0x7038510700254286,0x2000181c28838001,0x50f50001d701445,0x2f8001414354000a,0x18e90001e546bacc,0x62a42a062b410150,0x200040e00c8c8540,0x200c8c800700637,0x1180010064653800,0xc6e8002e0803222,0xe0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_5 : LevelN true n41_T 6 n41_d6_5 := n41_g6 (decHints n41_P 355 [0x443e1446cf104a50,0x1b2e13c3c16b0111,0xa2e03b0200b3c6c,0x10d50df0063b3b80,0x12baf641df11001,0x1441999141122110,0xb2e10b0b2e1c9f0b,0x101111e2102210b0,0x12d41df711001e,0x1117611441112211,0x1df10bbc111bcbc,0x608f3bec85f699f5,0x930df000b1cec3b,0x11a0ec1c3c203c42,0x10012baf641df110,0xaf0b441499411221,0x10b0b1110b0b2e1c,0xdf0a41df003018f0,0x63b03b5ec6013a1,0x352012caf20c41df,0x211741df101661c1,0xf1185f611221013b,0xdaf12f1c1113b199,0x611611acf11108f1,0x37e01b2b3e19cf1,0xe0500053532e0300,0xfe05353ce0ab0032,0x50a31dfde01e50c,0x2028f62f0df23f6b,0xf6b076eaf623f208,0x60600063e06b0638,0x1df6b0553e02f0df,0x11f1110225074]) (by decide +kernel)
def n41_d6_6 := decStates xRoots6 wBank 9 48 [0xe818dd32818ad,0x140c8a8340a06374,0x1c0a0645000360,0x6370000c031ba0,0x15a0019018dd0003,0x680048063344806,0x1a06454000306819,0x74460d031b200038,0x5000800c6e8800c5,0x15a040311a7c0315,0x6680008063b40806,0x44031aa0002018,0x3818d50002c0c6a8,0x4548400606314001,0x118ad32918ad2e81,0x811172091115a7c,0x75b4222f48e222f4,0x456800444e800445,0x1ccdd003349d0188,0x668001873370000c,0x1e052099a0022904,0xa380003814828a8,0x70290514000580a4,0x4fc000b8826e8000,0x3ab93743a945c,0x51f22c0f028f8cf,0x280f8cf0001c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_6 : LevelN true n41_T 6 n41_d6_6 := n41_g6 (decHints n41_P 640 [0xf00033e020003000,0x22ec1351df0140d,0xc0f61148f591df66,0x5f006b258f0691df,0xdf003b00161df00a,0x140dfec3e06b01f0,0x82f6022ec1471df0,0x671df6a7f040dfec,0x82f666381df3b1e6,0x1c663f0df040dfec,0x2260581df1c67766,0xe0cb0005f0dfec10,0xdf006c2e0655e022,0x660054e022e0091,0x1166ecfaf1bd1df5,0x1615f0df611ec161,0x22011cd1df3e19cf,0x1122208211dd1df,0x1e21e0112122011,0x1df000200ae1df00,0xe02000200112e0ed,0x21c1f16f0df21122,0x1df00220029f0df0,0x5f15ce0fd1df00be,0xe1df220002028515,0xdf00de1df001e25c,0xdf141f1fafce00e1,0xb721b1b622500af0,0x1b682221b671b001,0x1201011ee1df1010,0x1081221ec110ec0,0x522ec61e02000206,0x2202221e0ec08,0x2016e0112e01f1df,0x2029f0df01616012,0x112e011e010113e0,0x113131e11e010010,0x33e020003000100,0x1121220110112100,0xe030001100200030,0xf10031100032e051,0x1df104d1000184,0x12010513073b1310,0x1011ee1df1001df2,0x1e1b7f094f011011,0x84f1011ab1ab0105,0xdf113b11224e1011,0xb0bf013b1b2e1501,0x1df701df3bcb223,0x63b571df1e67c669,0x66801df701df3b66,0x221e06cb3b6776,0x1df00cb000600b0,0xb0b56f00b1e01bf6,0x21f002220b08cb00,0xbbc02a01df8e0,0xb0b061df3b0003b0,0x491df0b0b000b0b3,0x223b500c3556f002,0xf60b0601df9b06cb,0x2bfd01df03b75f68,0x68f2bf02bb]) (by decide +kernel)
def n41_d6_7 := decStates xRoots6 wBank 9 48 [0x71f1ae00018f8cf,0x38d700016566f000,0x1c0a6e45800053,0x32c2f40005371ac0,0x24cf00070126787,0x670a83a093b8001d,0x40504a1a000e824,0x3c00070282506000,0x6024ce00030126,0x1276800640933c0,0x8c000204a1a0b01,0x93b400070102505,0x7068250705868,0x7024cf001e012678,0x4092bdbe092bc002,0x24e70011012638a,0x63800160931c000b,0x704a0e000b824,0x824ed37824ad118,0x26280014093956c2,0x400326719e000502,0x620cce000310667,0xa4543400cf23c00,0xe0522a0c00010,0x74d0de0017114cf0,0x26ccf968de004d11,0x39450549b2bc001d,0xb1c9ac0003808,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_7 : LevelN true n41_T 6 n41_d6_7 := n41_g6 (decHints n41_P 401 [0x23b68f011df02bb,0xdf00a006b00011df,0x3b0000bbc006ba01,0xbd01df0e0b1e06b,0xb1f0df211df000b,0xb0b45112c5237b0b,0xbb63bf355406f20b,0x66d5f3bf67c3c666,0x2d11df0d9f556d5f,0xb00b0000b078f2cb,0xb078f0000b0b88f0,0xcf406f20bbbb51f0,0xf67c3c666bb6d5fb,0x1776d5f66d5f611d,0x46f208af811df46,0x2226501df291df,0x2a2f0930df0a81df,0xf2026f8cb00078f2,0x2f60b37f0c81dfd7,0x3c2000288f03c02c,0x667671b1b06f2034,0x7d81df447677003c,0xaf44e81df0001199,0xf2e099f4f0046f06,0x391df0990644604b,0x22060930df0811df,0x8191df04e202e20,0xfe03356655e01cbe,0x61c600fe0091df0a,0xb4121df0641e099f,0x5f5bf0421dfcb06b,0x21df67c3c666bb6d,0x6446776d5f66d5f2,0x667c66dcf0af0066,0x6bf0cbcb821df026,0xb921df0b00b00b0,0xcb921df06bf0000b,0x752e073e04b4b00,0xcbc2e07cf6e05440,0x53c7565574b4b503,0xdf3030c21dfcb064,0x3b2e03b00022c21,0x3b03b003b3b00]) (by decide +kernel)
def n41_d6_8 := decStates xRoots6 wBank 9 48 [0x2a5c808aa5ccb86f,0x1954ae001549e0d1,0x12f33c0008701ae0,0xde000b9f4c70007,0x4054cf988df30,0x82a7681c10153b8,0x20a95a020a95a030,0x5a0152bc16152bc3,0x579f82a4785c2a57,0x548f00054af99054,0xa95a0e0a956000,0x40e152b84e152b48,0xb8e0d700008706e,0x706f0000e3835c00,0x9ae009993e000b0,0x70034410678000ee,0x40a0845800840419,0x43400240419e0003,0x20422a000180810,0x20af020208f0001c,0x35c00040419e040,0x30b821070002c1,0x20db0800c106380,0x768005c0836c0078,0xa041aa0310820,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_8 : LevelN true n41_T 6 n41_d6_8 := n41_g6 (decHints n41_P 404 [0x54e1be035e074b4b,0xb051401010aae10,0xcb060060e41df2e0,0xb4b53c65574b4bcb,0xd21df07bf042e074,0xba1f7012d21df000,0x531df00079af002a,0x7aaf002ab77af373,0x1df373631df00033,0xf0e2f007300077f2,0x40417bf003300798,0x54e0751e01105544,0x50300331df505500,0xb0b098f445050b0b,0x56e07af00e7f1e00,0x34e0db0032e075e0,0x9af5e033e04ab7e0,0x2ba208200e7f5ae0,0xc402b1062f0df6b0,0xc04f2f20405a60bb,0x400b3c0e41df43cb,0xbc31f3b6b6b051df,0xf13c006b850df0b0,0x17af2a8f00b3c04b,0x66f021c31df066f,0x1df08bf400200211,0xbbbda1df0b44004b,0x30f0009bf0001100,0x1df0096f4e0c31df,0x5b1df0e31dfd3ff3,0x32f059bbbb90bbb4,0xbbb0b0bbb46b1df0,0x11a030f0441df0bb,0x2118bf007bf4010,0xc1df7331df070020,0x62e0771e0110bc79,0x31df003b0e31df67,0x6b260021e0110315,0xf101028f61c60002,0x85f638f68e0e3,0x6b]) (by decide +kernel)
def n41_d6_9 := decStates xRoots6 wBank 9 48 [0xa041e21705020f1,0x212c000281068800,0x3008109400c0e020,0x830007e08338061,0x1c083a800030382,0xe1ba0001070dd52,0x3857834384f8010c,0x619e0007870cf078,0x70000c3867802681,0xe1c35c00950e1a,0xe1ba0014870d700,0x386700c385700170,0x2108f420de00018,0xae438e8ae9a8fa0,0x3295a023295aa41d,0x41d3766c652bc76,0x699e004f874cf000,0x5000a83a6b800061,0x4141d2f400e20e9b,0x570843a5ecdc3a5e,0x3e0001a14cf71874,0x680078053752c052,0x202029ba0029814d,0x14ed078080a6683,0x3c04054341e02,0xa86800a00202a1a,0x3010]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_9 : LevelN true n41_T 6 n41_d6_9 := n41_g6 (decHints n41_P 374 [0x650606668e032e03,0x3f0006b06fe06656,0xdf6eaf60006b4e0e,0xf109af6b0bfe0a31,0x7e184f13131366,0x11e05ae060b60606,0x6fbcbce7f0d21df1,0x10009bf441df4e06,0xcb223b1102259e13,0x6b4518f04b6b1e1,0x104a4f0ba41df0b0,0x1c41df0b45541df1,0xb41df15a4fa641df,0xb10404c41df1041,0x41dfae179c110115,0x1baf0b11b9e10b1b,0x63c4463c67c66441,0xb1c1cf41df6b6b00,0x603e10112120666,0x226e17112e071e1,0x6c03226c6c3336c0,0xb60223b206c6c333,0x151df6047b1df26,0x3bec251df6643af2,0xc23bfc21df7b1dfa,0x203b23b17c06b0e,0x3227b23b351df353,0x2c2e31b3022023b3,0xc4bb1dfbb1b1bbb3,0x881dff9f451df53,0xf5cf62266491df1e,0x1bf90fc51df061d,0x1df27f006b0691df,0xb8f61bc1df058f16,0xb0abf601dfc8f03b,0xf0df00222bbf08c,0xb282cc1dfde0e6f0,0x2dc1df0c361df28f,0xdf3b461df3b022cb,0xfbbf561df0282ec1,0xbbfcbf7cf282fc1d]) (by decide +kernel)
def n41_d6_10 := decStates xRoots6 wBank 9 48 [0x545400360101515,0x520202a2a0003808,0x299e0706814d7000,0x26b8100a4783c5c0,0x40017029ae000581,0x1814c7078d80a63,0xa6e801680537420,0x54000a029ea00168,0x621014ae000280a6,0x40547000420299,0xe0202a28000b,0x537800072b01516,0x717015160b034,0x295c001b0580a8b0,0x26b0007e053387e0,0x1e0702a0c000581,0x4180050038150600,0x7a02a28000181c0a,0x1e0001030dd0001c,0xc1867800920c3,0x60c35c002a061ae0,0x1ba0014830d70001,0x8186e000e80c,0x120c2b80016061bc,0x1830ae0012418671,0x40c35800030619c0,0x1ac0003830d6000a,0x1d0186e000520c,0x2191ba219c17a,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_10 : LevelN true n41_T 6 n41_d6_10 := n41_g6 (decHints n41_P 563 [0xabf3b0cb8280d1df,0xcbf02f40df21d1df,0x20222d1df0078f,0xf19a1df56f0bd8f0,0x200b0851dfbb097,0xb468f110b220b1e,0xb3e091f000440999,0x3b000b0b1e0bbf00,0x6aff61df00113b,0xb0006bc20df660,0xb9a1df6cb80b1e08,0x2cf1e09990b00060,0xe00b00abf2e00b00,0x771172271e02071,0x7071e07000b21df,0x66ac1df2fd00b9c0,0xd1df20071df006b0,0x821dfec1df250df0,0x20006b05c8f171df,0x611601c01c0b6f00,0x26b26b2e03d058f0,0xf01c3e005fe5f5e0,0xb000b6b5e002f48,0xb000b2e04af0005,0x4f51e0f51df2e00b,0xdf3b171df03bb8f9,0x1e06bf561df3b211,0x6cfb8f0850df3b3b,0xb003b0003b921df,0xe0361df0000b0533,0x1df0000b00b660b5,0xdf3b3bec0053e046,0xc3b00f7fe61dfc20,0x3b0c61df3b03b3be,0x2e03b0000b00b0b0,0xb2bf1e0b2e03b0b,0xb6b561df1e06b,0xbc0bc011dfbcbc,0xb00b000b00cbf0,0x200b00071df0000b,0x674f340df3b0223b,0xdd71df048b1df26b,0xcf643af20ecf6bb0,0xb1dfa3bececf60df,0xfc71df0d3b421df8,0xf0d04c20df20611d,0xd60d040420bcffc,0x11dfec06b0ec2d5f,0x3b6081df7c281df1,0x63b666771df340df,0x7bb16f7c63b6772e,0xfdbfbb77bb32c2e3,0x771df660de8f801d,0xfbb0d771e0d3f0df,0x7bb32c2e37bbbbd2,0x1df901df281dfbb7,0x1e0da7f74f660dc7,0xbecbbbbd2fbb0d77,0xe3b221dfe8f0d0d3,0xb3b760d0d3b3bec0,0x71df3bc20df3bec3,0x760d0dec3b005bfd,0x6d5f0d60d67c3b3b,0x1dfec66760d60d66,0xc7c3b7c667cdbf11,0x3b02260281c7c777]) (by decide +kernel)
def n41_d6_11 := decStates xRoots6 wBank 9 48 [0x5a8c8cf068c89f,0x34646b800063233c,0x235c0007191ae003,0x200038c8d6000a46,0x33c76872b404872b,0x6d01090ad0000848,0x4243340002121,0x3890c7068908f0,0x15a004e91e9d1bc0,0x6680004423b40442,0x1e0d2115e0001108,0x9466e8001a423,0x86721ba009c93e0,0x27400532f4a63e80,0x3958048a800a6,0x9150000c1a02434,0x3034048c8000e0d0,0x45e800c802364001,0x13a0010008dd1000,0x22f4bc02275ca02,0x89d00178046e978,0x22b40617011dae60,0x45681004469f00,0x119a0002008ed02,0x4d000fc047680008,0x3f011]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_11 : LevelN true n41_T 6 n41_d6_11 := n41_g6 (decHints n41_P 387 [0x1df04ab1df5f0df6,0x1df3c4bb1dfb4f68,0x413b6ab1dfab4f78,0x10404811df781df0,0xc3b00121df681df1,0x1e204e202223b3be,0x6c006c5220000b3c,0xfbcb6c61ecb6c000,0xb6c006ca81df22cb,0x1df981df6c6c1e0c,0xbc81df00cbcb6640,0x660b66006660b000,0x7f00440b60bcb0b6,0x1df0000b1e00b007,0xb63fc81df000a8,0x4473c7767c774400,0xf0063c030df391df,0x766030df1c1c291d,0xfbcb04af1e202227,0x6c020f51df20228,0xe011021c64822202,0x551e0751e05b5b5,0x3d0791df225e06b,0xe0500025f591df1e,0xbb7fb8f6ebf006b1,0x3b0068cf050df3b3,0x208222fb3b6772e6,0x111001102e100111,0x351e100110281188,0x31df5e212fbfba8f,0xbf222f91df22011c,0xe1df5e2022001f0b,0x22134f1891df4e21,0x8fbfb252221a1df,0x2e22e1df2202835f,0xfbf2286e28852f18,0xf2202001f0bbf002,0xf153f1ebf2e23e1d,0xb0361df228222a1d,0xb6e0461df3e0622c,0x20220c]) (by decide +kernel)
def n41_d6_12 := decStates xRoots6 wBank 9 48 [0x44011aa0044008d5,0x8d50002c046a800,0x3c0e0241400170,0x46280006070120a0,0x40078011b2100180,0xdc34669dc345e,0x200d1ba200d17a,0x60ecad0002c346a8,0x79d1aea41d95a7,0x18c8f0001e766b80,0xd27c20039e18e04,0x7c1a678101a47cf4,0x535c000b069ae001,0x6071b034d7003701,0x34d70003c0e0d41,0xc0e0d41c4607,0xe6435c00033219e,0x71ae00039e0d7000,0x70002c6e738000f3,0x4005d23c000b1b98,0x3880d70002c406b,0x1e2e2bc00d227c00,0x30b8d70003c5c678,0x6578000e2e35c003,0x2be8037cfc6f01b9,0x5a5780c5457a7c54,0x19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_12 : LevelN true n41_T 6 n41_d6_12 := n41_g6 (decHints n41_P 393 [0x3b51e20053b5522,0x1b61e21b61b671b0,0x2211103b3b46f122,0x822006a8f2213b88,0xcb6e03b000223b68,0xbf2022066f2280cb,0x91dffbf28822020c,0x7072cb201173e2f,0x164e22f1df3e2022,0xf113b1e21a1df216,0x13b1b5e11c3b3bc2,0xe101110224a1df20,0x1222082220cb1102,0x8221110113b3bd7f,0xb10111e2120113b8,0xdf047f00b1204e1f,0xf020b200b020b6a1,0x45c2e0b6f0df891d,0x10b0b11440b9990b,0x26607070b0b10b0b,0x441e6bc660262060,0xbbb0b0b16bc111bc,0x2020b7a1df047f00,0x9945c2e0bfafebf0,0xec0b063e0b1440b4,0xc6acfec60b2b0011,0x8a1df8cf7a1df60b,0xcb1762b03b023b3b,0x103e10761df10011,0xe101011104401cb1,0xba5af861df051163,0x60b402b0e0b01102,0x600b080029021ccf,0xbb300288f3b9a1df,0xe034b4b2e074b4b4,0xafabdb37b1df2532,0xbb1df63]) (by decide +kernel)
def n41_d6_13 := decStates xRoots6 wBank 9 48 [0x1e478009e57d046f,0x8b0cf240b0af001,0x447920002c33c003,0xde9c00144cf0050,0x4d0215e4d0211ee3,0x7808478009a0433c,0x4479286f118108f0,0x13c47a786f0012,0x863800d4479a86f,0x1c000f0598e00019,0x1602cc7000b0167,0x41663800060b39c0,0x31c000f0b98e0001,0x185ce7001442e,0x544b800061731c,0x70201c87001b4970,0x60741c00040398,0x218e100210e2300,0x2b35840066380020,0x1ba202017a0e2e9,0x50002c806a800404,0xb4bd168fa00a193,0x2e3d1ba001693a00,0x281a6a800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_13 : LevelN true n41_T 6 n41_d6_13 := n41_g6 (decHints n41_P 694 [0x4450a61df3e14b4b,0xe0e0f00b61df3e06,0x445000c1df5b0df1,0xf1b0d4aa1df1b403,0x600063e040ba1d,0x53334b4b34067445,0x1df1f31dfbb55bb3,0xe1df1e1011b4f1cb,0x10b101021212f6f4,0x215c141411c1df1e,0x45c1410b0245c140,0x1df1e1011451df15,0x1e90102121293f5e,0xf1db1df5c4141414,0x4f6e1df1e1011b4,0x13c1df1101021212,0x33bb634b4b315c11,0x1df1665c1132c32c,0xafbb1af600bb5ceb,0x9f7e1df5c5ce9f2,0x1445c665c5c1df11,0x752e07004b4b004,0xbb0b2e0d9f00443e,0xe14b4b404405000b,0x411b6e1011fb1df7,0xe41bbb0e1b700414,0x61df3b000441bbb1,0x11991e03b003b00c,0x1df014411ea1df99,0xfa1df99441e16bd6,0xdf1044112b1df991,0xb1df199441e10f61,0xe061e044111b1df3,0x99446600443b0992,0x8f00445b1df996b6,0xb1df6b1df099440a,0xb06f3af0daa3b004,0xb2b2b443b3bec0e3,0xb442e6bb1dfaa3b3,0xe09bf020023b62b2,0x20f91df21e04441,0xf2e095f200202020,0xc9fe1fcb1df6a1d,0xb440441df072f1e,0x4cf00fbf2e00b1e0,0x3fdb1df7a1df0202,0x4900099059f0caf7,0xf0bb1df020781df4,0xdf20024fb1dfdb1d,0xf000b0f1f0e31,0x1a1df20000f000b0,0x2fe1df029f0df020,0xb3f20f1df02024f,0xdf0b0b67f1c1df0b,0xb1e04440b62f2c1,0xbaf0df2a1df000f0,0x5f3c1df0b02021e0,0x11011717174e40b4,0x1021212c3f3f1df,0x1112c1df1e1bc111,0xe10116414147c1df,0x10511101e1440101,0x1ec1054e10ec0110,0xc1b2e188611221c1,0x77fd77887b7b7711,0xdf1d1dfc5fcc1df,0x4c00d11dffc1df25,0xdf2d1df81fbc1df8,0x1dfe4fdc1df77250,0xf6057f0600b0fdac,0x6661f48f6bd1df64,0xc163b110220023b0,0xb2f66671f6161]) (by decide +kernel)
def n41_d6_14 := decStates xRoots6 wBank 9 22 [0x2d189bcbd1b9bcad,0x70108d238fa791b9,0x4e0219a4e0215a4,0x84165a828165a80,0x7402cd53c82cb5,0x2932628001499394,0x7051ca170516a000,0xd50003c14628001,0x8c000a354001e05,0x30518a0001828e5,0x68dc4b8400662800,0x25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_14 : LevelN true n41_T 6 n41_d6_14 := n41_g6 (decHints n41_P 381 [0x31112ab3e1011122,0x14d115b05b011011,0x21e01011ee1df3b,0xe1df0b20026e0200,0x21e06d1df00b17f4,0x2002002002fe1df0,0xe1df507d1df5e022,0x20202808252583f5,0xd1df5e0220022002,0xb20b33f6e1df0b08,0x1022001e252e020,0xc117b7b101112012,0xf15b5b228af11011,0x11103b01105b5b26,0x3356657e01051110,0xaf61c612fe01c7e0,0x31e024e039f5e0d,0x659e0661e07b7b2e,0xe0b20df1e0636356,0x8f61c60efe01ca,0x61166b6e0b20df4e,0x2110161161110116,0x2611001162121886,0x1011581df1c1138f,0x1111c81611c1e11c,0x1f159e0166b12120,0x2020dbdb3e0331b,0x2200be1dfce1df,0xdf012201221be011,0xf5e02200115f1bd1,0xee02002ae1dfde1d,0xf0bc7c3f1dfbc022,0x2020f1df2e0ad1d,0x3b67e0222020200,0x3b0500]) (by decide +kernel)
def n41_d6 : List (List Nat) := (((n41_d6_0 ++ (n41_d6_1 ++ n41_d6_2)) ++ ((n41_d6_3 ++ n41_d6_4) ++ (n41_d6_5 ++ n41_d6_6))) ++ (((n41_d6_7 ++ n41_d6_8) ++ (n41_d6_9 ++ n41_d6_10)) ++ ((n41_d6_11 ++ n41_d6_12) ++ (n41_d6_13 ++ n41_d6_14))))
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := (LevelN_append (LevelN_append (LevelN_append n41_l6_0 (LevelN_append n41_l6_1 n41_l6_2)) (LevelN_append (LevelN_append n41_l6_3 n41_l6_4) (LevelN_append n41_l6_5 n41_l6_6))) (LevelN_append (LevelN_append (LevelN_append n41_l6_7 n41_l6_8) (LevelN_append n41_l6_9 n41_l6_10)) (LevelN_append (LevelN_append n41_l6_11 n41_l6_12) (LevelN_append n41_l6_13 n41_l6_14))))
def n41_x6 := toC16 n41_d6
set_option maxHeartbeats 0 in
theorem n41_len6 : 694 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 694) (nx := n41_x6) hs n41_cfg n41_l6 n41_len6 rfl
def n41_d7_0 := decStates xRoots6 wBank 9 48 [0x60d97a000086cdf,0x2436578000c1b374,0xd9be000486ccf0,0x366e808365e8001,0xd95e0d0d93e0001,0x301b2bc1e1b23d4a,0xc366780c36579,0x21b35c00070d9ae0,0x13e000084cdf000a,0x678000c133742813,0x3a050993e000484c,0x58266f80004133,0x30999e030995e0,0x4cd70001c266b80,0x1f4497ad417c0029,0x7406892bc12892bc,0x26e80dd25789d125,0x40c12089ba1f0904,0x9044dd048482267,0x226e80c241133c04,0x34121f089da27090,0x70f844ed5d87c227,0x227d80c3e113b4c,0x37c0618089de010c,0x3044dd0000422,0x812113b4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_0 : LevelN true n41_T 7 n41_d7_0 := n41_g7 (decHints n41_P 1568 [0x5c41df131f16f2f1,0x51fbb06b03b3b001,0x53113077b007b00,0x759e073e026b270,0x21c0505611601c5e,0x7e063f003b3e026b,0xe050001ca0f0001c,0x2002073f1df071c1,0x752e078e053773,0x6200200b4f1df03c,0x3c7e050563cfd1df,0x1f2e030f0000b00,0x6622df61d0f6503c,0xf00fbb06b03b06b5,0x9c5b7700061f850d,0xfb5533718b1735b7,0x775500fbfb72227,0x73b7779c9c3b1e,0xdf13b623b3b2fd3b,0x3b3baa2df63b11c2,0x6c03b2223b0ab2df,0xb30f40ff40df3b00,0x3b70f1e3b003b003,0x20f3b077f40df3b,0xb11dc2df9b0b0b3b,0xd8f11f009b9bd8f9,0x8fa0f70f0001f12f,0xb3b0053bbbbbd8fd,0x773200207d8f41f3,0x752e075e0907053,0x9bbb9bbb2e09b2e,0xfe020f04fe06b005,0x50571172002070c,0x71e0772e075e0cb,0x7053113abdbdbab,0x52e074e0700af2df,0xf11bb20020bb1e07,0xbf2df0bb5056d2d,0x40f000bb2e061f0,0xfbb05000bb12f2e,0xdf3b2002cd03b009,0x2b03b7d2df3b8d2,0x3b1e03b6e04443b,0x3b4e03b003b11f00,0x443c06116200200b,0xb6e044451e04,0x3c2e03c41f0003b,0x1b541df0a61df51e,0x3f1165c5c3b67c01,0x11b16664bf1625f5,0x61145f64e189f161,0x6602605e173f1611,0xc666fbff91df6000,0x100626b260ea1dfe,0xc25f2e679f3b6661,0x61c81f633ff30dfe,0xf6601c2e673f1c11,0xdf6000660066fe1d,0xf66620028d1df7d1,0x4e65c63c63e1dfdc,0x3c43fdcf32f07f3c,0x2df9b660b1e67c66,0x70b0b009b0009b15,0xfb3fbbbb009b9b07,0xf440df66683f1115,0x3bb1f53fc3f35f55,0x42f43f52f440df3b,0xa1f440df440df81f,0xf60f23df066440df,0x6662062e72df772d,0x6c0622260bb2df3b,0x42f662f240df3b11,0x2e63b111e63b663b,0x11bfd2dff72df03b,0x33bbb0f17c6c3f0,0xbdbdbab282df7300,0xdf5c3444331b333a,0x132c33bb633118f2,0xbb000bbbb5c665c1,0xbb2002382df972df,0x45c5cef2df5cbbbc,0x9f119f2df5cbb44,0xc33f62fbb52f665c,0xc665c5cbb11bb5c5,0x3b3b5c5c19fbb5,0x2582dfb72df3b0,0xb3b0003b3b80f3b2,0x3b4443b0803df3,0x1f32f09f5c5c3b3b,0x3b45f3b3bec1e3bb,0x63b3b63b663b5c5c,0x2682dfc72df60006,0x4600064446066200,0xfdcf5c65c1100644,0xc65c60b116663ca1,0xb11bb1e09b2e0665,0x10114e016b100509,0x1a3f000101001000,0x7e1011011e01001,0x615b5b110015b101,0x6101144411a11a11,0x1df571e161611511,0x455dc2700052575f,0x557551157471e1df,0x10edb1ab5153c756,0x151611411411abab,0x7b12a11a1159e151,0x151011444112210e,0xbdbdbab531152e15,0x2df53434e2df433a,0x60555bb351e3532f,0x60e0c511588010,0x655660060c886006,0x5112e501050693f6,0x67551b005005575,0x2e9070502e50c750,0x9900700500755755,0x18b1b56557559967,0x1b7770c511576880,0x5577006788071b00,0x755115990105060c,0x9bb799001b005695,0x105093f55795579,0x7c005551c5511555,0x25656551e07c0c55,0xe0400436532e8200,0xcb800800882e0cb1,0x1e03653888008006,0x8008084e0cb00488,0x51168828821e06cb,0x8586b88008049c54,0xb8880c0c8880802e,0xb4004311388ab88a,0x61e8080880cb8c,0x131888093f888088,0x2b16bb9086311300,0xc4c010115512b6,0x5116053e0d3fbb09,0x26b25002005052,0xc7e0e1f004c4e020,0x81c1e05000660001,0x275237532cbcb22e,0xb95f008008008800,0xcb04f71ec]) (by decide +kernel)
def n41_d7_1 := decStates xRoots6 wBank 9 48 [0x8089be0004844cf,0x44be018202277000,0x13757602089da3a0,0x20001044dd178082,0x8227699c04113b,0xd0893e700893e03,0x61133c881127c,0x52a044bd38844bd0,0x13e210897a0a0897,0x1f091daa017c30a0,0x48df03004247c80c,0x68000c1237400010,0x90919e0303048e,0x8246e814244f80,0x1237c0602091da00,0x48cf440489f00058,0x3800061233c3c030,0x20a0917a0003848d,0xc4e123b442122f,0x665e87c664ed105f,0x30cc9d0c0cc9f0f8,0x6091991e8e1993a0,0x2f40433274103327,0x662fba8664e80866,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_1 : LevelN true n41_T 7 n41_d7_1 := n41_g7 (decHints n41_P 1758 [0x505453c5620022e9,0xc3e099441e044400,0x662e004f0000b003,0x6b05552b12b699,0x24f54cfbb0900c,0xe055755115919590,0x65550079579571,0x12b72b55524f7567,0x72b77007773b112b,0x70c77009c0c772b7,0x5037538cbcb88800,0x8008cb80028807,0x8800cb0c71ecb0c,0x772e088005b88050,0x2611624c4c2882e0,0xc02253bab2df3b5,0x2253b0026c00c222,0xc000c04f92f55,0xdf0c01e8660e4c0c,0x51172882880c0860,0x58cb885fb8cb2752,0xb2e80c71e80c5888,0x8cb27523113ab88a,0xf0888088cb5780cb,0x2b0588892f71e834,0x73e02b2b0500552b,0x8fd8f11566566be0,0x7c66006c1f0069bd,0x1b1b60c002b2b666,0x700770101b073b11,0x762b2b77000c0c1e,0x54511bb20029900,0xf441e045d9544005,0xe092f000bb91e024,0x993cfbb2e9bbc1f2,0x6b0200231131e088,0x3e08880086e026b2,0x151532652551e066,0x222502f40df52335,0x84c0050055500305,0x5005f40df6560c56,0x53e0200505231130,0xc58061e058e026b2,0x113885e0e1f52e00,0xc024d4d223b3b23,0x95f34f006c00c222,0xc880c4c05668008,0x11605116004c0c4c,0x1001167f01101001,0x1e052e05e101106e,0x4e0151011e015115,0x7f00010101001011,0xe1011011e0100111,0xc4889c003ab88ab9,0x3885838818448435,0x538885c881893f88,0x110131b150030330,0xf818131b3331b110,0x1b5565f553533372,0x65f711695c0c67c1,0xc1b255e0f0060260,0x12022021b6ea1dfe,0xe639f0c666001b61,0xc11677659f5565f2,0xabdb1c6551b1b8b1,0x3231b2885003dbab,0x3351e3b2f8811522,0x6055559f81185355,0x1df2d1df60006606,0x1dfdcf749920024d,0x69944763c744763e,0xc6677555b0df3c4e,0x71b771b990b77667,0x1e7009b755007000,0x570c51e750e2b711,0x6440df440df1e7,0x3b1b2882062742df,0x112022021b6bb2df,0x671f240df0c221b6,0x1e80c111e60c6677,0xabdbdbab1b0030c6,0x883818228231b288,0x871f8811e8f4f387,0xbc5f17c6711b8d88,0x100053b3b551e0b,0x10c550c552b2b550,0x17934b1e91199571,0x42df00bb9911994e,0xf2df5c1b49920029,0xb5c114944941b5ce,0xc59f71f779655441,0x4fbb2e9bb11bb5c5,0x1e52002500599e,0xe5a3b3ba044051b0,0xb5990c0c50c550c2,0x42df0030c52b52b2,0x23b023333b02333c,0xb2f5572f31102200,0xc1e3511383330c63,0x360c0c36639f60,0xbd2233b288e42df,0xe30c63f4f1102202,0x564d60c8881181,0x52dbdb242c5c4885,0x8811833553311544,0x11b111b5e05555c8,0x10113e011011e0,0x100118b00010101,0x1165e09e1011011e,0x70df3e011011e015,0x10110001013e0113,0x5b9e1001010100,0x40a00a811880085b,0x1011615ce061104,0x110101151161010,0x1106e10011370df,0x11e0151155e05e1,0x11011e018b4e011,0x10101001001100,0x11e0151155e09e1,0x11e018b0114e011,0x101001001100011,0x1e51e056e09e1001,0x501e5be023f12fe0,0x17010013e0110055,0xc0f10110111e016b,0xb54d5650057e0701,0xa3f0c1b2df515111,0x10117070701101,0xd100023f0113f101,0x101101370df603f4,0x81185b655b80089e,0x55511fb22fb23b52,0x1b15566560c00050,0x1155e01010510c11,0x10113e011011e015,0x118b0001010100,0x55e09e1011011e01,0x113e011011e01511,0x118b000101010010,0x9e1011011e0100]) (by decide +kernel)
def n41_d7_2 := decStates xRoots6 wBank 9 48 [0x3d138cc9d018cc8f,0x497a5a2c95e02759,0x2592bc8c592f40c5,0xecb25e808b25e82,0x5f01964af34964af,0x8f4cf008f49fa28,0x43d3340c3d274060,0xf4cf040f49f0181,0x3d334043d2740608,0x68ad051d8ad01808,0x2d15e462d15a062,0xb457838105a3ac1,0x1d968ad01168ad1d,0x10c9de010c95e,0x2064af0000432678,0x4192b400140c99e1,0x64cd00018327681,0x193bc10192bc0006,0x5e0004064cf00020,0x68000a1933c0a192,0x20001064ed01064a,0x343257800041933,0x70c98e0006864cf,0x24fe57800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_2 : LevelN true n41_T 7 n41_d7_2 := n41_g7 (decHints n41_P 1956 [0x110011e0151155e0,0xe010010011c0f4e0,0x11011e01001113f1,0x11e0151151e09e10,0xe0100101100112e0,0x114f01e1001012,0x22801101e10002e1,0x275231135b4d55b8,0xe3b1e05500fb22fb,0x7401b40053b0c550,0x31b4944920021b00,0x1b71b1b70e1b7114,0x1b5c111b1b5c5c1b,0x82131b0077b21b7b,0x63b1b61102202332,0x1c1171b71b1b71b6,0x131b0077b21b7b1b,0xb1b110220231b232,0x1b71b1b71b7c63b1,0x74b674b1b1c117,0xb774334944920027,0x3c7767c2e76671b1,0x2285b01b5b1b0077,0x71b11fb22fb23328,0x3b111b663b1b671b,0x285b01b5b1b0071b,0xb71b110220233282,0x3b111b663b1b1b71,0x4344320021b0071b,0x1b71b114b444b433,0x111b3c1167c1b1b7,0x449abdbdbab1b007,0xb7111b441b431b49,0x5c115c5c1b1b71b1,0x11e0151155e00e1b,0x1010010113e0110,0x11e0100118b0001,0x2010111959ae1011,0x4114114112211001,0x101101101101144,0x120115119592e1,0x122f114114112211,0x801e10101110101,0x8200082818580808,0x2021e01e22e08252,0x2020200200110002,0x801e21221211200,0x8200082818580808,0x22021e01e22e05,0x2112000200200110,0x50095951e2012201,0x4604004002002110,0x955e06000111e044,0x20021105000595,0xe011082f0a5f4004,0x1e81e21e85e069f2,0xdf6e201161e288e2,0xe21e804fe2022860,0x1169f2e284e21e81,0xfe20222860df2e20,0x2202212120020005,0x200111e020021e0,0x227f11026e0200,0x200010c13b2221,0xe6f2e0229fa9f,0x21212702002026b2,0xb06b01e21e08282e,0x206b116b3806826,0xc283182112870820,0x2002023b26b826be,0xe01b21b2e2121270,0xc026b06b01e216b2,0x200206b116b71b07,0x211b11b21120701b,0x4eb3eb46b1b26b3b,0x4002002110700040,0x300301109379433b,0x2e0776b373732c6b,0xb70076b6b1e04411,0x4eb7eb47776b336,0x21170242df06b04,0x19779433b4044320,0x276b776b6b2e73b1,0x2311305fe2192df2,0x21e8be26b221e81e,0x311305fe2292df5e,0xe8be26b2e21e81e2,0x1414b61df1143e21,0x1122116b01261e10,0x111011911b94114,0x43b21c043c3e16b1,0x6bc6f0b1bb191bb9,0x1414c61df1141b6b,0x2116b0126b101e10,0xbb1441177f114112,0x16b91f16b10110b1,0xdf14141b2e16b101,0x6b01264f103e1f71,0x1444194994112211,0xdf1414119b1b6e19,0x1249f1010b3e1081,0xb149941122116b0,0x1c21b19b0b7e197f,0x2e212121c0200202,0xb06b01e22e0826b8,0x206b116b6805826,0x281b182112850820,0x21c288006b826b1c,0x1c4e0df3b1c221e0,0x6b1c01c01c01c01c,0x1c06b01c0ec556b,0x8ec282161611c1ec,0x2021c22288720df,0x6b226b212121c020,0x47f6b6b01e24e02,0x16b6b1c01c06b26b,0xc06b6b206b0206b1,0xbec11c1e5f211201,0x4f32df63c4720df6,0x20021106b00646,0x601109669463b4,0x43c66b66b67c6b6,0xb0b6bb69bbbb943b,0x4042dfb12df3c466,0x2110066b003c46b,0xb3b37f3bf1f40020,0xb01100bbbbb0b446,0xb4663e6b0005f6b6,0x62df00b0404eb0be,0xb00b2bb0b00b0b08,0x9990b46116220b06,0x5c6f6b904440b945,0x6ba6f00b0b050b0b,0xb40b0b9b0b000b0b,0x62df00b0404eb0be,0xb2bb0b0000e0b09,0x4b6f110b220b06b0,0x91f6b00440b9990b,0xb0b00b0b87f0b6b,0x9b0b000b0b6b54f0,0x7fe2b92df220b0b,0xe26b221e81e26116,0xb5e2c92df3e21e8b,0xba6f80c0c823bfbc,0x80c187e21c26b3b3,0xdf1e282881e21616,0x5f1e26c01fe2d92,0xb54f222f3f226b11,0x1b9fbe26b226b3b3,0xeb40be92df82213b,0xb60d6f0660b60b04,0x49946660b6602029,0xb166160b9144469,0xe0b04eb40bf92df6,0xbf5f02cf00b6660,0xbe5fb9f02029b0b,0xb10b0b1149945c0e,0x2001fe40446610b0,0x7f6b44406b06b200,0x6b020f3f26b03b08,0x5f6b006b02020202,0x903b093b97f3b3bf,0xc271e0207af1df07,0x2e071197790700d]) (by decide +kernel)
def n41_d7_3 := decStates xRoots6 wBank 9 48 [0x2f2c1fcaf529fcaf,0x31f2216b17a033f9,0x5018614c7680430a,0x15e585395e4b5317,0x1131dd461fc06a7,0x18ee010244c76824,0x6a9404263b406081,0x602131da5801098e,0x98b7038084c7a80,0x183d9f2171316e0b,0x6cbd01860f676804,0x34c17aa83d97a4b3,0x43e76824021f3b41,0x3b458010f9da3700,0x6d2f87cbd018043e,0x743a1f2f406080f9,0x6768c43e5eaf03e5,0x17a170f96a1e0187,0x7581802183e402d8,0x4010c1f20900860,0x860eb0d004307c8,0x758c402183ec6e0,0x406010c1d62c0086,0x2f860bb20004307c,0x10183ac06060c1da,0x18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_3 : LevelN true n41_T 7 n41_d7_3 := n41_g7 (decHints n41_P 1448 [0xf0707003271e0207,0x2e0701cb77cb5e2d,0xb933e12211001201,0xedb1ab06e101911,0x1b9ae2df3e1abab1,0x4d3110226e101191,0x86c24d3e20070df2,0x4d257f2220284d3b,0x105f0df10101e202,0x3134e1010113f0df,0x2ab2211011122011,0x111221010faf1022,0x1211210101313122,0x1011010142df103e,0x26b2112112101112,0x602e13105161011,0x2df07070020023e1,0xab114e070097795e,0xe2df030300abdbdb,0x5b71b4e030093796,0x112b5b5b1b0e7b1b,0xb1b4441b4b3b1b2b,0x71b0d72b11b2b4b4,0x34041b3b9c3b1b1b,0xcaf07052e0300114,0x3e27e07440740070,0x228708000703270,0x414043e02002707,0xaf0740740073e011,0x7032702229e07c,0xe022002070cb2220,0x8fb202001173e24,0x2ab5e20202220287,0x7086c20200113ab2,0x5b7e202202202078,0x10110111e0225000,0x7001aa170005b1aa,0xb0aa300031e09c00,0x1007000aa770005,0x11011131a7f13010,0x12db121131112231,0x2122101322e9f220,0x5e212231383182e,0x2211231311301001,0x1816831122211211,0x10142df13116632e,0x2210603e10100113,0x1881122121122111,0xf13b0103e1867f61,0x219c13b17b10323d,0x3b1e121211daf123,0x2813b812211108f,0x9c3e032e0dc3200,0x18668400400039cf,0x31001012e062e031,0x41e1011001010111,0x1e1011011cb162e1,0xc6b101112126b102,0x8011411411310119,0xab1e1011011819c,0x110010111ab1ab01,0x19c8311411411010,0x5b0105b4e1010118,0x88101100101115b1,0x181681441a11a110,0x30ab0ab116111010,0x400acf03400115e0,0x3e011083689cf034,0x5b35b09c05b3e06,0x9c3ba81181e352e3,0x3381680034449c0a,0x16ed663339c30d9c,0x51150105b15b15b1,0xa11a52e151081815,0x5661180011811441,0x39c669c05b05b665,0xa3ba60c181811838,0xab8818181140409c,0x8011683018ab8ab8,0x8488814148188818,0x3300300331e0184,0x3033003007b037b,0xacf0009c09c0303,0xe303300033060630,0x10130301e603301,0x101100101115b10,0xb11101110f0df2e1,0x101011519c101116,0xe10101011004e101,0xf101122010113134,0x3001101113f0d,0xf0df02f0df031e03,0x2e063e0114430036,0x2013111001110111,0x1104e1a7f1331112,0x1311122013111001,0x4e101110011104e,0x116b0111011153e1,0x1104e10111441131,0x1031144110111001,0xe10101110011107e,0x161110011104e102,0xabdbdb2e101aa110,0x111221010dbabab2,0x11faf10228318122,0x404043e121121010,0x403411031e031001,0x3e062e06f0df03]) (by decide +kernel)
def n41_d7_4 := decStates xRoots6 wBank 9 48 [0xe0c1ce0301060ed,0x4305a828305a80c,0x26e8096e5ed1c7f1,0x40c01129b2060089,0x894dd048044a67,0x4a67868022537404,0x3c58011299e37008,0x894dd018044a6,0x4a6c8240c253348,0x33406061299a0803,0x304094cf010244a,0x84a668580425374,0x701284bda40fe030,0x12e035115e005092,0x12f400d927c00a2,0x4e9048180276bb0,0x40200c013e412060,0x6009fa0803004f,0x4ed00018026e80,0x7c8dc0c013a40606,0x6206009f20b03004,0x3004d900018027c8,0x2748b00c013a4000,0x1f22200972030300,0xd0a0027c8085001,0x50013b80028009bc,0x18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_4 : LevelN true n41_T 7 n41_d7_4 := n41_g7 (decHints n41_P 1825 [0xdbdb1dbabab21013,0x231383182e2122ab,0x115e21222e9f2212,0x11e41e143134b1e4,0x17b0001100013444,0x1336130111017b13,0xfaf13e03f0df1133,0x1e10131000606301,0x6060027f11301313,0x2315b1e213131010,0x7f1133131312215b,0x332e9f2324d4d23a,0x31312212231221e6,0x1101523236262e21,0x11a5b7b7b17b5b5b,0x112b14b444b11a,0x120129e15115152b,0x1125bc9f4d115b5b,0x3b11881fb22fb112,0xf14d100110108a3f,0x5511518585e19f0d,0x11211211015af011,0x1610111001126b2,0x10056e01556e1011,0xb3e10600af0df001,0x1011011e012e0116,0x59591e1001010100,0xe0207cf0df070505,0x70011400400cb271,0x111b181b85e072e0,0x1222112112110017,0x81e1010711011cb1,0x12110017111b181b,0x11011cb112221121,0x1151cb52e1010117,0xe141e1cb01100110,0x1b91e10101101103,0x22116b0127111b19,0x1011011011411411,0x1e1519591e16b101,0x1411411221100120,0x2e10101110101161,0x16b6e12010115155,0xe101011011011011,0xbae0505cb5cb9e01,0x5052e01e513fe0c,0x8ee064e06ee027e,0x2080505818080808,0x22021e01e22e082,0x1120002002001100,0x808cb81e20122012,0xecb8cb82882cb80,0x2cb0cb020cb1e26c,0x200207072cb02200,0x6c6c22cb26c22000,0x21100055059592,0x10cf0df074004002,0xf15818185e072e01,0x100110111015da2d,0x122121121e15af16,0x178e2821e81e21e8,0x4fe20222cb2e201,0xb5b7b7b5b72b2b1b,0xb4b444bbb1b2b112,0x1b71b71ba111baa1,0x1b9b1b3b119c3b1b,0x1135b705b28821b,0x2700220fb22fb00,0xe02b02b1e084f78e,0x9bce0a000a004048,0x7bb79bde084f2e0,0x1dbabab110176b2e,0x1441114994abdbdb,0x194f67e164311441,0x4e1661661060161e,0x6112e6a161a61414,0x9bbbbb9b66194f16,0x61e12e6116661166,0xf19b161669b1616,0xe2b1a1122110012d,0xf0b101144411aa10,0x110b1b8e10b11b7,0x9c101116b6e1015b,0x1101101110101161,0x1df075b1df071e10,0x3000cb55cb4e0329,0x2e052e0332e01100,0xdf00011df0005353,0xe52e030391df0001,0xb1df077e0514fe01,0xe01e51e06b072e06,0x5300016b13010017,0x3001c7f100100153,0x3e100038b3000505,0x13030511b13118b,0x313030011013098f,0x6f62e12e30131013,0x6b0ec3af10106513,0xf7a1df11c1511c10,0x51313165f15076ab,0x1121101ab1df0110,0x126b2110211fa1df,0xf10108a1df11c101,0x1010136f1011851d,0x701df5e10301df01,0xb1df011051e125f1,0x815831121121101b,0x6e10101c7f101110,0x6b103008b02e1515,0xe010112e05152e10,0xe01001001012e011,0x100100110101e11,0x111c51df105e101,0x1100101101048f1,0x1f9f4e12bf68f111,0x55515151b51b51b5,0xf0303e5050555c8f,0x1110101b1f9f1556,0x6f106b068f0603bf,0xf00901df1f9f1515,0x1df501df01fe058,0x1010505501014e04,0x78f0116b6b101000,0x110112bf11036f00,0x1df1d01df10116b,0x1004af00011e0a,0x10100100012e011,0x1010111e0601df00,0x6b8b4d6b10100500,0x511b1002e16b8b7,0x6b11016b06b011e,0x5050010171001505,0x1b156b516b6b2e10,0xdf2e10c7f006af01,0x1e051512b1df0801,0x10012e011011e01,0x10011e01002e14e,0x18b3e16b1df8b700,0x1df17007511b18b1,0x5011016cf4d48f11,0xaf10100154d211df,0xf2e10505011df016,0x1010af0df5178f3b,0x311070003bf1df07,0x3cf1df073e031e0,0xf1df016e03110700,0x54e1f51df0105e1d,0x10155e1ef1df0110,0xae]) (by decide +kernel)
def n41_d7_5 := decStates xRoots6 wBank 9 48 [0x9009da0204804ed,0x4ef058240277868,0x5800120133c00090,0x9009da0e04804e,0x4ee13824027690,0x13f872012f80e09,0x76001c804de000e4,0x137c2a012bcaa012,0x40704004fe000200,0x200277000100137,0x12f80005009be03,0x4de00014027f014,0x681c04013f400050,0x2009ba0001004f,0x4fd01808027680,0x6e80034013f40e1a,0x61a009da000d004,0x3804bf00034026f8,0x60133c0037009de7,0x4bf2e804af000d,0x12fc0020009be20,0x4cf0003c027785c,0x137c90012fc000f0,0x64800004df000c40,0x3bcb0012bcce012b,0x16004cf000b002,0xa2012bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_5 : LevelN true n41_T 7 n41_d7_5 := n41_g7 (decHints n41_P 1269 [0x1df22e033702df37,0x30033311877827ad,0x738af0001b1b788f,0xe033802df377c2f3,0x311877827dd1df22,0x31b1b7121df30033,0xdf7d7f37326f0003,0x307470dd1df0902,0xcb0e02df06f00730,0x73c793c3c944e1df,0xf5007065641df00b,0x7f1e0206f02df07c,0xe1df006f400c4f2d,0x110b3c3c0b44005,0x5bf2e0600741df00,0xf0756e0c2f046f00,0x400440747003012d,0x1b00071e070114,0x3112df070032e070,0x300111e53e0dc030,0xf0b21df7e03052e0,0x1e0240040003212d,0xb55cb8e1df2d11df,0xe0300054e030011c,0x1df0312df0c21df5,0x1000221df440012,0x5bf53e037e088f,0x6b1e0f7f007af05,0xb3b7e00af1e03055,0xf21df6b05071eb,0x1df0921df00821df,0x2e060bbbb06b009f,0x3006b058e06bf31f,0xb072e0cf1df073e0,0x4b9e030111e51e06,0x2df370112df07333,0x577507902df1e080,0xb7c21df3001e3011,0x21df001df70071b1,0x6077cf2f0df79cb,0x111bf006b0322df,0x1006ba0611e2f01,0x66116105e1a01e2f,0xb4e136f1011d21df,0x31011b5e14b01161,0x61ed6e1c7f10111,0xb9b0bc0062dffd,0x118d811df1b50df,0x46f8bf31feaf0,0x37e73b7007737373,0x1df7007077757377,0xf7731f7009c31f40,0xdf070ebb3b600731,0xb541dfc6faaf7501,0x331df9bf6bbed9,0x1f3b272df3be31df,0xbba31df531df28f3,0x11df441df631dfbb,0x1ff31df6bcf66f66,0x7bf00421dfc31df3,0xf31f601df301df00,0xf431df31f31f0031,0xafe7f07731f38f53,0x1088f02f0f091f09,0x810c8cb223b018f0,0x1b00af7ba2df13b1,0xb2df112110016113,0xb16c11222112211c,0x1118f1011ca2df13,0xb4e10106bf7bfc2f,0x211211001311baf1,0x10131011811b8311,0x21df022c2df05e10,0xcb223b0b41df0101,0xf74c2df13b1810c8,0x121100161131b0f7,0x12221122116c2df1,0x15c2df13b13c2df1,0x1dfd7f11b41df101,0xb4e101011821df33,0x211db01311a41df1,0x31011811b8311211,0xd2df67c5e1010111,0xf06116bc0b0d2dff,0x2c2df0701df431d,0x1df010221df106ba,0x13c10ad2df4cb0d4,0x15100070b13c1cb,0x41e13c2df0110011,0x13c10111bd2df111,0x531df100110110b,0x113151103e101011,0xe14b1101133112c0,0x1110111011511b2,0xdf113df3e1801df1,0x1df03110bbcbb4c2,0xb5c2df213df11090,0x6110bbc0bdd2dfb,0x301051a01df631df,0x13303106b01aa03b,0xbe2df43bcb01bf0,0xaf0bbbbb0b9bbbb9,0xa41df1e02061500a,0xf0451df400920df2,0xf0051df04400ff2d,0x60bbbbb0b1e0ce2d,0xe0baf009afe7f5e0,0x13cde2df3b1c115c,0xc0c1c10f9f030b1,0x112b3cee2dfe50df,0xdf3b3b1c11b56f7,0x1df0b113cfe2dfe5,0x1bd01df0541dfa3,0x1141122115012511,0x119159311444114,0x1206e151011011,0x1444114114112211,0x110111011911b931,0x4003df26b5e10101,0x1de2df191ee2df90,0x11e41df1b6b6b7bc,0x1141122116b0126b,0x2df10114411103df,0x8f0116b1011bc1fe,0xdf1b4e16b10116b2,0x122112c012311f41,0xb931144b41141141,0xb101110111011911,0x3e16]) (by decide +kernel)
def n41_d7_6 := decStates xRoots6 wBank 9 48 [0x30095e033f004cf,0xc026780006013bc,0x135c000b009ee000,0x60003804d70002c0,0x380275800520135,0x13740040009fa03,0x7a0320004ed00100,0x12f4e2012e4e2012,0x402769bc025e9500,0x97a0a0097a271b,0x4e013f4f2012f442,0x9da2c13804ed188,0x26f828025c80c4e0,0xd4bf1a8fe00068d,0x54a497a001a93e00,0x195e0621972ec1f4,0x67e81c04433f4124,0x15e562197e076f10,0x768000e4335c0643,0x52062b972030315c,0x1808ae7680c0c573,0x4572bc074a2b9da0,0x17cb901d2cae7699,0x2f93e092f95e06,0x65f2bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_6 : LevelN true n41_T 7 n41_d7_6 := n41_g7 (decHints n41_P 1739 [0x4114112211001201,0x1161010116119159,0xbbf5151115011010,0xb10edb1ab01151e1,0x9159311411411aba,0x205e101011101011,0x1bb191bb964203df,0x12011251df5007bc,0x303df11411221100,0xc1bb1cd2df114411,0x1108bf10101011b,0x51df351df154e101,0x2df003dfa3bec111,0x1568f7113b10c1ad,0x11313df011322df1,0xdf111a1e16c2df3b,0xf13b1bd2df111103,0xdf06f1101011dd2d,0x12bf1011921dfe31,0xe020e2f1451df54e,0x41df0076f2b41df1,0xb7f0004446b0cc0d,0x1000e2fed2df3b3b,0xe018f0eaf5bf1e01,0x10012016b008d113,0x44110114441e1221,0x110110b13c10114,0x101101011038f01,0x1144114411411011,0x102e101011013df,0x1511c106b0ec25e1,0x1105007113df11c,0x10111313df2e1201,0x13df11c101116b11,0x1109bf011010112,0xe1ab01011054e101,0x1110101151512c5,0x211c60df0106e101,0x816801126b211211,0x13138e1001101310,0x10101101af003011,0x11e0619c10116b11,0x11e013e01010100,0x10001002e12e011,0x2211211211001311,0x1031101151613112,0x21127b01112c4e10,0x3df1a13df1122211,0x11d11df1101151b1,0x3e141e104e1001,0x11cb151a13df011,0x11011101002e1011,0xf0120211123df112,0x1126b2110011d13d,0x1010198f10510c10,0x1100113f0df2e101,0xf11101172f152e10,0x211311011851dfab,0x100122211223df11,0x10c86c1122211221,0x1a7f1e18af110118,0xf112113111310011,0x2117b0122211323d,0xc8c13df11222112,0x1002e126f1101181,0x8115a4fb13df5113,0x16b0124114112c15,0x101181a4f8011221,0x101119c16b02e101,0x112210edb1241141,0x3e10101181582c,0x51df11098f01e101,0x6b1100148f01011c,0xe01000151c8f1011,0x10111016e01013,0x14e0112e014af58f,0x8f16bc0b1d2df010,0x35b7b7b5b330b66d,0x4b344474ba55a311,0x2c3337332b002b4b,0xb002b04a57f2f373,0x66d6f370b70b0012,0x55761dfa61162002,0x444561df0aaf2f3b,0xdf660b00100361df,0xb161dfcbff2f861,0xf1ef2f061dfb8f0b,0x22cf461df77f2fcc,0x53236e27b117b202,0xe200232332202566,0x7b015b0115b2e03,0x10114e0101017b,0x2e1010113e010101,0x1010001003e1313,0x5156e100100108b,0x12e011011e011e,0x1002e13e010101,0x204404b004b1010,0x9559400400dc271e,0x71df01038e070011,0xa30171df010300,0xdb1ab01444110bf0,0x441411411abab10e,0x101110101191591,0x171df1e020aa05e1,0xdf044000bf0076f2,0x11009d2df3b3be61,0x3e0071df0f61df00,0x26b00ecf110000bf,0x5811211222010122,0x2112100110112281,0xe18518212671df11,0x2121120010012221,0x1e021e081580126b,0x202002800802202,0x8082002e28008002,0x121120010011e282,0xe021e081580671df,0x20028008022021,0x208082002e280080,0x13e20213fbfb1208,0x211e201223011e82,0x8213e2db2131014e,0xe211e2011e23011e,0x1011e44b4411104,0x1015e4671df1011,0x815811211222ab22,0x12122e1010221001,0x56e100100108b01e,0x2e011011e011e051,0x2e13e010101001,0x9904b004b1010001,0x9400400dc271e020,0x555e07050011955,0x12211001202b2b10,0x10b1bb11441a11a1,0x2e10101109b01100,0xb0199911105111bb,0x11411abab10edb1a,0x1101011915914414,0x1e152e10101]) (by decide +kernel)
def n41_d7_7 := decStates xRoots6 wBank 9 48 [0x3050fd1397cbd,0x20286f8000c14374,0x10a19e090a15e001,0xdf00020286f8001,0x1c81437c001c0a,0x20a1ba0001050fd,0x509f00218286e800,0x70a19e0f0a15e0d0,0x4286780c28578001,0x35c00070a1ee0001,0x14850d70001c28,0x2984f8017014374,0x1031da0804818e90,0xcd000240c768381,0x20fa063a4000903,0x8031da0004018dd,0x18f90b8200c7c80c,0x480010063e41c080,0x208031d20004018d,0x18bd018200c7494,0x1d0317a3a0317a4b,0xa063f40a062f4,0x6031720002818dd0,0xc5c80ccc063b4a,0x31720333018e933,0xc5e8001a06374e0,0x220]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_7 : LevelN true n41_T 7 n41_d7_7 := n41_g7 (decHints n41_P 1585 [0xe7b12a11a110801,0x1010181581441221,0x52013b110151002e,0x1161b611c1d81df3,0x11ebf101cb1df0cf,0xcf186f6112212112,0xe8f116f11e81df10,0x11173f1c2e174f11,0x1df60812df1d2f1b,0x7270074b764b6c7,0x4479499477dc2700,0xb1e76760b7711974,0xd1df000b00b0b070,0xc0bc4f20b0000b21,0xcf1e0b1166490b43,0x61e0b74fd71df0bf,0xdf601a2df770b60b,0x2df11016f0b11881,0x81df432df332dfc3,0xa2df0d0f1e10b119,0xb610c1382281c112,0xf86f1232df101161,0x611221281211413d,0x1df11281dfc71df1,0xf1b1113b5e186fd7,0x1332df12a2df11db,0x611221281211086f,0x110b6e10b11381df,0x6111432df110b1b1,0xe161e1611b4f1e1a,0xb2532df000b4,0x4b444b499460b326,0xb66681df964440b9,0xb1b5e60b2e60b669,0xb2632df000b1660,0x4bb0b920df20b000,0xba81df660440490b,0xfdbf9b0b0b781df0,0x60b61e0b661e0bd2,0xdf711001e1660e0b,0x1abab10edb1abd32,0x9144419144149941,0x2df11003e11b7e17,0x122110012e32df83,0x81dfbc1144149941,0xb11b111bb7e10b1b,0xc5aa53b011581df0,0xdf00b7f1b1b3b0c0,0x81df000c81df2a32,0xe61df3b3b76f23,0x180fb4f0440ac2df,0x1df0b0bfcfb81df1,0x13b45f3bb4fe8f28,0x10197fa81df1b0b1,0x11122110012b32df,0x10b10b1611441144,0xf10110b10b110b2e,0xdf0b8e1286f1c32d,0xdf10cf1e10b11c81,0x10b1b1110b2e11f0,0x1a11221100120101,0x1100161bb11441a1,0x11bb2e10101109b0,0x2b1df30afe01051,0x3ee01e32e039e,0x5e08cf75e0116c6c,0xcb77cb0031e03,0x1c08fe0ae1df00cb,0x737356659e02a1df,0xe06cbe0cb05cb1e0,0x3a1df0afe0be1df1,0x50074f61c602fe0,0x1e32e03ce030afe,0x922df0060002ee,0x2000b1df0620011,0x1df61c600026b260,0x1df6ae036f101059,0xbdb6b0500016f679,0x20011003000abdba,0x108358291df03200,0x53535e053e0c7f10,0x300033e0a22df7e0,0x891df6037e03000,0x221172e02056653e,0x506b073e035e0300,0x7e0b22df1e020577,0xe063635665060606,0xe06b6b7e0505500f,0x36fae0c22df7e024,0x6b2e0891df000,0x6fe0491df6691df6,0x3002303306b2e050,0x3030300306b00300,0x1e31e03306b3330,0x303005050030031e,0xab001e36506b60,0x1df3e0c7f03fe0ab,0x5ae05353391df019,0xb17bc60df107bee0,0x12101112101e1017,0x817801126b21121,0x7b07b1e10702e131,0x201000110070002,0x77800026b2702002,0x7b1e072e08b10108,0x3337b37bc60df1b3,0xc23015181e3c42df,0x5800326b21b021be,0x5533353573533381,0xb3a2df707b5e0f53,0x113071e071e07b07,0x26b27020850523,0x1df700080200080,0x4a2df1e075055e04,0x20006b05662df0,0x6b05701c05501df,0xfd4e05a2df352df0,0x11601c1e0762df00,0x26b002003d0d9f26,0x601df301df5e026b,0x1f2af01c3e0a8f00,0x5b3e06b1e050008,0xdbbe01e31afe05b0,0x110011122abdbab,0x1811211222100110,0x671df11221211283,0xb225b12e03e18318,0x800800202021e025,0x20202002001100,0x1801232121128008,0x2808200220220283,0x1e02ab22ab12e028,0x110080080020202,0x2112800800020020,0x220283180671df1,0x3e02082080820022,0xe01e31cfe05b005b,0x13df840df666206c,0x1df60061df02e69,0x4a1df840df5a1df7,0x2025ec266a0f2af6,0x66a1df1c16ec1102,0xb37b33b33e5f2e61,0xb31b01b071b33327,0x1bec331128133371,0x11202201b1bea1df,0x81b1b]) (by decide +kernel)
def n41_d7_8 := decStates xRoots6 wBank 9 48 [0x6d0b818bd05818bd,0x1e063b4060e031,0x10317a0007818cd0,0xc6e8003c063746,0x315a670315a2300,0x22062b458062b4b0,0x1818ed019f80c669,0x46680006063b43c0,0x40007031aa000181,0x4918ed000a40c6a,0xc5e83810463e41c,0x69da0307118ed1d1,0x2412f4443e87806e,0x2e4bd00014826e81,0x2141ba4ba697a1d,0x20df018085076800,0x637c42282f446001,0x4bd000f89f000147,0x499e3b4097a0240,0x2f07020127580010,0x495e3a0495e4b049,0x2092bc3a092b83a0,0x24ed00014126781,0x7681c04093b42c02,0x5e02049da0e01024,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_8 : LevelN true n41_T 7 n41_d7_8 := n41_g7 (decHints n41_P 1900 [0xf107b11123df1010,0x1011017b17bd13d,0xc11102e121e10120,0x11c8122111fa1dfe,0xb07b00723df00308,0x11e031e0213e027,0x220000b1df603002,0x1010222112286680,0x1df5e12221211001,0xb01181b18102129a,0x66508fe0823df00c,0xe0cb05cb3e063635,0x3df1e06c5e06b1c2,0xe0d2f61c61efe092,0x7b5550c1b56b0055,0x58511583034e57b5,0x201b21c251c05131,0x611a23df16161120,0x11101166115164c1,0x215161121121e136,0x1c11c26110011621,0x413df11c11b23df1,0xa1df1c11ec1791df,0xb4e16a1df1c10111,0x6b121201111c6111,0x202506b01e21e016,0x2002051155805852,0x121128508002ab25,0x5826b52e28518122,0x21e01e21e0258208,0x200110080080220,0x1128008002ab2020,0x2002e281b1812212,0xb01e21e020820808,0xb380586b22026b06,0x2ab27200206b116,0x6b12201211285080,0x86b826b6b2e28318,0x2306b01e21e0282,0x206b11338038322,0x1128508002ab2320,0xb62e283180122312,0xe01e21e028286826,0x1100022080050821,0x1120008008200200,0xf500201220185182,0x5820220208021b1d,0x115131588811880,0x1e12121188818111,0xe0c23df002213212,0x3159f15ee0db0db3,0x208858028288131,0x202ba1dfca1df02,0x23df0001e21e0220,0x200114e02200200d,0x1220121125e02000,0x2022133f14a1df0,0xaa1dfda1df005002,0x8f0cfe0ac4e02002,0xe8fecec5a1dfbe0a,0x2221e06b6e03d4e0,0x115e020200220,0x12213e0202000202,0xb2021e0216161221,0x1dc3000305202006,0xe035e03b1df75e01,0x2211300057750031,0x506b073e035e0700,0x100700027b07b577,0xb270200202010001,0x8b1010577500026,0x10ab2211211e072e,0xf5e1222121100110,0x1e11b15102124b1d,0x181011515ab88118,0x3007158186e1888,0x7b1df15b38b115b0,0x501101c9f4dd13df,0x136b1df354d8b1df,0xbb1df101001308b1,0x135e105055b1df01,0xaf51ab1df3af3e13,0x709c5777b0010105,0x2702588872377377,0xb577802227830722,0xe070b77077077570,0xb0b00b0b252dffd2,0xb0b260b4c1df63b0,0xb2220b0220b84c0,0x1df2c1df00fb1df0,0xb3c1df0b1c1df61,0x5f0b00b0b00bbc0b,0xc1df0b0770b0b1,0x3d42df51e37b530b,0x21b321b3b283382e,0xdf73381b1b833322,0x1df1b1b3331b35c1,0x111010117b101b6c,0x1122211211221123,0x621e17732e181783,0x3b0022020026020,0xf65e01010600a2df,0xbab116b05000c71d,0xb22fb200230abdbd,0x52e01010308058f,0x116b06061a2df7e,0x68022020bd220023,0x30003000101080,0xb667c9b00fd9b01,0xfbcf69c1dfc50df6,0x601667c1df0b8c1d,0xba6620060226eded,0x1df6606100440a63,0x1dfc50dfbc1df681,0x677660b667c666ac,0x222005b075b11b6f,0xb2202fbfb0200230,0x52e01010708058f,0x222005b075b113e,0x780220230020023,0xf64e072e01010708,0x206d12df2e0cd2d,0x44006e1df0640020,0x6e060006000b63c6,0x44037000013df305,0xe2df700032e033e0,0x4dc231e0203116,0x7000300977940044,0x20700ae2df73e030,0x977940040440200,0x2f2df732e0770007,0x9dc23000523353,0x5e39559472e1df49,0x52d1df35332e5757,0xe32c00fe3f42df33,0x1b5d5f1b3d1df1b4,0x1df65ce32c5e351b,0x71e0af2df706564d,0x9543773dc271e020,0x3e07090444094099,0x2df0b000752e0705,0xb1e0200b0b5e0bf,0xb460b0e1df6c4f2,0xf0046f00044095d0,0x5d1df00b1e06d1d,0x2fb00115043f0b2e,0x300053e030030fb,0xb80200203005b1df,0x22002200823f500c,0x2088f0770df00fb,0x3770df2021e0222,0x50800cd1df500070,0xf73fb3fb3fb33228,0x36c00070773442d,0x786c6c3322232300,0x80800fb2fb008887,0x7003cb2021e088,0xcb0202]) (by decide +kernel)
def n41_d7_9 := decStates xRoots6 wBank 9 48 [0x20499a0001024ed,0x24cf070ec1276800,0x12bc88092bc000d0,0x4125785c125782c1,0xf024cf11824af18,0x126388c000933c00,0x495a710495a00038,0x2092b414092b4a80,0x148a57aa4125708,0x1d4d95e0002914cf,0x4393f404392f4,0x71c9ac00010e4dd0,0x69e578ea9c578000,0x3d9547f04154bb25,0x3c10e02fcaa3f154,0x6041f4eb00020fa6,0x410153bc2e7d2bc1,0x1854af04054af01,0x7e00040e0df0a8de,0x7093e001c13e381,0x107e8000a0837c0,0x3b40002041ba0701,0x1601020f90180810,0x3804083e4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_9 : LevelN true n41_T 7 n41_d7_9 := n41_g7 (decHints n41_P 1686 [0xcbfbcb0cb0cbcb22,0x2df592dfcbfbcbfb,0x707004f0cb6c549,0x2cb2cb2cb2cb6c00,0xb2827373cb66cbcb,0x6c020cb3e288cb8c,0x6c6c06c206c026c0,0x62c4f02692df6c0,0xf6c20cd1df020c2f,0x26c221e030f05d1d,0x6c6c2c4f2c4f226c,0xecbd71df6bd1df62,0x42df730333033220,0x300036c030707735,0x687786c6c3322232,0x6792df0b3e6060bc,0xb0bed1df0161df0,0xb46660b66020201f,0x31e60b660b0b6490,0x7073334b34b331b,0x94933020232c3377,0x4773e1df7dcf1e34,0xe04b04b0011441e7,0x2000ad1df4041,0x700404070dcdaf2,0xc3c9005e1df4e1df,0x3004b04b1e093,0x4030020232e03404,0x669006e1df603040,0x31b32e54b54b1e59,0x957020265575939,0x671175743c453c09,0x7992df764b74b74b,0x7020dc7267c77070,0x1e699777673c1e70,0x6603c06553c66060,0x39906020c4f6267c,0x439966643c640b36,0x3c03e3c114633c4,0xe1dfa92df3c3c03c,0xf03c09d1df030df7,0x3c2030df1c1cbd1d,0xe0b60b603c020c4f,0x4445e04442e6770,0x4405bf5e0892df5e,0xcd1df2e06d1df04,0xf32f7e1dfed1dfde,0xfe0ab0090005d0fc,0xb223e01e3de0dc16,0x32030230302032d,0x5200203032302303,0x2322dc2dc221e050,0x6c6c21e32336c323,0x31cfe0db006c6c2,0xe1df3e053630dc2e,0x30ab225e0be1dfa,0xb0206c26c206c023,0x2200208af03cb0c,0x36c32095f0cb257f,0xc2cb3632006c3223,0xdf26ccb26c6c2dcd,0x5fe0400400cb29e1,0x474e01e300fe031,0x5037733073e071e,0x52e07053e078e0cb,0xe00b0b5e040b0007,0xb2f1df6fb1df00b3,0x421df4e05d00b060,0x1df00b1e01f1df00,0x41b35035f0b2e00f,0x3001e300053e353,0x5733055001b7f1df,0x5b0056f1df353355,0xfb0288231105b04d,0x8022208fb2202fb,0x3e054e00af0e40df,0xb00c05782282cb82,0x20e40df2006b053,0x26c0028800220611,0xbf0e40df0fd00220,0x4e03b4e08f1df006,0xd5e0a000a6e06b05,0x3b0b06fe08f1df0c,0x7004706bce00b3b,0x7700070cb77cbae,0x11001101014112e,0x3e1071e1cb176e13,0xe06b037e034e0300,0xb03001e13e053531,0xa001010005b7b7b5,0x2b552b4b444ba00,0x100100100101032e,0xf3005053001ef1df,0xfe05353ce0bf1d,0x311030031cfe01e5,0x3357750110199f71,0x301101302c013011,0x1df63e13135e1030,0x301a1010651df,0xf2e0460ff1df0101,0x102df065e06a12d,0x60006000b63c61e,0xe036e0370003056e,0x3e03004b04b3e032,0xf6032e032e032e03,0x101cb66cb00102d,0x7303034b00a5f703,0x7303b02df1e03003,0x3777502df033053,0x2df3732c191df30,0xdbdbab04b4b01174,0x590340044b444bab,0xe0602df53e011095,0xc02df54e070039,0x334b04b07082f5,0x5085fa02df037003,0x70031e0596fd02df,0x5050caf0312df1e0,0x91df00300702df30,0xcf0212df00391df2,0xdf3012df70030309,0xdfe02df0537306f0,0xb050bbcf0df50f02,0xbbc0b512dfd21df6,0x7b5b7001491df660,0xb6a2b2ba01105b7b,0xaa0b2b4b440b44b4,0xb664cf66bc662b6a,0xf00160b6660b6660,0x2baa0b01102002d0,0x440b4000ba2b2b6,0x12dfd21df712df66,0x12df00f0b0bbc0b6,0xb0b660b0b591df4,0xf2f60b0b660b0b66,0xe2b6a6622600062,0x660b600644460aa6,0xb60b666bc0b912df,0x1f169b60b6776660,0x600b9b0bc0162df3,0xc12df06b066722df,0x2df000d22df02100,0xdf3b6200206211f1,0x6c06222602266db2,0xf011066412df63b6,0x6e12dff0ff12d,0x5f677666f0f6f0f,0x2df200abdbdbab11,0x8702df602df3232b,0xdf01e22df1033837,0x822df00077337d22,0x1169f77e12df373,0x10003003bf1df030,0xe06b1df0301e22df,0x37001e3002203115,0x737f0f330003f0f]) (by decide +kernel)
def n41_d7_10 := decStates xRoots6 wBank 9 48 [0xb0417e0e1d820f9,0x3c106780c2e083bc,0x37d3800041be000,0xaf33820af118001,0x419e2c0415e5804,0x2f019f81067800a2,0x3c0003041de03041,0xb820d70000c106,0x4106b8000e0835c0,0x3ac1c69041d60014,0x307020eb2883810,0x7414082f4e2082e4,0x10189c1076884105,0x16041bc0a0417,0x3820ee018581077,0x383f8bc06083b806,0x7800384f800385f8,0x6a43fd447f005409,0x57d4c9657808965e,0x68bdaa12cbd0192c,0x11d15e3b1d17a021,0x63a2beaa3a2bcd,0x37838ca578bc745f,0x9dc5e994]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_10 : LevelN true n41_T 7 n41_d7_10 := n41_g7 (decHints n41_P 1526 [0x3f0f370033002211,0xaa13b737f0f33000,0x22df007300110110,0x330107b02df4303,0x6400200206422df0,0x2df0604400403df0,0xe06000b6bb61e00f,0xb05ce061e0f22df2,0x63c1f2dff50df3b6,0x113b6b07691df0b6,0x606791df812df3c,0x5470c4002002116b,0x9559202df574445,0x6b67655500700011,0x400400200211505,0x9779302df074440,0x2002119e0700011,0xd1d344b400436b40,0x300376b011093791,0x76b3732c6b300377,0x3df6b6400200211,0xc61f2df600044665,0xb6006006b6b0110b,0x116b6776666b67c6,0x795594004002002,0x70051e0110c02df,0xe0522df50550054e,0x400abdbdbab11051,0xe011093591d03400,0x2df4603df9e0353,0xf05bc3bb39bbbb9e,0x2110122df507024,0x703df0422df40020,0xcf02df0402df4400,0x2df000110bcbbbbb,0x8e0e12df61f2e003,0xf600022df222df05,0x3df660a1e060061b,0xdf63b6102df06650,0x66422df000660512,0x656660cc891df600,0x1df0020020e2ff1f,0xdf0004446b08c0ff,0x2f00612df3b3b912,0xc12df00032df2e0e,0x116b0065e0f12df0,0x461e044460002002,0xe01100b63c600044,0xe034411506b4e062,0x32e032e01132df11,0x332c5e044117000,0x44110376b332c70,0x1e011000012df070,0x31e070032e07007,0x34e030005b05b00,0x3200111efe01e300,0x3002000200723df0,0xf1010536300026b2,0x33e032e03035e098,0x11e0922df62e0536,0x23020bd2233b2001,0xdf011083686c0322,0xf0f1e3f0f33822,0x2400400116f0f330,0x558212df02c2dbdb,0x8f8e030053e01108,0x6b6e0a22df0009,0xfb22df0efe053630,0xf1df16101fe0c22d,0x5ae1712df60116d,0xdf1013ef1df13101,0xe1c0f54e13ae1e22,0x2df0502df1144001,0xe010015e0d22df31,0x71e052e0032df52,0x55e0115e0701b99,0x5a01105b7b7b5b11,0x2b4b4b744474ba5,0x771d32df171e12b0,0x7d0f77d0f79cd0f7,0xb60032b002b04a5,0x1164f532df70b7bc,0x55932dfa01102002,0x444732df0aad0f3b,0xf1110b00600002df,0x832dfd0f1d0fa32d,0xb0b1d1df1e32df1,0x2df1ed0febf232df,0xf77d0fb32df89f43,0x2002162e049f632d,0x60aa00650df06a00,0xe06000b616000444,0x16b050000b67e064,0x11a5b5b10e7b15b7,0x4b4b144414ba11aa,0x5e17772e1aa1171a,0x3aa35b7b7b5b1b1b,0xa4b4b744474ba33a,0xce60df2e73baa1e7,0x110015b317e60df9,0x21fb211221125b5b,0x732e18178fbfb122,0x422116b01233e107,0x191794b114114411,0xedb1ab04e17702e,0x31141144114abab1,0x106e107101e19179,0x517101116b8e15b0,0x5b09c5b5e10702e1,0xb72227fb23320223,0xe73b1179c8778fbf,0x5b117f0f9cf0f002,0x270233202235b09c,0x3b1179c877830722,0x2117f0f9cf0f03e7,0x4474b40040440200,0x11cb77cb4b4b04,0x12e077001342df10,0x476b4044720021,0x1e70076b1197794b,0xbdbdbab1176b9c6b,0xaf1df0740040440a,0x74e0772e0119779,0x1e011000701b2b2b,0x707774b000eb4407,0x30542df73ebeb770,0x3330003033b1df70,0x733003740403e7eb,0xf6f642df703eb000,0xf307072e07031e07,0xb0eb008cf030442d,0x737303373003030e,0xb225b22eb70ebeb0,0xe8fb236e2fb11fb5,0x1e2028832e233221]) (by decide +kernel)
def n41_d7_11 := decStates xRoots6 wBank 9 48 [0x3a5f8083a5ed587f,0x7874af000749f150,0x2e20e97a030e95e9,0x2bc008527c4e1d2f,0xa7e8080a5e80d0a,0x7c0002029ba00010,0x7000b80a6f8340a4,0x19e0f0295e0f0291,0x679400a578001e05,0x1e030295e0028014,0xd80a6b80006053,0x20535c0007029ae0,0x14dd3d014bd000a,0x53f82c052f8007a,0x6c000b014de00058,0x1c0a6b0000e053,0x7e000309f060fe0,0x4f8c87f000309e06,0x3cbd012a4bd000c8,0x7438de0e4395e027,0x908f00090af120d,0xf00108af210de00,0x211]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_11 : LevelN true n41_T 7 n41_d7_11 := n41_g7 (decHints n41_P 2113 [0xb5b1b0e7b1b5b71b,0x1b1b3b1ba2b112b5,0xb4b4b1b4441b4baa,0x1e1b71b0d72b11b2,0x30055b331b3b9c3b,0xb21b3b281185b5b3,0x811b8fbfb32221bf,0x1b3331b3340df733,0x42df333e42df331b,0xe2dfa1b1b3bec1b7,0x353d1df5377f1df7,0xb42df266a42df,0xdfa2b112b226c1df,0xaaed3b803df3ba42,0x6f1df444842df0,0xdf60d550d6601bb0,0x9b4d1df62d1df942,0x1bedede0f742df9b,0x6b51b2339b9b551b,0xb7e2df49119221b5,0xd733911b94b3341,0xf9ca4f1e1b33351b,0xedb5ab330e1b842d,0xe2df49119abab1b0,0x35733915933341b8,0x5942df9c551b5533,0x1bec030035b1e355,0x3055000556b51b00,0x9c533552c3553573,0xb3ba3118335b42df,0x220d1df0e7b52a3,0xd338158005444a4f,0xd1e3552c35535550,0x6a02b2b02002115e,0x44460aa66903df3b,0x52df551106bb0006,0x119b6552e67c6660,0x2df40990abdbdbab,0x193595f1df57479e,0x52df7565571e5751,0x513df9c75b775550,0x58887231135b5b77,0x2278fbfb72227fb2,0x77573b57779c802,0x779c9c150df00077,0xb2282613df007fd7,0x773b0c0c3b08228c,0xf8f23b3ba6f652df,0x11622fdfd713dffd,0x50df84c4ca52df26,0xf1df222852df0221,0xfa62dffdfd006c00,0x3bb62df3bb52df7b,0x5d1df952df150df,0xefd150df0003b3b,0xdfc52df42f452df,0x552df752df07715,0xb00b0bd8f0b54f,0xe0b6660b0b110b01,0x31dfd62df00b0b00,0xbbc0e0bd52df4,0xb9b0e0b2af452df,0xc1df813df1e0b005,0xf1df112e2df610b4,0xb0fde62dfbb066f2,0xf3e09b0e52df9b00,0x1df0be52df0b0c1d,0xe0905d0262df007c,0x9af7e04044f52df1,0xb0cfe0552df00fe0,0xe2df3320b1e0200,0x440b4b409995430b,0x90404409904b4b04,0x53e0072df3e0aaf0,0x9b9b56e0652df09b,0xdf20b1e0200b7e05,0xb460b1e2df6920,0xf3e04440b044095d,0x72df1e0372df00e7,0xe0752df09b0b2e01,0xb050000b9b9b0b6,0x4711722706b07277,0x444794b00459997,0x77077000570b5779,0xb0b0770b77009c0b,0x110b220b06b00b2b,0x440b9990b49c1df,0x2df0b6bc31df6b2e,0xdf00b0b0000b0b47,0x55f0b000b0b6b852,0xf52df0b0b770b0b,0x3abab70edb0ab070,0xf1df074099954311,0x7055e07090444093,0xc1e020bb1e0752e0,0x9bc4ac1df11bc22b,0x4f1df0bc44099,0xbb3e0572df008bf,0x52fbc2e0952df,0x83b0b00f52df0b05,0xe2df64c80b03d00b,0xb9990b0a0060b2,0xf31dff62df0005d,0xb0b00bbc00bcd0b,0xb000b0bd9fa52df0,0x2df0b0000b0b83f0,0xc1df1e0203b0b026,0xf3e2df912df76f21,0x6d0dc1dfbc1dfb7,0xaf0c12df6e04446b,0xd1df000572df3e0e,0xb52df0003b006,0xb4e00b00b1fd52df,0x6116220b1e0200b6,0xe04440b1e04440b0,0xc52df00b3e038f3,0x51e00b2e0a1f0b00,0x1e050501e75b0707,0xe07055e079e06b07,0xf0b200b00b1e0752,0xe03d00b07c0b813d,0x441df4e06b00b2,0x462df00b3e0672df,0xb1e05000b3f0b2e0,0xe070007050733700,0xbb3e09b52e075074,0xf662c1df06b05bb0,0x6b0f62df0cc1d,0x62df031f4e0a62df,0x50009bbb2e0c3fd,0xb550b50b0b56b1e,0x50c0c5050553b1e0,0xb000b55050550505,0xb3c1df3b0672df00,0x1df8c1df0be62df0,0x72df0b06dfc1dfec,0xdf3b0001f1df00b4,0xb5e0a8f03b0b62,0xf61df00c62df03b,0x1e00b3b3b0b0bcbc,0xb00b372df003b00b,0x5b30e7b75b3387f0,0x474ba1b3ba31135b,0x5e32b172b4b4b344,0xe3282df3730d73b7,0xf2667ed32c331e71,0x1622db1df000d72d,0xb803df3ba72dfa61,0xdf444872df0aaed3,0x67c7c601bb000de1,0xdf0d6541dff72df6,0xded3b582df3bb72,0xd382df0d972df6ed,0xbb9b8d1df67d1df0,0xedf91df772df9bbb,0x39b9b77edc72dfed,0xdf330d73b74e32c3,0xe32c5e31e7333082,0x7c61e3676ed6709f,0xdf6eb1df67c782df,0x2df3b0d6541dff72,0x182df0d6ed0d3b48,0x9bbbbb9bee1df60d,0xd7c6fbf666e72df6,0xb67c6bb2e60ded6e,0xf0d69b6bb2e60d63,0x6bb9b2e6ed0d682d,0x105b7b7b5b119b0d,0xb4b744474ba76a01,0xdf4e73b112b772b4,0x20021179b779c740,0x3df3bd82dfa0110,0x4b82df0aa740df69,0x1106bb000ce1df44,0xdf3b092df3be82df,0xbbb9d1dfc82df740,0x740df1a1df982dfb,0x82df9ba82df740df,0x3009b9b77740dff,0x1185b305b500034e,0x50180fb22fb20028,0x803e2031e23e088b,0x5e2fb11fb5b225b8,0x1e202e2021e8fb20,0xb75e0242df700044,0x92df7244074b1e0e,0x94471e4744000202,0x1e41e02002444977,0x1e91e41e020021e9,0x1e93e40020192df2,0x3c400b3e41e91e4,0x5000641df061e04,0x6cb00cb00500cb50,0xbebcb0cbeb060b3c,0xf0cb0492dfcb000e,0xcb0eb0eb002a1d,0xf665dcb06eb000cb,0xebcb0ebeb0cb5b0d,0x3c00b03c00b5544,0x2df4b1e0ebebcbeb,0xcb03c00bebeb1c59,0x63c60b3c3c0b0cb0,0xcbcb5dcbeb0cb00b,0x2df1e0403c400b00,0x892df000741df0d1,0xb003c000beb00,0xd0eeb03c0b3c0b3c,0xf0692df392df1e05,0xb0eb003a1df0d61d,0xebeb0003c000b0e,0xb07f3c3c792df0b,0x1e020024445debeb,0x1e41e020021e91e4,0x3e40020b92df21e9,0x9405e41e91e41e9,0x9042e0862df0b090,0x2df4b1e0ebeb0900,0x3c902029209440c9,0x71df3c3ce92df93c,0x20022e494991e4f,0xe0962df04440441e,0xeb0401e41e020021,0x3e40020d92df21e0,0x3c3cf92df1e40202,0x944081df]) (by decide +kernel)
def n41_d7_12 := decStates xRoots6 wBank 9 48 [0x464fa8c7f012a0bd,0x11da072b008fd002,0x500034046e80ccc0,0x2c023740016011f,0x117a030b008ed00,0x16022f488022f510,0x685c045ebc0045e8,0x60e011da0303808e,0x8cd0003c047680,0x22f5e2022f4000f,0x3c046eaa8045e8c4,0x2374001e011ba001,0x22300008dd550000,0x2b4b0022b4ce022b,0x46694404568b004,0x345e03011da033f0,0x1808ed0f00c047,0x4047a80006023340,0x3540007011aa0003,0x3d1b868ad000a404,0x515a310d17a0b0d1,0x2691d95b571f4581,0xde47680c1c3b3b,0x72b1ae032b15e1e,0x1e64f800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_12 : LevelN true n41_T 7 n41_d7_12 := n41_g7 (decHints n41_P 1729 [0x115b5b10503e1010,0x211221112215b9d3,0x817f511881fb22fb,0x5b3e07010002e10,0x2ba31135b5b70e7b,0xaaa02b4b444ba2b,0x1df014e0752e072b,0x116220b1e023e0f5,0x2df000440a2b2ba6,0xb1e05000662e00a,0x1fb1fb36a2df0010,0xe2012dbabdbab230,0xf063e212e21e8217,0xdf8a2df69a2df0b8,0xf452df67a2df940,0x22e6940df6602627,0x3b163b110220284c,0x8133af07b9f2e616,0x10513b1fa2df80c1,0xa62df0110101110,0x1e1ab1df1140df10,0xf11221211219a2df,0xa3f3b11ea2df0b2d,0x11e22df101051e1,0xbb1df1870df10101,0x881fb22fb21123e1,0x2828551e1813f511,0x4d5b55b3b3b1e055,0xf53b570c5131353b,0x5002fb22fb55ab2d,0x71b31b01b0700225,0x281e305b35b33b33,0xbbb2df1b3b331128,0x1b1b112fb22fb1b1,0x10ad1df123217122,0xb0105b11223df14d,0xf3b1e12121115b15,0x13b8fb22fb11cb2d,0x5b35b4e02121e08,0x202fbfb2e0232030,0x2df2127778078fb2,0x5b35b3333b30032b,0xb2df63b332023330,0x2df8668fb22fb66d,0xb2202202220220d2,0xf52220210132ab2a,0x7172285083e2fb2d,0x2122012221223011,0x82e23b2df212213e,0xcb8b2df6c52281b1,0x3b0652df00c0cb,0xcb2cb2cb20ecb6c0,0x8cb6363cb66cbcb2,0x5e2cb088cb8cb282,0xf020baf062920df0,0x9b2df006c20eb2d,0x3b0552df752df6c0,0xb226c26c221e020f,0x6c23b23b206c26cc,0xdbf63b606c6c026c,0x2220ecb06c26c02,0x375b05b1e082823e,0x72fb2fb020200101,0x60c55838371b71b0,0x1818111b5b05b1b6,0x2fb2fb1b23b21b0c,0x10134d5b05b7e011,0x5202fb2fb0fb1e0,0x64c2023e00c0882e,0x8884f00200288101,0xc23b002200c02020,0x3d16111601166110,0x8611211288116188,0xe026112211621218,0x10163b2025e03b2,0x26c003b084f00500,0xbd1df113b03b2020,0x13b1111c011982df,0x6111b4e13b1cb1df,0xe216212126c1113b,0xe8fb22ab3e251171,0x2fe21e804fe25221,0xe8fb22ab3e201170,0x2fe21e804fe20221,0xe8fb22ab3e231130,0xfe21e804fe26b221,0x8fb22ab3e2311300,0xfe21e804fe23221e,0x2cb21e81e2011700,0x4e21e88e285e2022,0x88007288e20c2df8,0x138ab8ab8001e808,0x2fb2fb8802028010,0x8518811801178308,0x8288812128188818,0x7892f082cb25182,0xf182ab2ab3e20207,0xe282883e21313871,0xdf8e25b2df6b2df2,0x1e2fb2df22011e12,0x22040f0952df26c,0x2162f17a2df04fe2,0x24b2df7b2df2285e,0x200553b50505554e,0x50852250c0c5523b,0x23b5202085885880,0x18f0f12df276f022,0x1df02fb2df202220,0x3b0b62dfb52dfcd,0x2e23b2020008f1df,0x71df006a2df3b23b,0xdf3b3b8a2df02200,0x3b04c3b01e20281,0x1e2f3f202eb2df08,0xdf6c2e26c2e20116,0x602fe202203b0c52,0x1e26c2e26c1e2161,0xdc01ab1001130303,0x131fb30cb0cb1001,0x133c13df310111e0,0x10102e13135e11e3,0x171cbcb13c2dfcb1,0x14d1011dd1df1232,0x15b7b105b11323df,0x2df3b1e12121115b,0x71b813b81221116c,0x60c551b1b838371b,0x1818111b5b05b1b6,0x1120201b23b21b0c,0xdc22ab3e231131e2,0x1e804fe26b4e21e8,0x1001001132e0be2,0xe015b0115b4e0101,0xe13135e12e011011,0x1323021010001003,0x3018c2df10200201,0xc220021fb20cb0cb,0x2112323202122326,0xccb2121213132211,0x117171010cbcb26,0x3e2122db12221223,0xb182e27c2df21221,0x1881185117832281,0x88121281888188db,0xbab1e04140182828,0x44040045e03dbabd,0xdf3e0a0a4e093590,0x3e06a2df02020c62,0xb3b9c2df044000bf,0x6000bf000091df3,0x2023e502b12b6b0,0x50440a53ba656556,0xa4f2e5100]) (by decide +kernel)
def n41_d7_13 := decStates xRoots6 wBank 9 48 [0x3b019c0af001c09f,0x7c0158069be0e381,0x7834cf000581a6,0x4060d2bc460d27c0,0x3834f70000c1a67,0x1a6b8000e0d35c00,0x493e003213e00148,0xbc27c007827c015,0xc46e5782c6e5780,0x403f9746f01974af,0x7801e85f800404f8,0x4bc2fb945f003d09,0x2e2fc005e27cbc3f,0x7dbe3f8005c4f800,0x64427c3c4427dce3,0x2bdcc2f80c885788,0x343f80c16578b016,0x72bca2172beb63fd,0xfe2a1feb83f80c2,0x7f3e0de0e3e15e6d,0xae8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_13 : LevelN true n41_T 7 n41_d7_13 := n41_g7 (decHints n41_P 1756 [0xe0602025e02b12b0,0x16bb60440a00a5,0xe091906b050006bb,0x45e03dbabdbab3,0x2e03500935904404,0x3000aa1e035e01,0xd8f0bf2f0b067770,0xf7c69a2dfd62df06,0x461df069b0ba61d,0xb0b6fc2df0b3d2df,0x90b42e60b6602029,0x60b1e60b0b604404,0x82df6114d2df0b4e,0x161e16a1df16111a,0x3307037e14bf1611,0x2c33dbabdbabc1f6,0x4439bc4434994333,0xbc66bc13613bc914,0x66bc5d2df0cbf0bc,0xdf7a2df020212fbc,0xc49945cbbbcbc4a1,0xbbbb1bcbc11bc44b,0xec2df0bbc66bcbc1,0xdf660c0c5aa50bbc,0xdf0b0b0861df0912,0xf0bd52dfed1df5d2,0x1df8a2df02020b11,0x1df009c2df3b3b5a,0xd2df50fb4f044047,0xd2dfbcbcb4f3b3b4,0x6f5f3d2df611f662,0x1f0b0bbc6bc0ccf0,0x44004401e602024,0x6660b60b6160b111,0x7d2dfc41df60f2f1,0x6020266d2df950df,0x3ba6667c66aa2df6,0x6bb63b10060440a5,0x2026e01009b67766,0xbb60440a00a5e060,0xdf6b050006bb0016,0x18d2df011d0f1622,0x2df13b9b9bfd1df1,0xb6e101021212111c,0x11611441a11a9bb,0x2b12b1519b1b1e10,0x212121159b51150,0xb11441a11a3e101,0x101011551e10011,0x14b6e13100103e10,0x1bd2dfad2df1e14b,0x1b03031e5cb13c11,0xb111313110303655,0xe11b13c153c14b14,0x11104b14b110101,0x11011dbabdbab01,0x91141143e14b44b4,0x122f511654e1931,0x4b014b130010131e,0x3001013305051001,0x1302c0101132b1df,0x3131013df3e10303,0xcd2df6113132e131,0xd3f0b0bbc0303651,0x5b7b5b7a1dfba2df,0x110b0b13130b0b7b,0x40b44b4b0ba2b2ba,0xb0b2b1aaa0b2b4b4,0xbc0bed2df0f2f060,0xa1dfca2df51f0b0b,0xb0b16160b0b02028,0xa2b2b0b2baa0b110,0x3e0b110440b4000b,0xc12b406a10b15020,0x110011051310b2b5,0x212120101101100,0xa6111aa110b5e101,0x51e1610b14414011,0x10013e01162e010,0x3e011da2df000101,0x7e1515011011e01,0x112e01e1011011e,0xf00010100100012e,0x1011e013e011ea2d,0xb02b07e1b0f10b01,0xf9e0101011011012,0x3e07b5b7b5b0fa2d,0xa2b2ba1c5f151313,0xa1aa02b2b04b444b,0x9e010100101002b1,0x16164e020200b2df,0x440a2b2ba1b0f10b,0xb0b1010005000110,0x3102b5c12b10b026,0xb1722df10e2df1b1,0xe1df113e2df0119,0x10b2e10102121211,0x16110011441a11a1,0xa7a17111e2df1b1e,0x7b17b5b1e11e1df1,0xb3e1a1a117b5b15b,0x1bb1a4b444b119bb,0x34e2dfa1ba777aa1,0x37b5b7b5b3332c1e,0x4b669b63b33a3a33,0x1731aa6663ba4b44,0x2b61e131112b2b6e,0x111bbe1771a2b1b1,0x1b3301b0711a11b6,0xbabdbab5c5c1b1b7,0xf1b5c3311494933d,0xb1141b440e1bef2d,0x10112e01b1b441b1,0xb2df0001012e0100,0x112e011e0100111,0x1e15002e15151e1,0x1e10143417111011,0xe14141112126b102,0x44111103df003df3,0x41011191de2df91,0xb1abdb1dbab2e104,0x203df3e141411dba,0x91bb9144111303df,0xb1e107012b02b111,0xa1a7b5b15b7b17b5,0x72b4b444b111a1a1,0x7b5b1e10110012b1,0x1a1a117b5b15b7b1,0x72b1bb2b4b444b2e,0x23332c3330041477,0xf66b1e3404333020,0x9669044366503d,0xcf2e02b2df004140,0x404030dbabdbaba,0x703df603df0003,0xa357009bbbb90440,0xb57b5b0c551b55a3,0xa12b12b7b5b1b5b7,0x4b444b5550c1ba3b,0x33b30d70d72b152b,0xb2e1df8e2df0da3a,0xb7b3b7b5b3b3bec3,0xb13131b1b7b5b3b5,0x3b3b803df3b3b1b1,0x7772b1bb2b4b444b,0x6667c1e69e2dfa1a,0x661010667b5b7b5b,0x444b66903df63b77,0x11701172b662b4b,0xf10217c2df124411,0x1b2e413e41444b1d,0x71e40117200211b1,0x2df20701b4b014b1,0x2123e49a1df0213b,0xe411b11b5e402020,0x1e02b12b011b11b7,0xa0a07b5b7b5b0007,0x772b4b444b000a0a,0x2b]) (by decide +kernel)
def n41_d7_14 := decStates xRoots6 wBank 9 48 [0x480e2bebe3fd787f,0x41bc08278c45857a,0x4000423c00042bc0,0x578007e478007e57,0xcaf1880caf7a80c,0x60199e230195ef60,0x971180006678003,0x596e002212e0044,0x172dc000b25c00,0x1c6c6b8002e4b8,0x40735c000f0398e0,0x18e230001cd70007,0x11800526b8000607,0x7a0b2017a100190e,0x12b458402b462402,0xa85ed80a85e80ce,0x1950ad17950bd0b,0x76c43ed847d378fa,0x256ba0165e8842c5,0x28bd0f028bd0526,0x3db18fa030515ad5,0x1eb21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_14 : LevelN true n41_T 7 n41_d7_14 := n41_g7 (decHints n41_P 2064 [0xb5b3533350511e53,0x53b33a3a3337b5b7,0xb002b4b44744b4b3,0x7b5b32e032e01002,0xb00030a0a0307b5b,0x2b662b4b443b44b4,0x342df1011132df10,0x8c2df102e1001011,0x141414149e101011,0x1b551b1b1111b1cb,0x29ca4f1b1b9391b7,0x1bee2df191911020,0x114041e1b4de2df4,0x151df0022df2002,0xf52df444a03df44,0x1df0204b2df2090f,0xa2f2e13df023e4aa,0x5f3f2dfbc2df1e40,0x444d03df44571dfb,0x251df0122df2002,0x4b0bb4b00b444544,0x5b2df2993cf90999,0x3df023e4ba1df020,0x4992909990d1f2f1,0x990be3f4f2df0b1e,0x494499e4f96f2df9,0xb9bb09004501fe,0xb44ca1df6b2df0bb,0xbbbb9020292090b0,0x4992e490bbbbb0b9,0xdf0222df20027e49,0xb444b03df440351,0xb00f52df0b00bb00,0xf0207b2df20090fb,0xf2023df023e4da1d,0xb1e400220022044,0xc2df0b0b5cf5f2df,0xf0b19fbb7f2dfbbe,0x492e4e03df44581d,0x2e0072df0b7e0644,0xb35bbbb58e08b2df,0xcb05cb3e0681df3b,0x2df4e044000442e0,0x2df3e0172dfce0f2,0xbbbbfc2df08fe09b,0x1e0440055e0781df,0xbab1ab1e10117134,0x11949411db1dbabd,0x3e51b134141e1414,0xbabdbab9c551b939,0x1b4bb45bb191911d,0x9195553311434555,0x33dbabdbab336557,0x455574bb45bb9090,0x1ab1e10117173345,0xdf9e1db1dbabdbab,0xf961511b41414cf2,0x212121e1011052d,0x141149911bb19901,0x2dfbb949499994f1,0x3df45c11441996f,0x1e1011c82df13c1c,0x1b4e1bb101021212,0x1e17f2dfbb194f11,0x1e015c41414df2df,0x500500a05a050505,0x50ab2df550509b5,0x501e505052e05055,0x454509bbbbb9b05,0xc7a4f50550a550a0,0x71b01b771b1b7677,0xe1df61bef2df1b70,0xb1bbb2df69b7bb73,0xb67c1b1b6ea1df61,0xb65e1b7c6bb661b1,0x41b41b1b9b1b61b9,0x1b9b6a1b61ba5c1b,0xe1df203dfaa9b1b6,0xc3b3b73b700c03b4,0x110c13b03b00e3be,0x12b2b3b13b2b1441,0x13b3b10102b12b2b,0xba01011322df1e01,0xe1df01303df10a13,0xf03b0272df062df5,0xdf011cb2df3b9f1d,0x108f3b423df01fa1,0x2df5e103b03b0110,0xb2b114141113b10d,0xf101ff2df02b3b13,0x700c066603dfaa77,0x44331e6330606667,0xb2b32b2b63b3b2b6,0x63e03b660602b32,0xdf00a03ba0cc01bf,0x162df6e1df00703,0xb1df060db2df603b,0x3b606062e06060,0x3b0881df63b60660,0x2b663b2b3b046b4,0xb037f6b03b403df,0x3b1e00b1e0a0a0cd,0x808076f3b200020,0xe61df3b3b9c2df00,0x3b3b2d2dfecf006,0x2b03b1e0991e0440,0x5e04445e03b1e02b,0xfe0eb2df3e0372df,0xa81df3b3b3d2df08,0x1144491e05d5d5e0,0xf0c250c50c050555,0x5990c0c550502076,0xc540402b2b050506,0xdfc03df11a3b3ba0,0xdf3be82df3b3b7e1,0xb2ec3b03b03b0092,0xb4d2df03b02076f3,0x3b1b3b113b50f0e3,0xb3b0603b0903df3b,0x23b3b43b40403b03,0x1e41e0032df0200,0xfb2df21e0572df04,0xe02021e402020020,0x9fc03df5d2df1e42,0x49000903e4b81df0,0xc12e4a03dfb03df4,0x1011f82df030df13,0xc3e10b1010212121,0x1113c4141401113,0x522df20021641414,0xf0362df45d40bbf0,0xb1df0200c2df2002,0x21f2e23df021e41,0x75ff03dfcc2df1e4,0x11e4d03df4771df,0xf0df101e1011001,0xc6e17b5b107b17b1,0x3e511c4e1313dfe,0x7b37b5559c551b03,0x1b11c151c131311,0x100101171e011101,0x1122c0505001db17,0x119c16b06b016b0,0x6b3e11b155e10505,0x113e011b156b516b,0xeab8008000200200,0x802202db0db020,0x3180122012010128,0x2208208082002e28,0x5220202022203202,0x2205057e217b17b2,0xe19d131001101110,0x1165112212112133,0x284e0500011114f5,0x20200101300620,0x32e201131e205202,0xab2ab220edb05052,0x112cde2131301fe2,0x7b205058e1dfae20,0xb2212c159e27b222,0x3e0110005fe25b25,0xb015b4e010101001,0x17b07b0113136e15,0x10001002e12e0110,0x27b22e0ae2011010,0xb25b2215156e27b2,0xe10110111005fe25,0x122129f0df111224,0x14c8112212c9f4d1,0x1011131803f0c1,0xf3b10f0df08e1011,0x11c2e15b0111423d,0x5363036e030cfe05,0xce0623df523df9e0,0x5181110116611516,0x211a23df611132e1,0x8621010166112101,0xc3b606ce01321218,0x60f1c2e012130,0xe0505000e6f1e055,0x200111e06b3b2022,0x2faf11029e02000,0xf150122012ab21ab,0x20222020edb1b2,0x222e02d23dfc23df,0x1001011020025e0,0xb01e18008008082e,0x18318188185b815,0x8100818817b017b,0x1661152e80080880,0xe101e152e1518101,0x1e15b86110101661,0x16]) (by decide +kernel)
def n41_d7_15 := decStates xRoots6 wBank 9 14 [0x3d17884bdb2884bd,0x95ab61097a1e109,0x21eb397b661f4062,0x7806273b462272f,0x1500028b503828b5,0x2e89e5d0fc00051,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_15 : LevelN true n41_T 7 n41_d7_15 := n41_g7 (decHints n41_P 466 [0x1013024d201e2022,0x2e24d02221cf0222,0x608880800083b08,0x2020202008810130,0x101166104c20204d,0x1121212112e8182e,0xd132121516212126,0x82df0c4c9e1df224,0x134d4c626204d08,0xc4d28282e2882e21,0xc6e2011822df4e26,0x22e9f1e2834f082d,0xb8f4f182e2db22db,0x6ae2511606fe20ea,0x52e27b227b2e21e5,0x4fe25b225b22161,0x112e818111611661,0xb162121261121212,0x1568302e51321217,0x3ba1ca51c5613181,0x15151140407b27b2,0x1414112e81811101,0x14111db1db2db212,0x1e57e030cfe0154,0x62e0503fe07b007b,0xf4e058fabf0b22df,0x3d5ae1df00c23d,0x1c00662df00e1f5,0xdf63d50660063b00,0x361c363d539f6a23,0xa9f00523df0d81df,0x7b03d50060f1c000,0x6b5006b50057b01c,0xf1c001cfc823df00,0x22df922df0004e0d,0x3df4e04af851df0c,0xf0762dfbe1df00d2,0xb6b00d40df2d0063,0xf79fb23df913df06,0x29f00623df0e81d,0x6b923df03d060f0,0x8fe0307fe047f6b,0xfe0f23df17fe01e3,0xb2e055e09b6bb608,6]) (by decide +kernel)
def n41_d7 : List (List Nat) := ((((n41_d7_0 ++ n41_d7_1) ++ (n41_d7_2 ++ n41_d7_3)) ++ ((n41_d7_4 ++ n41_d7_5) ++ (n41_d7_6 ++ n41_d7_7))) ++ (((n41_d7_8 ++ n41_d7_9) ++ (n41_d7_10 ++ n41_d7_11)) ++ ((n41_d7_12 ++ n41_d7_13) ++ (n41_d7_14 ++ n41_d7_15))))
theorem n41_l7 : LevelN true n41_T 7 n41_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n41_l7_0 n41_l7_1) (LevelN_append n41_l7_2 n41_l7_3)) (LevelN_append (LevelN_append n41_l7_4 n41_l7_5) (LevelN_append n41_l7_6 n41_l7_7))) (LevelN_append (LevelN_append (LevelN_append n41_l7_8 n41_l7_9) (LevelN_append n41_l7_10 n41_l7_11)) (LevelN_append (LevelN_append n41_l7_12 n41_l7_13) (LevelN_append n41_l7_14 n41_l7_15))))
def n41_x7 := toC16 n41_d7
set_option maxHeartbeats 0 in
theorem n41_len7 : 734 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 734) (nx := n41_x7) hs n41_cfg n41_l7 n41_len7 rfl
def n41_d8_0 := decStates xRoots6 wBank 9 48 [0x364f86c7f1306cbf,0x7800264f84c7f000,0x13ee91fed03fa247,0x112f44c112fc2411,0x4225f860225f87c,0x704844af03044bd0,0x17e020897a080897,0x1127d76112bc1c11,0x1c2257800224f8bc,0x713844bd01844af3,0x17e1f0917a260917,0x122bc0c122f40212,0x24245f874245f824,0x70b048bf01048bd5,0x17e070917e440917,0x1227c3c1227c1c12,0x1c245e80c2457800,0x63f8cc5f0b0cc9f1,0x1fc1c592fdd63f8c,0x31e91e3d17cb2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_0 : LevelN true n41_T 8 n41_d8_0 := n41_g8 (decHints n41_P 3965 [0x51e72002cd072b05,0x7078e04447050,0xe0511f00051f0005,0x7cd9b71e0772e07b,0xb7375b9c7b07b05b,0x9b3c4b0555378b78,0x74e04b4b9b04744,0xf0090f0050050007,0x7020f9c00500500,0x52e06d06d0030f,0xdf506b7003b70005,0x6dbb2e059b77960,0xbcd9b9b5005006d5,0xdf9b9bbb21c1e02b,0x3b6f2df9b9bbb8f2,0x49b3c00a23df6d9b,0x70f4e0eb09b04bb4,0x6d0063f000a0f0,0xb1e09b9b61f0002f,0xd0001f03b040f3b9,0xbb001c2e06d06,0x12f9b06b6b003b3b,0x6d025f009b9bbbbb,0xbb41f9b009b6d3b0,0x3653df01e39b3c00,0x5b3ca2dfaa2df330,0xb37d2e35b37b37b3,0x6334b4b334344334,0x32f335c3b3b5c5e3,0xe32c5e369b1e6333,0x9b61e36667d660bf,0xdf9b9b06753df00e,0x26060626da2dfba2,0x23df7d9b3b80f9b6,0xeb09b646449b606b,0x43f667c7c6dd9bbb,0xd5c3b89f3b5c653f,0xf9b81f65c35f5c67,0x6615f69b9bbbbb33,0xe65c7d67d7c645f6,0xb2e65c63b67c6bb2,0xf5c69b73f9b9bbb9,0x5c65c9b2e67d5c42,0x17b7b8b55b16679b,0xf1a15515b5b8b67b,0x48b14b1a18b1803d,0x8d8b1b4b4b8b1414,0xb1f15175151171e5,0x8b5118b61e583f51,0x2e5115152f6a1f51,0xbb3e18b1b18b55e1,0x5b1e015158d519b,0x2e0a03005b07b07b,0xe05004b040404b0a,0x3be01e308fe0307f,0x35b37b37b35b38d3,0x4b3a333903df3a1e,0x36334b4b33434433,0xe5333b3f3357575e,0x69b6509fe32c5e31,0x8b7f1f9b5571e365,0xb78b5571e50e2b05,0x9b9559b7a2f57558,0x569b70509b579b59,0x65b0df760e2b7050,0x57571e505990579b,0xf662f5919f955757,0x3f609f5607f575b0,0x955995767659955c,0x2baa0aa2b6d0559,0x505a57572002052b,0x80084e044450aa00,0x2b5009992e0707,0x700053e02b2b050,0x5b81e05b81e0752e,0x52f9c921df536888,0x800a06d9c6d5a035,0xeb0a3f0484496f,0x50c5f0804c808080,0x60880884c884c885,0x879f08f6f83e09c0,0x80880060c0808008,0xd4c808808c3f664c,0x153378088084c806,0x132002663359b175,0x64440c0a3b3ba31,0x850604c867007003,0x6662b2b609907700,0x6006604f93f62b9b,0x60c6607700067c66,0x2b3352b52b8b1500,0x35151533003552b1,0x51591df15017515,0x4c870505857001d,0x2b50599970070c00,0x1e50072b2b559b57,0x3f7009c555007500,0x1e57b000595f759,0x500358b55531e57b,0x202df5551e030f55,0x4c554e0fc05055,0x505550054e050b2f,0x7051e05550054e05,0x2e0507f1e5055006,0x4e95005005504cf5,0x55535dccb1e0dccb,0x4000f555403583f,0x91e05052e099900,0x992e05051e0900cb,0x50cb024fcb90900,0x7009cb009079f050,0x92f59962f555906,0x2b8b752b52b33559,0x35755533003552b3,0x55062df55007503,0x70c000800857003,0x559b572b50599970,0x5d3f555707502b2b,0x6700655500750055,0x4c55b1e8005c1f75,0x358b78b5375b84c7,0xcb2520f73c2df527,0xcb283d2df217f8fb,0x7584ce1f5fbfb34f,0x865f8cb575757578,0x584c8e1f58824fcb,0x3e84c4c8f4f4c855,0xcb88cb76764c884c,0x8cb88cb8b0f774c8,0x860df84c84c67f4c,0x20021b1b8860df88,0x5159b77a73ba3113,0xeb07444705758b17,0xb77570703cf1e700,0x4c780c0c771b001,0x7677000707005708,0x2b2b70997950770c,0x3cb999002b9b777,0x359b555353cb1e,0x54e04999009b555,0x900995009992e05,0xf050050cb034fcb9,0x67009cb0092e0a3,0x591e099b55590550,0xe2b900cb095909b,0x2b009594e01e51e0,0xe2b00909ae05b0e,0x999e0998e0e1f0,0xb90096e0992e072f,0xf59bbb251e0250e2,0xa09e2df59bbb9f2d,0xa506dbba23df6d55,0xeb09b049449b900a,0x1e0aa556dbb000a0,0x90500500095f0c1f,0xbb009b9b92f0971f,0x4cf04c067f4c9b00,0x1c099006d06d00,0x9b099000c0c000bb,0x1e909b9bbbbb59f,0x9a60df9b000e2b,0x9b5281e5289999b9,0x459b55545559b555,0x95e585589594b959,0x8517f8999599952e,0x9953e9596f855855,0xb4e99b5e970c76b9,0xab8db0db0ab89e99,0x554055b1f555b3f5,0x89095d9594090f5,0x9591e05050d3f580,0x8508065f899901e,0xf7099903e90f6f85,0x971f4e919f5e9004,0x55a1f5552c1e56e,0x7b07b025a06d555a,0xfc0504544550025,0xe05550058e050500,0x5500e4f507c0c051,0x54c0509f1e50550,0x50051e05506d52e,0x3001b37350051e,0x55200270073bf71b,0x85581e70440a3b7a,0x337999735531b1b3,0xc5572b9b7772b2b7,0x870c57750c0c3e75,0x30303335b803035b,0x3337d3a3888821df,0x383863303484803a,0x83883882c1e38338,0xf835c0c0c5c1e31e,0x2e38c3f6668338c0,0x6838838383388388,0x1b0035531e86867d,0x10110131b1333003,0xb3538332c31b8331,0x3339991b35c1b0c1,0x532b8b1b11b2b2b1,0x2c13f1e371b31b33,0xb31b14f5111e31b3,0x303337b35b35b37,0x9f1df301e3fe1df3,0x6e363302e3030333,0x335757313fee3e3f,0xe3507f5565333a5f,0x2e365603f651e35b,0xa32df01e34b2e34b,0xc3322df222df3303,0xdf343999dc30303d,0xbe39996334333e22,0x556957576e393339,0x93393332c5e3962f,0x682f6993933991e3,0xb31b7e3533305369,0x332c31b8331b2e31,0x5c1b0c1b2b332b38,0xb2b2b1b3339991b3,0x31b3ed7332b8b0e1,0x32c339b1b71b1b33,0xd535001e31b9b51e,0x330031b03330038,0xb1e533353571e353,0xc55c2b332b83389,0xb9b5552b2b539935,0xdf33359b51e35332,0xb35b8b82df3330b2,0x2df3238885b87b37,0xfb32828fb323334c,0xdf70c71e38338633,0xf776833821f83240,0xe83385cf383338b0,0x3833883883e38833,0x1e868622f6838838,0x1b18d51e30035003,0x3533353311011013,0x3352c53833383355,0x5399350c55c51135,0x3575f2b9b5552b2b,0xe3a1b31b9e31b31b,0x31b51b57a03df1b2,0x2b33383832c3371b,0x9b1b0c331b1e32b3,0x8b1b1b2b39931b1b,0x200250052b2b1b1b,0x3005353a3b3ba55,0x50c0440413df51b0,0x58580c550c5e55c5,0xf50c57550c51b353,0x5552b2b5399355b5,0xa3320021b0032b9b,0x11044080f1b3a31b,0x3371b31b51b571b3,0x3332c1b38333832c,0x1b0c331b1131b31b,0x8b1b12b3991b9333,0x310e2b5e32b2b11b,0xe2b3993133a03df,0xf93170c13112e35b,0x113378b1167339d1,0x13339931332c3133,0x9910e2b1992e1631,0xb9b691916118b111,0x60626d82df9b0609,0xf7d9b0ca60e2b260,0x4906a7d5c7d6b23d,0xb7d6dd8bbba60649,0xf75f667c7c6aa7db,0x7d5c0cb5f0c5c614,0xb69f9b82f6944f96,0x3f66622f69b9bbbb,0x669965c7d67d7c60,0x669965c60c67c6bb,0xe969b8b9b68bbb9b,0xf39b9699b60e2b61,0xab8f82df1b0305b3,0x1b43999ab8db3db3,0x499941b32f3c03df,0xb5385589d1f99949,0x8919f2e939575731,0xf827f58a5f38321f,0xf4e91b31b35e95c0,0x52c36e944f6e9d1,0x2ca3553192df2c03,0x7b37b523a2c2c37d,0x7c2c60343430322c,0xf532e50c55c32c53,0x3509f557c52c3527,0x52e32c335332c32c,0x532c2c1e352c52c6,0x1e535537c55c7d7c,0x2b05051155e05353,0xe018b4e011011e01,0x118b000101010013,0x1d6f1e010105f2e0,0x6e108b1011011e0,0xe101010101010101,0x58b59b500550051,0x550055f9bd03df5,0x64f4e08b097f2e,0xf08b0e5f370df2cf,0x8b3e0a9f049f0091,0x2b52e06b6b00c6f,0xb57b07b05b52b51e,0x55a02b58b5552b55,0x4b045454b0a09b5,0x5550054e05054e,0x5005050b6f50055,0xb0005500552e029f,0x59b58b5550550061,0x550055009b53e05,0x5b52b5a0a02b5550,0x8b555355b57b07b0,0x454b0a06d555a035,0x54e05054e04b045,0x5050a6f500500550,0x50052e06d0500,0x59b1e5055003b3b,0x75005005506d52e,0xa31ba3aa320021b0,0x71b71104402b1b1b,0xb1b1b71b71b71b1b,0xb7c1b1b77f1b63b3,0xb6111e1b5c1bb9f1,0x4f0e1b37f0e1b3b1,0x78b1b18b1b11b1b5,0xb6a82df1b0701b9b,0xb1b5b1b7bbb7b1b5,0x1ba5c2b1ba1ba1b2,0x1b41b4b1ba1b367d,0x677c78b8b1b4b1b4,0xf1b75c73b771b1b7,0x50df1bf3f61b4e0d,0x61b1bf5f61b9b776,0x1b65c7d67d7c687f,0xe1b61b61b661b61b,0xb61b1b68b1b1b8b4,0x91e1b7d1b5c7dbb1,0x7f085f200298e49e,0x20daf2a60df6e405,0x94e49e904fe4c9f0,0x2e406cf0caf20024,0x99f02008f24a60df,0x4fe4]) (by decide +kernel)
def n41_d8_1 := decStates xRoots6 wBank 9 48 [0x3f03228bd00a28bf,0x417e024517a08451,0x4682f40c682f4026,0x1bcb437838b45780,0x1923c00192bc32,0x62f4fe3f898fe5f8,0x44ca72fed23f8614,0x262f402262fd4e3f,0x204c5f8244c57818,0x752898af01098bd0,0x15e581315e1e1317,0x7b2f40e262dc0626,0x203e5e8043e5e860,0x50407cbd0487cad1,0x17a2f0f97a160f97,0x182fc061f2b43c1f,0x18305e804305d804,0x704060bb04860af0,0x17aa80c17e4b0c17,0x182fc2c182fc0418,0xc30578bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_1 : LevelN true n41_T 8 n41_d8_1 := n41_g8 (decHints n41_P 3460 [0x4b14b4144b14b414,0xe101110111010101,0x110012010101e0f3,0xb144414b41141122,0x11011101191594b4,0xb002007b23e10101,0x202016b201320007,0x20852dbdb0202020,0x22021e01e22e085,0x20020011008008,0x1221211280081e02,0x2828082002e28318,0x4b04b4344b04b434,0x5f8f6e0300033e0,0x4b40040020021105,0x11093594b4b04443,0x25b2fb227e0355e0,0x7e232228b2225b2e,0x31e282228222abab,0x20221e82fb6e2011,0x101011be21e804fe,0x1231511b6e131017,0x14b4114112211fc0,0x11911b94b4b1444,0x1e136e16b1011311,0x327b05b25b37b2,0x2326b2020016b302,0x21e0583268323320,0x383023202306b01e,0xb20200206b113380,0x3201211285083026,0x6226b22328318031,0x1b2df1e28286826b,0xb27b25b2982df222,0x82228be2fb225b27,0x21e8fb6e231131e2,0xde21e82fb07fe232,0xe44bebee42b2df44,0x8b112f0df7274d21,0x8b16b13f0df71e47,0x4d218b21b771b6b7,0xb15f0df8b223e48b,0xd20f0df8b6b4d226,0xb11b2e48b1e41b24,0xb8b191b3e48b4411,0xfe43b2df449154f1,0xb6b1f0df26b6b201,0x26ba7f21e91e46b8,0xe91e41e93e4acf6b,0xb203fe47b2df5e41,0x6b6f0df6b94f26b6,0xb26b301df21e91e4,0x1e91e41e93e45af6,0xbeb09fe48b2df5e4,0xbfaf6bb7f21c1c24,0xb96b999444a4f446,0x9bbb6bbb36f0b999,0xf1c21c401df26b0b,0x99296b9993e4cf0d,0x91e46b0b226bbb22,0x601df0b999b99b99,0x49f0df0b9bbb9bbb,0x49b2df2e4944994e,0x1df26b6b2eb01fe,0x4801df446be9f6b0,0x1df26b9b6bc7f44,0x26b23e484f6b26b5,0xdf9b9b701df1e46b,0xe02cc07307944af0,0x470d7f07001cf271,0x71e011577500044,0xa01df001f9f15e01,0x72e070010010701b,0xb17b7b8b05b1cc8b,0xc8b10015b5b8b9c7,0x4b8b141448b14b18,0x2b1b8b19b1b2b14b,0x56f10100101171e0,0x8b9c0701b901df01,0x11018c08c018b011,0x11b11b5e109c01b0,0x310108c1b18c3b3e,0x2d30ac3331e05b33,0x13330300110c31df,0xbd31001011df1000,0x5133613301313101,0xbf101001068f1133,0x1031310106063012,0x106612d63e13131e,0x5b07b07b05b1e010,0x4b040404b1e0300,0x307fe02b000502b,0x78b07be01e308fe,0x47006f070020028c,0x5e076e0577500044,0x74e07073000111df,0x7b07b05b38c332e0,0x4334b0cc330005b3,0x33632b34b4b30434,0x11df4e03031e02b3,0x30303307073002,0x33003032e0302c,0x670cc62e01e3033,0xa1a330a0a8b10303,0xdf14e0101031e011,0x20707051d001691,0xd7f07a001cf271e,0x7577500044470aa0,0xe0778f1e01001000,0xb00031e07b2e07b8,0x50fc2e0302df7e08,0x1bfe0ac5e030f000,0x36e04e4be05775,0xf00093e0901df0,0xf9e040045e044490,0x6af2e04040044078,0x540041e041e041e0,0xa0a330004004577,0xe0700033e0a0a8b7,0x707053000162df5,0xaa0006f07a002002,0x700577500044470,0xe0700611df00cc2e,0xb21cf71cf05b1e27,0xcc2f0308b78b0375,0x4d2df2811df2fb0a,0x2df087fbfbbcf022,0x70727028020f7cc,0x246f202ac2c2f022,0xc2ac221e07076af0,0x2202ac72729c3e2a,0xac72acac2e21e70,0x1df00036e0444202,0x1f000cb01e42e0a0,0x5e01e40400447e01,0x45e041e041e0bcf,0x4040457751e040,0x5531138558113e04,0x772b772b63799973,0x715510708b170106,0x1cf720c0c7707077,0x7a70c55575707020,0xe0224447740403ba,0xf9f000111df0221,0x1f000904b4044040,0xe404441e02002905,0xe40020811df22e05,0x1fe41e75e402027,0x1df0ab2db0db0ab2,0x4044040056f00021,0x20029090f00090eb,0x1e404441e0611df0,0x7e4002046f21e040,0xaade457755e40202,0x3e040405baaa5e0a,0x2f4e04040aaa6e05,0x1e50447e0446e0c,0x2327b3334043e044,0x23228bfac322d1e3,0xf13388f133323232,0x311e231ac3122226,0x11df113381336183,0x3328af232acac23d,0x13122123231221e6,0x12323662ac62e213,0xd5b37b1dfbbf005b,0xf00101ad32e015ba,0x109dad07a1df6a1d,0x13330303ad01ad,0x1df101a18c18c1a1,0xc81eb05bf1414442,0x1338652f17cf9,0x21df010af1010013,0x2e18c18c1109c062,0x108c618c8c3e1313,0xe034e05b0005b010,0x404000a2e0a0304f,0xe033e08000608000,0xdc00dcde01e304f,0x632df0dc0dcdc1e,0x30ab440dc0dcfcdc,0xdf03cb0cb0400430,0x4079f0cb40040221,0xb4ebeb4cb36343eb,0x333e05b3005b3ebc,0x2c30e62df300300,0x1e0ad33030330030,0xaa3033c21dfcc33a,0x383eb03043443300,0xf7f5e03330083336,0x30033cc300606300,0x30660cc62e01e303,0xb00011c60df2e030,0x43df0005b1015b05,0x13e0135e01011e00,0xe10ad13e01010100,0x101a10101a113135,0x9f00014c80001414,0x10001002e181a9f2,0x882e0804c8080810,0xe05b8005b2e80880,0xe02e800808008088,0x6bf2e03086680882,0xa000a00800080880,0x4c0480048001e800,0x87c6663816868680,0x8015b65b2e868868,0xc13113843df6065b,0x68638b21df8310c0,0x82e10652f1016686,0x6818812e83383818,0xe861a1dd1a1681dd,0x6eab333480148011,0xf7eabdbababa33df,0xf084dc2e400af0f7,0x8c0fb21df85e48f6,0x11ad311013011de4,0xc0123113136e19d0,0x44411a11a1132112,0x3311013136161311,0x8b2e17af1011e2f1,0x13001e13133e1,0x9d068f001d11df31,0x33313131e18b8b11,0x11a198f31631df01,0xf17bf11431df11a1,0xf1010011e061331d,0x93f06f21df01531d,0x303011018c08c010,0x10108c618c8c2e10,0x15b5b335b17b7b30,0x1de1df10001337b,0x13301313101bd310,0x2d3013331e051336,0x3001103130c31df,0xf10100107af11333,0x3131010606301aa,0x6612d63e13131e1,0xe0334b01e34b0101,0xdcdc33022df31,0x93eb33444dc3fc03,0x30332e0444933363,0x331e030303403043,0x60640040f21df30,0x3034302c04303033,0x4eb641e343433440,0x303a000a3a3366,0xc333d4f030001e30,0xa030038c3e30330c,0xe02e303330a30333,0x2c000606300e7f7,0x660cc63e03032e03,0x3130113310113030,0x136e1011df01126f,0xaa132112c0123113,0x144411a11aa8c111,0x16632e1313616131,0x8f018c111001308e,0x101013136e100118,0x22c0113210602e13,0x441a11aa8c111aa1,0x1338e139f6116611,0xb32d72df133ab2df,0x25b27b7b337b15b5,0x3fb11e2fb1ac3122,0xf113323328133618,0xa31df232acac23e2,0xbfac3223331e6332,0x231223232e232328,0xac62e21313122123,0xdf0110102323662,0x133e18c2e10011c6,0x1312110110111013,0x11a1e18c1e12c102,0x11c6f6116611441a,0x70081e04c861e01,0xe013032b662b0990,0x61e062e0013df012,0x130300700202000,0x640400a0a009af01,0x72df10001211df30,0x2bf0db1abab8af2f,0x6e428f1e4ab2dbdb,0x29132f3423df193,0xe40531df11e7f320,0x1a31df2004f06432,0xf44402027e4aaf02,0xde413136e428]) (by decide +kernel)
def n41_d8_2 := decStates xRoots6 wBank 9 48 [0x4a4fadc7f07060b7,0x40949f030949d008,0x2081293e091291e2,0x23c2c2527c042527,0x7aa21fd423f80c4a,0x12fc0c012e40c012,0x25f0a0025d8a00,0x4004bf04804af14,0x7a020097a080097c,0x12fc6e012bc34012,0x25f81c025f82c0,0x14804bf01804bf16,0x4bf18804bf008fe,0x30097e000097e2f0,0x458012bc000127d5,0x5d858025d80c0257,0x4bd20004bd07004,0x7218fe072197e270,0x17c7f0195caf2b8f,0x285f8507f1797cbf,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_2 : LevelN true n41_T 8 n41_d8_2 := n41_g8 (decHints n41_P 3981 [0x15b3ea1331331313,0x738b113e31313144,0xb771b33428f43711,0x4432c3111e311331,0x3113131441aaa2e3,0x434311b11b18b44,0x7b15b5b00a10001a,0x8b101a15b17b7b00,0x4b141414b1001a1,0xb155f9b00012b2b0,0x1001000100113e02,0x10011f31df4e010,0x118b112e011011e,0x110101110c151e1,0x58d1b2b110100010,0x115500550058d12b,0x166701108c8d8c1b,0x441df6013d0baf02,0xa18c18c1a10014c2,0x1df14144641df101,0x160001671e0eb054,0x666f01741df10100,0x138feaf001019bf,0xc18c11011018c08c,0x6565500505506e18,0xc4c62e05502d3d2d,0x41df62e02d02d00a,0xb41df4e038feaf0a,0x3e0660062d018f00,0xe51e054e02b0502b,0xa060022e026e0501,0xe069e0404000a2e0,0x590909cb908fe068,0x4eb5deb6969cb909,0x61e040046062e044,0xc41dfcb4004066f0,0x44eb0eb0418f0cb0,0x5672b5672b546eb,0xcc66757550056506,0x261e0278c670550,0x446600a067cc6a1e,0x5e06763e0eb06047,0x60070066600d41df,0xc73e0607c00a41df,0x4c84c82e0670066c,0x28ac4cac68682882,0xbfe41df624c4c282,0xf41df2cb2acac269,0xc222d4c6c41dfcb2,0xb22cb26ac3e2ac2a,0xb02b051155e01e2c,0x50203df0502b1012,0x10013e0164e01100,0x11e41df0001010,0x13d00021014c020,0x1a6e108c1011011e,0x1e101414101a1010,0x41df20024e4949e9,0xf24eb2e40741df0d,0x4fe4b41df020f41d,0xb05b0a02b02b0a00,0xe08b000305b07b07,0xe0aa004b040404b3,0x151df09fe0a06d1,0x1df9b4e0577508fe,0x72df10601665e025,0x7b7b667b15b5b66b,0xb61a12b12b1a15b1,0x1aa664b141414b18,0xb3b16112e6a13666,0x6115e61351df1613,0x112e61161667c616,0x63e1661661e16116,0xd1611e61451df6dd,0x1333112df9d8b4,0x101018b1af1df101,0x8b16b1402df6b8b,0x558b1ff1df1b51fc,0xba1df018bad31e0,0x31af35050011019d,0x8f10100130001c8f,0x18b1010505abf015,0x3016b16b101017af,0x48f2e15113f38b15,0x9d1010eaf51c51df,0xd4fc8f1af9d561df,0x61df6b008bf51df0,0x58b061df54af06b3,0x53e09d01b1df3e0,0x851df00461df3e05,0x50b8f161df3e0505,0x3542df07505038f,0x51e06b074e03033e,0x110100132e0111e,0x1001010332e05050,0x3005053001ccf100,0x1df0005353ce0cbf,0x1df3e030642df067,0xfe01e50006b3e076,0x12c01742df38b333,0x1b13118b3e100133,0x11010013331e051,0x302c013011333030,0x13135e1030301101,0xd1010651861df63e,0x1e3f42df1d771df1,0xdf300fc0071df0dc,0xc61df41e0dcdcb61,0x79540901df7f22df,0xf1d09583f7132df,0x305052e03032e0e,0xf00bf0031e033300,0xa61df3605065078,0xdf00851dfabf0030,0x7003030221df0171,0x53730f21df3f61df,0x66f50e61dfd61df0,0x52df1e033302c073,0x53033262df37007b,0x134bf10003003577,0x353731d031ebf130,0x31716f13308b101e,0x31b771b3331e8f17,0x3774f3732c1af300,0x38b13312c315b31d,0xe31b11b13118b3e1,0x31315e3131313314,0x31131332c31c8f33,0xe13132e1318b112e,0x333131361b1d2f63,0x8b8b13e2dfad8b9c,0xfb1218b15c2df121,0xfb8b1215d2df28b1,0x1b8b1dc2df1b81fb,0x3cbf38b133379c38,0x1381df1317081df1,0xbad31b771ba61df3,0x31ad3ca1df4d19d8,0xe2f18b111b363311,0x81dfdbf3e13132e1,0x9c33313139bf1b12,0xdf1218b8b17bad8b,0xdf28b131218b10e2,0x81fd2df38b1212e2,0x9c381b8b11e2df1b,0xf13761df38b13337,0x1df31781df1317b4,0x318b18b31b771bb6,0xd3da1df4d19d8bad,0x18b111b36331131a,0x81df3e13132e198f,0x13441df1b1681df5,0x301fc08b03133313,0x1d8b1001fd2df38b,0xb1018b1af2df1014,0xe0cb58b1bf2df1bc,0xd01e0f1030001331,0x1018b3050510011,0xa1df0101104af8b0,0x18b3e1030315bf0a,0xf110102e131317bf,0x541df51b81dfa81d,0x11733df011b52df1,0x8b118b1e10e2df3b,0xf111e03df111a111,0x7110113b10c1af2d,0xdf1011c61df11301,0x11ad139d10111f51,0x8f1e18c1102e18b1,0x51291df4e1f91dfa,0x70df2b4f1e02016f,0xcc0981dfa00a000,0xe016f1e50004446b,0x81df0bf1e0111011,0xbf500012e0139e00,0x12310505011000f,0x1d1141141122116b,0x911b94b111d11441,0x1101171d1171011,0x101131d119c116b1,0x111b1511b11b04fe,0x411abab10edb1ab0,0xb14414414b4b1411,0x10101191593114b4,0x101101011101d101,0x1101004fe1011001,0x1201157f5118d5,0x44414ba11a112211,0x114414410114b4b1,0x110011011911b90,0x1bae101101101011,0x133310101e11a1df,0xb8b37b17b7b8b05b,0xa18b18c1a10015b5,0xb4b1d141448b14b1,0xe02b58b18d1b2b14,0xf10100130001331,0x1018b305051d01e,0x1101ad09d019d8b0,0x32e18c18b1103030,0x108c518c8c3e131,0xb5833df51b1b71b1,0xf1b0c1b551e2df61,0x1bd13df1b1b5e50d,0xb1b18b51bf2df51b,0xb71b1b551b2b5558,0x1df1b551b0301b71,0xf1b03039cea1df06,0xb391df131311331d,0x1110101b1291df11,0x9974e04c871e0807,0xe076072b552b0009,0x10010139e071e053,0xa1df266051010010,0xa004c2581df03d03,0xaa8c3bc23df3ba8f,0xb0a81df444791df0,0x19bbb391df2b2b1e,0xf8b0b12b2b8d9bbb,0x1df8bbb19bbb291d,0xf556006ef2df0bd8,0xf7095f08dd61df2a,0xf471df070d71dffc,0xc161df48f00dbfec,0x3030b50df08d8c8,0xb1313114f18d8c8c,0x10558d58c1511b1,0xffaf1011d091df01,0x2211501231116f0d,0xb4b144414b411411,0x41441cb112b152b4,0x11615511011cb114,0xe101131151011610,0x1ccd2f74f101e15a,0xdf0160f04a1df02,0xa100110f2681dfb5,0x8c1d23df8cf91df1,0x144891df101aa8c1,0xdf1bf1eb0b81df14,0x2dfe81df9b19b491,0xf0001d2f74f1e0ff,0xf108c10fbf01861d,0xdfc71dfe61df01d9,0xdf571df0a0f0f71,0x51df00101281dfb5,0x11018c08c01b8fc,0x8c110b50df0b50df,0x153f1881df2e18c1,0xd8c8c18c11a1df11,0x8b7e9f101191df08,0x3df6b8b9c21262df,0x12e2df28b9c6b193,0x18b1e03df1416b6b,0x13df1b914b1d1d14,0x8b79c79c791b8b1d,0xf17176b18b6b76b1,0xb9c1b771b1d1d1e0,0x361df8b6b4d16b18,0x1421df9cfa1df4d1,0x111b9c9c1b4d119c,0x1b11b2e1431df18b,0x1b1891df791df3e1,0xfe8f711b11b641df,0x1dbdb5a1df0ab1f8,0x1abab781df9cdb,0xf14156f1f03df141,0x91df2dfcf2dfc81d,0x1e095b1f1523df1b,0x1001ccf0001e8f7,0x1381df9c05051d1d,0xdf01461df58f0010,0x505011010af00b1,0x2e1531df12a1df11,0xf51d9f2af3e11b15,0xb016cf518cf5741d,0x15b01d18b0100108,0x14e051510116b3e,0xd0001015e0101010,0x10112e011011e019,0x1003e1001002e10,0xd18b01cc8b710100,0x1a1a8b118b1a18b4,0x18b118b11aa8b110,0x18b710011e01b11b,0xf012a1df108b0010,0x8c08c010701bf61d,0x109d8b001018b4d1,0x8b8c10670df01b01,0x18b18c1b18c8c2e1,0xc7101011b11b18b1,0x10015bad8b9c2c2,0x8b101018b1733df1,0xfc08b16b1933df6b,0xe0558b1833df1b51,0x1010012c00012c71,0x505071df015a1df,0xd019d8b001018b2c,0x50501101d21df09,0xb152e1631df18b11,0x514a1df3a1df3e11,0xa10010e2c1010baf,0xb7b9d021a18c18c1,0x33df29a1df4d7b17,0xdf14144fa1df101f,0x3dfea1df51fc0aa1,0x12c2c55a1f115,0x10b1df12e010012c,0xc18c110505171df0,0xd09d0018a1df2c18,0xe1adad012c152e19,0x50501108c518c8c2,0x1df1e020aa010100,0xdfa00a00070df2bb,0x10001e5044030cb1,0xdf9e0ab1df001110,0xeb1df55e01cb1,0x37a1a01d10505011,0xb4d7b17b7b8b05b1,0x8b18c1a10015b5b8,0xb2b14b141414b1a1,0x10171e02b58b19b1,0xf01db1df10100100,0xb001018b4d05053a,0x1018c08c018b1df8,0x2e18c18b11050501,0x8c518c8c3e11b15,0xb2334b14b01d1101,0x5b8b27b17b7b8b05,0x4e44b4a2e4a1e45b,0x20022b2e92b94b1d,0xb21e91d6e4001013,0x7e40c1df8b002018,0xe41e93e41d4e41e9,0x2f8f74b14b0e0f1b,0x2db1dbdb5c1df0ab,0xc1df9e4abab3c1df,0x400101720025e944,0x12c1df21e941d2e,0x7e41c1dffb1df002,0xe92e44c1df4e41e9,0x1372b12b01d1de41,0xb8b67b17b7b8b05b,0xb1113df1a10015b5,0x2b14b141414b1a18,0x171e02b58b18d1b,0x19c1df101001001,0x1018b605057c1df,0xac1df016c1df8b0,0x8b110505011016bf,0x18d1b8b152e19af1,0x108d518c1df8d3e,0x4c871e0802b2b01,0xe03072b552b0994e,0x4e017559e071e052,0x1078b10510100101,0x7b8b7c5b1772df70,0xb8b15b5b8b67b17b,0x414b1a12b12b1a18,0xa1aa8b1b2b14b141,0x17117677c72b8b1b,0xdf619d1df171750f,0xb6118b61b771bec1,0x6116150f650f7c18,0xe150f18b111b661b,0xe19b8b1b8b18b1b2,0xb11b50f1b150f0b3,0xd00b2872df000b11,0x2b2babb0b4c20b03,0xa1aa0b2b2b10440a,0xbbd1df3662b2b0ba,0x9b70b9b9b0b0bbc0,0xe0bbc1df3d1df0b7,0xe0b67c60b86f0cf0,0xb1619b0b9b9b0b11,0x11b11b1b9b0b68b0,0x10b1b1b730df1b0b,0xb1617d1df0b610b,0x119f0df]) (by decide +kernel)
def n41_d8_3 := decStates xRoots6 wBank 9 48 [0x2d14018bd000509f,0x3172080317a09031,0x6062f42c062f4100,0xc0c5e8380c5e81,0x3d14818bd5e818bd,0x317a1e0317a2f031,0x627556062f4000,0x591c5e80c0c5680,0x2f0f3b4bd07118bd,0x417a081417609141,0x6281fc1c282fc042,0x2bc002827c00282f,0x505f09c505e80c50,0x7a047f07204bf0b0,0x4af01024ad04024a,0x495e070495e1604,0x3c092bc5e092bc1c,0x6800124780012578,0x6d63fda87f13824a,0x3927c00392fc723f,0x20fa57800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_3 : LevelN true n41_T 8 n41_d8_3 := n41_g8 (decHints n41_P 3416 [0xd1df0102d1df1bf1,0xed1df0cf21972df1,0xf25d1df86f0160f0,0x12b12b1a1dd9b110,0x6d1df0b01414101a,0xf86f0cf0cf86f80f,0xf50f1dc1df110d1d,0xdf10b50f150fcd1d,0xb9b0bfc1df0b1ad1,0xcf114d1df86f0b9,0xf86f50f0cf1cc1df,0x6f0cf0b0b110b150,0xb2e150f150f110b8,0x9b73f9b9b16d1df0,0xf0b150f1dd1df11,0xb18d1df0b730df5,0x7b05b07b0af0df1,0xd4f301fe035e05b,0xfe033e05000501fe,0xfc00fc02fe01e304,0xfc0832df00fbdcdc,0x30fc30dbfc050500,0xf00e1df35052e0fc,0xf005052e0851dfab,0x2e1df05363031e1d,0x5b37b018f503e1df,0x1e3003005b37b0,0xb333033e030f62df,0x31e033bf1df32e08,0x33fc03033502df33,0x8f31af3300533363,0x5053006e1df5e0c,0x1e31e0338e1df300,0xdf62e05333633300,0x305b3030306505e1,0xdf00d4f00d4f005b,0x1af5053e0d4f0272,0xf30037e1df09dc8f,0x53634e1df03be1d,0x50e1df00ce1df3e,0x50ae1df9e1df3e05,0x8b3e05050a41df,0xe011011e013e2df0,0xe0101010013e0134,0x113135e19d08b13,0x1010101010101,0x2e10191f500013d5,0xe0ac3e0101000100,0x7b0007b2e0353df1,0xb2e03f1df0317fe0,0x7e01e51e08b1df08,0xe050005ae0a02df5,0xbd1bd02d01acbd37,0x31b0600110acacbd,0xf7100108b118e1df,0x1df10008b101ee1d,0x310701b1e1df01cf,0x113131e100101310,0xb12d1b12d2d2e133,0x1acf6b8b16b1fc08,0x105187f1b8b151b0,0xb0dbdb0eab1edb10,0x3edb7b0edb7b9ed,0x1e02000200200110,0x20121128008000fc,0x25f1df031016b26b,0x83180c1df08b1020,0x202020202020202,0x2085208002082002,0x2c9f508023d5085,0x302202306b01e22e,0x6b11338038fbfb3,0x202333026b202002,0x203121128508006b,0xb202e28318001013,0x83326826b6232026,0xe21e052386238282,0xb2027b0022021e01,0x20011008008007,0x80002021e020202,0x26b2011221211280,0x202020028318013,0x2b02df720df0020,0x86b208282800208,0xb0007bee04c3e052,0x301e5ce0502fe07,0x6c1df08b2e07f1df,0x616635353050dfe0,0x53533113163543df,0x175138b11634c666,0x1671e5631702df13,0x51335335e1058b10,0x1651002df62e1551,0x6101131361018b10,0xac4c61e03336101,0x2d02d0453df2d3d0,0x1c7b03d5003d53e0,0x9e1df63d1c7b03d,0x5005000161df48f,0x3d52e1df00802df0,0x1df1f1df004cf500,0x62d00030f1c000f,0x3f6002df63d50660,0xc1df368b1c363d50,0x2d0720df008bb,0xb5005553d52d5005,0xcfcdf1df006b5006,0xafcf0df6b1c006b1,0x2202506b01e24e05,0x5cb7b2527b080580,0x5025202002051153,0x1120052025cb8508,0x1326231831812212,0x26b2025826b52e25,0xe085525208508520,0x2d60f00ac10f10f3,0xf2e02d02d0553df,0xae1df5e1df60f06,0xa02df000b8fc51df,0x1df00902df002d00,0xd2d0001f02f1df3e,0x2df8f1df06b6b002,0x2df00cc1df45f10,0xf1df03d2d2d02d0b,0xeab1edb84f6b06be,0xdf8edb743dfdbdb0,0x61df58f0ce1df6e1,0x1df00505fcfc3e04,0x6f1df4f1df0aafcf,0x2df51c1dffb1df00,0xdf802df2e05a5f70,0x602df5b41df50902,0x8b0114e099f50,0x12c4e011011e015b,0xb13e0101010013e0,0x1010115155e19d08,0x3d50001010101010,0x1002e101d6f50001,0xc2c11bd2e0101000,0xbacbdbd1bd02d01a,0x2df71b07c001105,0xe02df7100108b11d,0x1f02df10008b101,0xc102c10701bc02df,0x111b11b1e1001012,0x2d1b12d3b2e12c2c,0xdf6b8b16b1fc08b1,0xb9f1b8b151b010f0,0x61661162e5101051,0x662e5115165943df,0x2df15175151175b6,0x58b101671e565101,0x15515161b5655e10,0x1018b1016519b62e,0x61b6101610115156,0x3ae04b040004b06,0xfe09000509042e04,0x1e300fe036e030d,0x38e0306fe05b35e,0x5b08b31dfe01e300,0xf0203335b37b07b3,0x2020fb020306c2d,0x3330383306380fb,0x12df3e03cbf33033,0x912df32e05053007,0x3003301e30330033,0x50612df62e01e303,0xacc3020021130306,0x1b0700440cc70a00,0x4e0331e033e01010,0x77506b073e031e03,0x5b07b07b05b1e05,0x40404b0a2e0a030,0x37e02b000502b04b,0x2de01e308fe03ce0,0x2b00440a00a60200,0x1e02b2b1e09b502b,0xbb2df0b1e09bbb,0x37356658e069e060,0x6b6b7e050553e07,0x2e0a0cc0022e023e,0xf0009b2e0404000a,0xfee0861df7e0cb2d,0x6812df608fe0612d,0xe06b2e055e0dc1df,0x8f00ab0db0db0ab1,0xb040404b042e040f,0xccf7e0900050904,0x30afe0712df005ae,0xa2e0a02c03fe0535,0x404000207b07b020,0xfe02c3e0500052e0,0x30dfe053535e0305,0x33e011010015b000,0x1011e0100111e011,0x6e13135e10312e01,0x10001003e100100,0xcc30aaa002002111,0x4404eb00cc70a00a,0x11e08b10101b0700,0xdf71e0770008b100,0x73e071e074e0d12,0x7b05b1e0577506b,0x300a0aa1e05b07b,0x400404b4b00a2e0a,0xe02b000502b04b04,0xe0c12df005ee08b7,0xf2df333be01e508f,0x32e03032e0f8f30d,0xdc31e0dc31d3330,0x3934033032df341e,0x53e03333e093336,0xe1df3003003305,0x12df3003030302c0,0x50e12df601e3033f,0x31edcdefbabfbfb6,0x2df6c3a61df622df,0x4f922dfcb6c6af72,0x2dfdcdcfcdcdccb2,0x36c3822df34edc93,0xb22dfa22dfcbcb36,0x404bbe0c41dfcb6c,0x2e05be0300fe04b0,0xfc4e0dc4e0622df,0x2e04053532e01d8e,0x902cf51e05d9004,0xb40400045e04443e,0x40400bfbe04b0444,0x1e0722df2e02e400,0xe03040049e041e04,0xdf50040001e53af2,0x4490500091e04532,0x4004eb30eb32e04,0xebeb4b0eb74beb4b,0xe07060882df782df,0x40f61df70f12df31,0x1df700122df7400,0x30822df30707009,0xdc34eb0eb041e1df,0xdf00dc300dcc22df,0xe4334340303fcc02,0xb74ebeb433373732,0xe97f3f7232df797e,0x494b90900099e01,0xdf02e900909be04b,0x5599e090097e0922,0x900097c1df2e0309,0x3999050004000400,0x393cb9636363363e,0x7533553664b3674b,0x3f70567955957573,0x5637c53633363058,0xdc305dc6dc393cb9,0xe9339397373fc605,0x2df746696332df63,0x62e0444333664723,0xebcb09eb40eb0460,0xebeb4beb4b0eb900,0xb2df5b2dfebeb4b0,0x5040d61df061e04,0xf0b0992f5005d954,0xfcb0000f3c00422d,0xb042e1df0cb0a22d,0x9c4fcb005d94eb0e,0xeb400dccb00dccb0,0x982f6332df65d946,0xf0b36232df3c365d,0x95d9eb944944ec1d,0xb04eb0eb2e03e499,0x2dfeb0ebeb0eb40e,0xe61df0e12df1e06b,0x22dfeb40532df040,0xf0b22dfc4f061f05,0x4eb0eb043e1df0c4,0xdf4ebeb40c4f0c4f,0xfc1df81f432dfd22,0xfc0fc0db445debeb,0x2c5052e0fc40fc04,0x51e040040171df0,0x732dffc42ceb405,0xdcdc052c7c5fcfc0,0x4440505eb54ebeb4,0xb0005b27b07b05b2,0x4b04a2e4a4304b04,0x22b2e92b94b3e44b,0x21e909e4031e0200,0x402e41e97e400203,0x7b05b1e0be41e91e,0x302b02b0005b07b0,0x4b040404b0a2e0a0,0xe065e02b000502b0,0xfe01e508fe06005c,0x5b07b07b05b00,0xa02b02b0a030008b,0x4b04400404b4b00,0xf5e02b00a0aa002b,0xe32df00501fe0ec,0xf02002de01e508fe,0x2b2b02baa060003d,0x2b2b004404eb00a,0xcd0b02b2b0aa0aa,0xe09b56e0500471df,0x9b58e0f32df9b0b3,0x553e00b9b9b0b59b,0x2e023e06b0b7e050,0x72df000103df0002,0xa02b2b002b0aa00a,0xcd1e0440040eb000,0x142df2e0571df5e0,0x8fe0042df09bde0,0xb2e055e00b9b9b0b,0x33e030f8f0043336,0xe0331d333032e030,0x33b42df32e0331,0x3333e0cb3336333,0xdf3003003305053e,0x3003030302c004e1,0x2df601e3033a42df,0x65094]) (by decide +kernel)
def n41_d8_4 := decStates xRoots6 wBank 9 48 [0x3f0b020bf01020bd,0x417e070417e17041,0x2082fc06082fc1c0,0x2fc5e082fc103f8a,0x1057800104f80010,0x3020bb01820af288,0x4270417a0e041761,0x1d17e4b1fc2c082f,0x307f770fe3a1fc1c,0x6051fd0a3f8747fb,0x1fc000527c00052f,0x8bd540feef1fd52,0x60117a070117a160,0x57a022f406022f41,0x5e8bc045e8a4045e,0x8bd00008bd0f008,0x30115a000113aab0,0x41c3b2f42cea2f40,0x562feda3f879e45e,0xac3f81c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_4 : LevelN true n41_T 8 n41_d8_4 := n41_g8 (decHints n41_P 3889 [0x5b37b37b35b38b33,0xb323337c2df321e3,0xbfb33236d2df233f,0x52df4e383336383f,0x33f0f7552df72e38,0x4f3331e7333752df,0x952dfae3072df33d,0x1e3676652df67ce3,0x1001542df033e011,0x2e0535300016b130,0x2df10010012e08b1,0x52df300505300147,0x6e03002c1e034e08,0x97f500656e05353,0xe3030030034bf300,0x33213df330a0001,0x77703306363b42df,0x1df30033c52df070,0xe3cc30301e32c37e,0x2df6cc331e0cccc2,0x16f566503306686,0x842dfa00a002002,0x1e50004446b08c,0x2df00572df6e016f,0xdf500073e039e055,0x20021105053e0962,0x344431e0a33ba00,0x708b17101b373eb,0xf3030952df333707,0x32c70301e32c8e1d,0x3373730331e03330,0x501f0df3733037cc,0x400abdbdbab11577,0xb04434434b4b0400,0xe011093591d034b4,0x3033ee03500035,0x85f500650505ae03,0x34ba00a002002110,0x434430004b4b0444,0x34e011093690004,0x2e0a62df65e033ae,0x7b07b05b31d33506,0xb0a033cc3a1e05b3,0x2b34b4b304344334,0x5e03333e02b33363,0x300330505300f8f,0x32e0302c00d4f30,0x1e30330033cc3003,0x8073030650cc62e0,0x52b00099974e0800,0x2df2e07008d072b5,0x39e071e0500067,0xa0020028c6057e07,0x4460aa66e23df3b6,0x669b662b2b6eb064,0x39bbb63632b2b69b,0x550660152df0b636,0x7070c1f066662df,0x60667c9e1df6006,0x6673732e6cc0303,0x636060605565605,0xcd2f74f0094fb7f6,0xdfcca1e0261e0268,0xcc0cc6f23dfcc862,0xf04644362df600aa,0x2df352df6eb0942d,0x52df052df9b69be5,0xd2f74f372df3e02,0x2df00cc00962df1e,0xf0452dfe12df0076,0xdf00600652df6070,0xcc0cc00ae1df5e1,0xcc6cccc006062e,0xd1df6f52df6066,0xdf06660cc0a62df0,0xf33001df6b06bd52,0x3df341e322e323eb,0x363934b333433321,0xb76b72e36b2e3933,0xf5e31e7333f8f336,0xc62dfae32c33be1d,0x1e3676362df67ce3,0xdb0db0ab3e0fe8f7,0x13dfc52df41e0ab3,0xdfc42df40211df33,0x793f42dfe42dfd42,0xdf3e095b3f3623df,0x572df1e0e8f7472,0x672df053300611df,0x300752df30d3f5,0x72df00ce1df6e1df,0xdf7003032e0f7f01,0x537370030e7f3d62,0xf50762df662df2e0,0xcaf50462df5d41d,0x42df0442df3e08b0,0xfe053530006b3e06,0x38b8b71afe0d4f0b,0xdf31e0a03cca0300,0xe07373a42df03c62,0xf00d62df1e070075,0xcc0cc000707f12d,0xd02df00300a52df3,0x2e033303031e0d4f,0xb7b62df0cc70cccc,0x2c70601e702f0df6,0x2c3cc2ca1e09d2c,0xc30022c7b07b023a,0x7c653fc02c043442,0xdf9e00e2c00552c3,0xcc2c005052c00172,0x2cd4f030003302c3,0x7c2e033053630330,0x5005051e07c50cc,0x42df8b3300030035,0x114e30131013317,0x1302c012c011303,0x135e18b310303011,0xdf63e18b51656e13,0x5b13331010651372,0xdf37b17b7b082df0,0xa11d101a15b5b512,0xdf14b1a18b18c1a1,0xb4b342df14144e72,0x1e02b79b19b72b14,0x1018c08c01301133,0x7067022df01f72df,0xde1df011d72df360,0x303011018c08c01,0xc718c8c3e13135e1,0xacc3720021110108,0x44471e0a33ba0aa0,0x8b17171b771beb07,0xc3e708b178b1073b,0xf7070282df79cccc,0x7cc7cc000707e02d,0x3f0df6b77382df07,0xb07b05b78b8b2e70,0xca000a0a7375b9c7,0x82df6b4b0a037ccc,0x74b4b242df047444,0x71e02b79b79b72b,0xcc0cc0008b78b,0xdf07122df00582df,0x182df9c03cf7682,0xe0cc0cc00ee1df07,0x6b700cc7009c072,0xb0cc70cccc2e01e7,0x27b07b05b2444706,0x4a44b31d7004b05b,0x94b4b1d4e44b4a2e,0x332200222b2e92b,0x82df23e91dae4307,0x95e41e97e46b0209,0xb27b07b05b2ee41e,0x2e4a4004b04b3335,0x92b94b4b34e44b4a,0xe403330320022b2e,0xe97e43020321e938,0x55b1e3be41e95e41,0x2df37b57b7b092df,0x31d1b052b35b5b41,0xb513dfc82dfa1b2b,0x82df1b4b3aed3bf1,0x4b4bd32df341b44e,0x532b58b1b8d1b2b5,0xd575ed7331b53335,0x222df35f82df533e,0xf358d58d55322df3,0xdf53fe1df333b82d,0x5352e35821df3192,0x1b3531b2e31b31b3,0x8d5edd82df8d531b,0xb57b55b78b675353,0xa7052b52b7375b67,0x4664b5a667613df6,0x37672b54b4b65474,0x57575676571e52b5,0x565655655392df55,0x66e5667c56657566,0x6655677655675767,0xb71e5656292df655,0x7b7b3a2df05b76d9,0x375b5b212df9c7b0,0x50df0ba0378b78b7,0xb4b0a502b52b2ba,0xbb32df04744c92df,0xb00a0aacd72b54b4,0x71df75a2df071e02,0xdf0050cd0cd5000d,0x59b005422df00e92,0xdf070492df9c009b,0x52e0cd0cd000f1,0xdf50bc700cd70005,0xcd0b2e0569f77a50,0xb2bb0b500500cd50,0x603df64c20b03d00,0xb0aa50e2b0ba60b,0xb2b2b0beb00b444,0x2df0002b2b0aa0aa,0x50b8a2df0b5fcf6a,0xb0b9b9b0b00b0bbc,0x2df09b0b79b0b009,0xc0fd00e0b1f1df59,0x70b0b9b9b0b09c09,0xdf50b0500b0b79b,0x2df0b00b00b055a5,0x9b0036f0b0b00ba9,0xf04a2df020b6d9b,0xb10f2312dffd006,0xb703df892df352df,0xa0b12dfa12df1bf0,0x2b0b2b2b0a2df0b,0xb44d92df0b00aacd,0xdf4e0eb0c32df040,0xdfc71df7a2df0452,0x2dfcd1a2df000f71,0xf92df00cd0cd09a,0xfd000e9b00522df0,0x2f1df0fd0692df,0xfd000b2e0cd0cd,0xdf0b0bcbc00cdcd0,0xdf000b33f9b9b792,0xa50dfcd0b0cd02a2,0xb992dfb92df00,0xdf00fe035e0c7f0b,0xb07b05b0053e0a32,0x2b01d0002b05b07,0x4b040404b0a2e0a,0xdf02b0f1f51e02b0,0x4be0535308fe00b2,0xbe41e03022002244,0x5b27b07b05b23e90,0x2e4a44b01d0004b0,0x92b94b4b03e44b4a,0xe400201b2df22b2e,0xe0de41e906e41e97,0x101011e010001136,0x7b15b5b3e05000,0xd0101aa015b17b7b,0x414b1a10101a1a11,0x500012b2b004b141,0x11ab2df02b123f,0x135e12e011011e01,0x7031010001003e13,0x330308b13852df30,0x2df012c2df101001,0xbc60df4d1e050562,0xf3243df4d1112df8,0x8b1536301101c60d,0xf18b12113135e18b,0xfb12121fb121f31d,0xfb6f8b58b14c88b5,0xc2df0c2df2e181e5,0xdf021010e41df511,0x81df0552df2070,0x2df202e2c2f02ac2,0x21e0505722df028c,0x70df05b22ac2ac2,0x23b2e2070df3b5b2,0x8b03db2df2acac25,0xc502208bab1df30,0xacac2e2c2fac050c,0xac5ac2dd2dfcd2df,0xc2df085fb01e2fb0,0x274d2202080a6f5e,0x27ac238b11952df3,0x2df78b18b1182df7,0x822df329c2df23c1,0x2ac22bdbd31b771b,0xe22d2d570df4d2ac,0x2212e2312321b262,0x2acac2e233113131,0x8b222fbfb8b1ac1b,0xf1b8b181bfb1a7f2,0x1131eab232381f5,0xfb2fb2fb1e2fb2e2,0xb2ababdbabab1e82,0x23eab5b0eab5b9ea,0x8b2e232fb2e2fb2e,0x2fb222fb08fe21e8,0x33e2daf81e24c81e,0xe832e232fb6e2311,0xe2fb6e2fcae23221,0x222808fe21e82fb3,0x6c2fb6e201133e28,0x5b8e20221e86c2e2,0xe86c2e23ce25b222,0x2289e2ed2df8ae21,0xf83e070787082282,0x584c8922df088d2d,0x43df4c80002e8e1f,0x5b84c05b6e804c8b,0x78778088006704c7,0x4c808808b7308b03,0xc2df0204c80fc2df,0x8fb01e8151df020e,0x8768e1f4c528fb02,0x9d2df83170c13113,0x78b18b1678778638,0xe8168c43df686636,0x38381882e13d6665,0x10d2df6818812e83,0xb11e861218b12168,0x4c4c233328fb128f,0xdfac26dbf0c2df62,0xad2df2cbac2accd2,0x2df4c4c8a22dfcb2,0xf592df4c867f4cfc,0x20f3bec2df3b492d,0x22d4c6e32dff32df,0xc8224c84e2ac2ac2,0x24c4c5b24c4c5b24,0xdf64c8cb22cb26ac,0x8b3b364c822f60d2,0x22828228b3d1df36,0x26c1e84c8ac82282,0xbac2dffbcb226c82,0xdf401df22fbcb22f,0x8fb6e231134e2301,0xce2522cb2e2cb21e,0x2321e87e25b2225b,0xfb5e2fb02fe2cb2e,0xdf652df210f10f22,0xac2612df281df1c2,0x2df26cac2acdd2df,0xf692dfb22df6c2bd,0xf10f042df40f1d2d,0xf3e2ac2ac222d10,0xc226c2acac210f21,0xdf15f2d2dffb2df6,0xac2ac2ed2df224d1,0xf26c2bc2df6c4cac,0x2df752df1eab501d,0x2df2712df381df2c,0x8d2df80efb246f8c,0xdfababdbabab865f,0x1df9c2df28eabe43,0x82c1df22eb2df2a3,0xd2df2e2821f9d2df,0xdf8f41df82bd2dfa,0xe0133e0208f827d2,0x118b4e0101010013,0x2e011011e017b2e0,0x1012113135e108b1,0x4c80001212101210,0x1002e18105f50001,0x52df3274d2101000,0x82df727ac238b11a,0xf23d12df78b18b12,0xb771bc22df325e2d,0xac2ac22bd321ac21,0x321b262e27b0ebd2,0x31131312212e2312,0x8b1ac1b2acac2e23,0xf0df28b2224e2df3,0x8177f1b8b181b315,0x70c1311387682323,0x787786386e2df831,0x8638168678b18b16,0xb6665e8168053df6,0x12e8338381882e17,0x18b1216819b68188,0x33283128311e8612,0x5b05fe0a000a2e03,0x2fe0307b05b07b0,0xb040404b0a2e0a03,0xe37e02b000602b04,0xdf02027e0a0ace01,0xcb1dfa00a9e0db2,0xb1df5e01e504408b,0x5053e08e2df5000c,0x3003a01d3a0332e0,0x305053007e2df5e0,0x300337b05b37b05b,0xe0302c003f1df300,0xa033cc3a2e03032,0x33632b34b043434b,0xe30330033cc302b3,0x3030650cc62e01]) (by decide +kernel)
def n41_d8_5 := decStates xRoots6 wBank 9 48 [0x6662bccc3fdb87f,0x73817e701fde63f8,0x13e000697e0d1fc5,0x7fb78febc1fc000d,0x78587f0b5c49fb80,0xaf000589f00058b,0x3f9107f440fe030b,0x397e171fde03f82c,0x4692bc06072bc3c0,0xc1c578bc1c5f83,0x1e478001e57dc87f,0x11fdea3fbc47f000,0x5d07f7b0ff731fc6,0x2f27c463faa87f,0x7aa8004f8003c4f8,0x4b03799c6f118009,0x33f11e511bc5837,0x31bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_5 : LevelN true n41_T 8 n41_d8_5 := n41_g8 (decHints n41_P 3824 [0x11e04b1014b02002,0x7b15b21e906e4001,0x97e40021327b05b2,0x2e44b4a2e4a1e41e,0x1e97e42b2e92b94b,0x1d14b1332002be4,0x21e936e40010134b,0x201327b05b27b15b,0xe41e97e45f1df300,0x94b34e44b4a2e4a1,0xe41e93ae42b2e92b,0xe0f14b1f8f32002d,0xe9432e40010134b0,0xdf2db0ab2db1ab21,0x1df4f1df00201eb2,0x4c1df9e41e97e46f,0x41e94c1df9e45e94,0x32b3032b2e300fe,0xe53335331e5351e3,0x5e37b35b37b35b31,0x3a333a13df3ace35,0x3532b34b343434b,0xe2df554e357e32b3,0x32b0331e01e35559,0xe2df5e030032b01d,0x5b3072f5065300b,0x300300337b05b37b,0x32e0302c007f1df,0xa033b13df3a2e03,0x33632b34b043434b,0x330033ce2df302b3,0xae2df62e03336330,0x2e02b02b03030650,0xb099ee0708081e05,0x3e055008b072b552,0xdf304e372f057e07,0x80f80f0b1e3033b1,0xf1e63331f2df330b,0x37b35b37b35b3659,0xa32b32b3ace32c5e,0xa332b34b343434b3,0x67e380f332b33a3a,0x61e366680f665e3,0x6bc0b3f2df04b1df,0x20b9b9b0b69b9b6,0xa6663632e60b6602,0xa62b2b60440a2b2b,0xb8b0b62b2b6aa6a,0x39b0b669b669b1e6,0x6363636e60b2e636,0x67c7c60b6601df0b,0xb1df0de2df352df6,0xdfee2df6065b1df2,0xf4f2df80f0b6881,0xbc2f2dfbc680f0b8,0xb9b792df0bd22df6,0xf6062606260b12f9,0xf7c68f1df666fb2d,0xb67c2e60b80f680,0xb2b62b0ba67d9b6,0x6d1df0b06464606a,0xb80f680f80f650f,0xb9b69b0f2df9b1e6,0xb5f2df0b66d1df0,0xb60bfe2df2e680f,0x12b555113e5701df,0xe515151551052b10,0x7b15b55b555118b4,0x1df55517b57b55b1,0x5e158b12e5115192,0xdf151a1158b55155,0x54b141414b1a1e31,0xe12b1f1f555012b5,0x215155519f2df52,0x4b1014b000110020,0x218b21e906e400,0x7b05b27b15b05b2,0xa41e9ae41e97e47b,0x92b94b2e44b4a2e4,0xa000113e0be42b2e,0xe01010100100a101,0x7b15b05b000118b4,0x1011e017b07b05b1,0x2e10101108b12e01,0xb1a10101a111b11b,0x12b2b004b141414,0x1002e12b1e6f9b00,0x17e0163e0101000,0x4e0118b000101010,0xe013d00081014c08,0xe108b11515011011,0x11011e01f1f0505,0x191910101010101,0x10013e0133e01e1,0x5b000118b4e0101,0x17b07b05b17b15b,0x5e101d12e011011e,0x14b1a10101a11313,0x12b2b004b1414,0x1002e12b1f1f5,0x2df6a2dfae060101,0x4c0200c2df2e05a,0x75f1508c7e03d002,0x2b00440a00a13131,0xb02b2b19b500012b,0x19bbb0001403df0,0x1010505501011e,0x2df3e0116b6b1010,0x10100100013e0137,0x1c2df2e07a2df000,0x210110f0200011,0x12e011011e0160f0,0x143f1ee2df5e108c,0x1414101a10101a1,0x1303df503df00,0x5001010110155f9b,0x1472df3e06b10100,0x12c2df5e010013e0,0xab1db1ab0ab0001,0x2e011011e01db0db,0x515011102e10e0f1,0x41414b1410101411,0x164f5000199004b1,0xe010011e01002e19,0xa02b505005005051,0x5005500500a02b5,0xd050050503c2df50,0xe07b05b57b05b506,0x53503b3b00050051,0xa2f1e505508b5355,0x23df56d52e056d55,0x4b045454b05550a,0x3500500aa1e5000a,0x5c73b731b1b3372c,0x73bf1b01bc72df7,0xe22df31bc03df1b3,0x1b5b0df77650df1b,0xc39f1df3334c2df3,0x37b1b5b32c7d37d2,0xb331b362e37b2c5b,0x1b2b3a1b2b31b331,0xdf1b3a03df1b2e3a,0xd3b1b31b1b1e3650,0x7d1b7d5cb23df9b7,0xba1b4b341b41b4b3,0x7d1b7d1b8bb03df1,0xb52df1e01b31b3aa,0x8c11d7f008c1011,0xf01f03df10a133ba,0xc2df3b00c03bf22d,0x8c08c01af1df0115,0x3b7b343df7b05b11,0x1107b15b121df5b,0xa18b118b1103b03b,0x10c13b1e18b1a101,0x23df8c3b2e18b8b1,0x4b18c3b8c1d23dfc,0xb19b3b2b14b14141,0xaee010102b3b9,0xb05b8e06c2dfae0a,0xa1e039e07b05b07,0xb4bce053731e0a03,0x9b02b04b04400404,0xc004bf035e02b000,0xb3ba0cccc006f00c,0x32df00313df00a08,0xf0307c2df300c060,0x1dfcc30cc030bf1d,0x7b05b37b05b30c2,0xb330333b3003031e,0x3363630330a000a3,0x3dfe23dfcc3b2e03,0x6b43b4b0cc6cc0f2,0x69b3b9b3b2b64b04,0x55511151560602b,0xf0c258580c550c05,0xc55131305020070d,0x55233df50c575550,0x2b552b39933ba3ba,0x400508b15010665,0xe0572df020020c54,0xdf21e0403e401e41,0xdb0ab23e400208c2,0x1e402021e4db0ab2,0xe4db1df2e07e2df0,0x433df56e40441e51,0x5000904b2e44b2e4,0x11b62df31e03e490,0x1c13df10400408b,0xb008b101382df7eb,0xeb048b0118b30701,0xe2df8b3301104eb0,0x40303fc8b0031014,0x413132e411443143,0xeb1b4ebeb4331141,0x1b8b1cb1b10101e4,0x682df7000cb137f,0x4c7800071e01b5e,0x300070002020008,0xa00708b0101ce2df,0x2b772b099791e0a0,0x8b012e01913df07,0x1d62df7200207404,0x582df71e402a1df1,0x701b4eb40056f101,0x4cf1df0219c2df20,0x2db1ab5e2dfab23e,0x21e4dbf02dfdb0ab,0xb11b8e428f1e4020,0x4713df8e428f4411,0x23df191b5e4813df,0x3e03e4914e0df1b7,0xe01011e010010011,0x5b011e0100118b4,0x107b07b05b17b15b,0x5151e108b2e12e01,0x4b01001002e10011,0xb2b004b14401414b,0x10102b147f500012,0x405040091df061e0,0x5d9eb00223df005,0xb00a92df0b099b50,0xcb0ac2dfcb009bb,0xb004eb0eb04df1df,0x20dfcb005d90eb0e,0xeb4003cb003cb099,0x99b69b65d9066046,0xd1df0b369bbb365d,0xeb944944994eb047,0xe08e4ebcb01e95d9,0xf040191df0d52df1,0x323df00eb40133d,0x9b0992dfb92dfeb0,0xf0bc2df920df041f,0xb0eb04ef1df0920d,0x920df0eb0eb004e,0xbeb04ebeb40920df,0x8d1df9b9bfe2df0e,0x445debeb0eb4eb04,0x2b0a02b0a09fe04,0x7b05b01fe0cc2df,0xe03057755e07b05b,0x4b4e0a000a8e08b2,0x3366306d0404b040,0x423df1313b3b1311,0x1163069b1014e631,0x36331131637c6163,0x7b65b17b15b65b36,0xb1a11331335e17b6,0x1661dd62e12b1a12,0x14b1131361a18b1a,0x1b571e5333414b14,0xdf55523df5557575,0x58d1b59b558d5132,0x1b5dc2df62b5372b,0xcf6153df56ff1df5,0xb55b67b55b1b6e57,0x1b551b1b51b61b67,0x2b1b052b58b51b8b,0xb9bbb551b1b58b1b,0x1babb9bbba1b8d5b,0x4b541b4b2e5051df,0x5031e08b8b1b41b,0x2b500500550054e,0x500503063002b50,0x7b05b30030032e06,0x33033003707b05b3,0xe02b5332b5335335,0x55a09b5a05509b52,0x454b0454b0500500,0x3575737533553000,0x59b5565635623df5,0x333632b58b72b567,0x353353e35637c536,0x373737b55b37b55b,0x2b5032b73353373e,0x9b6a76569b653663,0x4b3464b3535367a6,0x10010112e033347,0x1e0100118b7e0101,0x17b15b05b3e01101,0x115155e17b07b05b,0x101a1001002e108b,0x14b1414b1101001a,0xc2df0afe0f1f0504,0xb05b07b05b01fe0e,0xe08b2e0301e55e07,0x404b0404b04b00f,0x3b17117677c70504,0x232df61723df1717,0xb101ea2df71b771b,0xdd7c18b6118b6078,0xb61b661b61161dd6,0xb7b7c5b17b15b8b5,0x18b1b18b1b5e17b8,0xd1b1ddbb2e18b8b1,0xb8b4b111b11b661d,0xb7d1b48b414b1414,0xb000e2b00909ce08,0x998e0fc2df3e09,0xe2df00998e020002,0xbbbbb9b8c1df2e0a,0xf000a1e0a001e909,0x490049000e2b251d,0x6d1e0aa006b90900,0xf0c1611667c7c6a0,0x823df96dd10c233d,0x101292df6332df69,0x2df69bbbbb9b069b,0x6dd7c1002df6110d,0x110f9b2669961dd,0x17c6bb660f9b0621,0x3619b360e2b1992e,0xa1dd16a111e919b1,0x9010e2b451df6dd1,0xa669b9699b649014,0xb04fe0a17d36dd1a,0x201fe01d2df5e09,0xf09bbbbb9b7e0200,0x55e0fd1df2e07f2d,0x6b2e0251df000,0x3b06d040400040eb,0x2df11f52df3b1c1c,0xcdd13b333df3b181,0xb432df3c1923df13,0x1fa2df9b9bbbbb9,0xc112d2df3b09b9b1,0x1dd3bdd1c1102df1,0x1c1cbbbb1c3c113c,0xf9b01c210110f9b2,0xbb9b0f2df9b5e160,0x3df119b50f19b19b,0xbdd19bdd3b1dd153,0x9b1bb19b3c451df9,0xb49b410141eb9b01,0xf5062df25529b7db,0xe94b444b3e45591d,0x4202df5253d2df21,0x2de41e95e41e97e,0xe40691df0162df20,0x4d2df21e94b444b3,0xe41e97e4302df020,0x2df26b6b2de41e95,0xb444b3e46b8b6b26,0xf6b26b5d2df21e94,0x1e95e41e97e4402d,0x3ebf6b322c2c2be4,0x2df21e94b444b3e4,0x1e97e4502df3236d,0x2df2002be41e95e4,0x5d41e91e408cf046,0x4602df0207d2df24,0xf94e41e95e43e93e,0xf8f1eab498e4633d,0xb1e90e4b1e40e0f0,0x48eabdbababdb2ea,0xde41e95e]) (by decide +kernel)
def n41_d8_6 := decStates xRoots6 wBank 9 15 [0x2f0f00caf1780caf,0x396e000191e00019,0x2925c000725c000,0xb17a541f4e23e80,0x1cbd108fa0a1f44e,0x31395a1e1397a2f1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_6 : LevelN true n41_T 8 n41_d8_6 := n41_g8 (decHints n41_P 1012 [0x9095e0672df08008,0x808d2df82e902e,0x8db0ab85e9008008,0xe2df05e91e0db0ab,0x99903e99c1df2e0b,0x9494b4e900400040,0x151178558099494b,0x1392df72e969175,0xf5819d2df805b1f1,0x21df8253df58702d,0x1ab6e2dfab85e91b,0x1db012dfdb5ab8db,0x823df8e9d1f5e91e,0xdf141723df141999,0xd1f99499946e9351,0x4402af0662df2002,0x971f909994eb1e45,0x90fbb00e92dfbc9,0x4802df020ad2df20,0xdb0ab2992909997e,0x23df9995e4db0ab2,0xbb1f2dfbc9944f98,0xd1dfbc32fbb723df,0x23df7e494499ae49,0x2df20028e4f13df0,0xe4433df440d9f076,0xf2002f0f92df4eb1,0x27e4902df020bd2d,0x923df2f2df5e4020,0xdf4495e4ad1df35f,0x51e02e4e13df123,0x50055504540aaa05,0x5505508a2df55005,0x50442e05050cd2df,0x500505050055005,0x5b5f5233df555044,0xbd1df3b3b3f2df5,0x2b0055002b5501e4,0x2b05502b2b552b,0xaaa4f40450440044,0xaa0fbf0962df1e0a,0xf532df04433df40a,0xdf063f09a2df1a2d,0x76f0dd2df76f142,0xf076f0442e0a02df,0xeb1df008e2df076,0x89f333df4f2df044,0xb033df01e40cd1df,0x4133df02b063f02,0xa62df2002801df4,0xeb2e4eb2e401a1df,0xed2df2025f02a2df,0x402025e4b02df020,0xf42f533df5f2df5e,0x42b2e4eb4aaadd1d,0xdf0e62df31e02b44,0xa33df4e07a1df6a1,0xe5b0c5f06632df00,0xd06063e07b07b000,0x6363033002d32d2,0xf260602d602d2d2e,0xc33df326b1dfb33d,0xdf232acac238a1df,0xd33df6732df32e33,0x25b25b220e7b6e4f,0x232ac3acac26263e,0xc62acac2e2636332,0x13e012c002323a,0xe109d13e01012e01,0x5152e1001c33df01,0x43df200a10101a11,0x4101217b7b007b11,0x9f500013d5000141,0x110001002e11e014,0x272dff62df1013e0,0xdf0001b1dfba1df0,0x743df3e02d00353,0x2d00b2f03d832df0,0xdf2d5b00c31df0e,0x3df3d06b6b005b57,0xfc00e7b3de3f54,0x3df453df2d2d0fc0,0xf00443df00e2d055,0x6b03d0643df009c,0xa1df243df072df6b,0x3df22acac2912dfc,0xe43df26c2d01dfa4,0xfb43df4c932df6c2,0x7b228bf0eac24cf4,0xf4c6c226c27bbdac,0x2e20e5b4c5cfc43d,0x43df2e2acac2acac,0x502fe026c26c4c2d,0xc01e55e0d33df9e0,0xabe0ac1df2e02,0x4e07b0207b028e0a,0xc51511605040004,0xe57c51253df12e51,0x61e105a1f1017c61,0x512c652c52e16516,0xc51dd7c2e1666551,0xe51157c1a1dd1a17,0xb5217b1f43df6262,0x4101410115157b67,0xb1df0172df2c2c6,0x5054fc41edb1e40,0xe41edbe33dfdb1e4,0x40eab527f253df51,0x3e45edb7e]) (by decide +kernel)
def n41_d8 : List (List Nat) := ((n41_d8_0 ++ (n41_d8_1 ++ n41_d8_2)) ++ ((n41_d8_3 ++ n41_d8_4) ++ (n41_d8_5 ++ n41_d8_6)))
theorem n41_l8 : LevelN true n41_T 8 n41_d8 := (LevelN_append (LevelN_append n41_l8_0 (LevelN_append n41_l8_1 n41_l8_2)) (LevelN_append (LevelN_append n41_l8_3 n41_l8_4) (LevelN_append n41_l8_5 n41_l8_6)))
def n41_x8 := toC16 n41_d8
set_option maxHeartbeats 0 in
theorem n41_len8 : 303 = n41_d8.length := by decide +kernel
def n41_d9_0 := decStates xRoots6 wBank 9 27 [0x7e8a1fc243f8447f,0x3f87c7d130fe681,0x30fa011fc4a2f86,0x74103f8246f140fe,0x7f038fe161fc043,0x291fd7a3f80c7f07,0x78007f0f0fe2f1fc,0xfa031bc002faac7,0x27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l9_0 : LevelN true n41_T 9 n41_d9_0 := levelStep_fast (nl := 303) (nx := n41_x8) (decHints n41_P 2225 [0x5b57b57b55b50e2b,0xf570f9becf540f9b,0x30f9be8f5a6dd61d,0x9491df415f94b5a5,0x2b81f2b4b4b45f54,0x1f56d590f525f1e5,0xe2b63f5943f9551,0x54c553f4c0e2b81f,0x5541f4c32f54c02f,0xe2b970df2b2b599,0x2b59956d51f73f6d,0xf2b2b59952b12f1e,0xf32ba60df4e2b33,0xdf83f20f31bfb1f4,0xb5b37b37b35b3051,0xf3c71dfc3fa30e2,0x2b4b349494b3a7d0,0xfb3f332c2c32bb0f,0xf937d35f07f7d342,0x2b12f1e2b52f3909,0x79f2c355f333a1f3,0xf31e2b39932c89f3,0xb0f0e2b39937d362,0xb19f2b2b39930e2b,0x7b47b45b40e4b4e2,0xdf444471df4445b4,0xbf4b44ba2e4a4a61,0xf20022b444942b4e,0xb40e4b1e4092f0d3,0xc1f0203cf21e90e4,0xe4b1e41e91e4b3e4,0x41e4b3e41e4b1e91,0x5b4e41df444bbf44,0x4a40e4b5b47b47b4,0x444942b44b44ba2e,0x4334f6b32fcfc22b,0xf21e90e4b44b4b1e,0x91e4b3e4e1f32367,0xe90e4b40e4b1e41e,0xa1e4b3e44b41e4b1,0x4f5b07b07b05b0aa,0xc5f71f571df039ff,0xf44b0a21fa761df0,0x4ba5f044591df469,0xf881df02b960df4b,0xf014f1e02b030fa0,0x2f40aaa21faaa023,0x11f0960df13f042,0xeac0f01cf003f1cf,0x1ea01cf01cf04403,0xf35f82f960df0440,0xf6e5b40407ea960d,0x5f7e5b7b5b5b1a1d,0x4eb1ead1fa2fe3fb,0x1f5cf4c44feb4e6f,0x7f4ceb44eb1ea4c4,0x34eb4eb7ea4c89f2,0x2cfb2f3abf97f39f,0x7b35b5b75f3b41df,0x4f1ea5b37b7be4f3,0xf62b34b31e44b3a6,0x2c2c32b600f3981d,0xa329fa9fb6fd6f33,0x5f691f34f1f431e,0xeac6f333e5f3651f,0xa64faaa636334433,0x3437ea63633443aa,0xd4c1e2ba2ba9e2b4,0x7fa6f77ff3f4c3d3,0xb9feb437f4eb1ea8,0xea54f3d4c3df5f4c,0xeb44eb1eaeb44eb3,0x5b8b38f08fdaf1ea,0xd7b8b7b7b001df9d,0x1df94f8b5b5bacfa,0xbd71df1f0dfa8b77,0x3f0df4b1da8cc5f8,0x1d48b691df4cf0df,0xfaf2b8b4b4b0f0df,0xad2b8d70f8ba81df,0x4f8b08fdafad9d9d,0xf0df8c85f99fc9f9,0x2f84fa7f1d8c23f2,0x8d90fe9f8dcaf1d9,0xf9d9d8b9d8b9cfad,0x2fad36f9dad6cf57,0xd9dad1dad9d1d9da,0x29fa9fb7f8b8c9da,0xf8b8d1d34f8b1d8b,0xc1d8c5f0df1d8b42,0xa6f8d8c5af9f0df8,0xb1e7b8d1daf0df1d,0x8e7b4a1df7b7b0e5,0xcf57f2bf68fd01df,0x2dc0f011df2df9f6,0xffcc1fc2f211dffc,0xdf2d3d02f6af3d56,0xe1f3bffc2dc6f111,0xfc3d55f611df3dfc,0xd46fbcf2dfc2d78f,0xdfc811dffc54f3d2,0x7b05b0771dff7f03,0xa038f26f35b07b0,0x40404b0a0b2f0fcf,0x20f0b81df52b04b0,0x9ff7f026f31e02b5,0xf000af3e085f99fc,0xf9f03088f305058a,0x3032e0d1f06bf00,0x5363033003121df0,0x87f50421df5bf2e0,0xcde4bebf4b4b5050,0xfc21df7cfdcfcfcd,0xb13fd21dfeb8afca,0xfdc5d63ff21df5de,0xcdc56ffcdcfcb21d,0xcdcfc44fdc331dff,0xdeb91f7afebfcdcf,0xbf98feb5d52fe2f5,0xdf08fdafb9f5deb7,0x35b37b37b35b36f0,0xfc31dfa3221df26f,0xf34b3acc39f3f71d,0xe7f343791df4541d,0xf3c81df62b34b4b,0x1df28f32c2c32b64,0x6f308fdafa41df74,0x31df3cc14f8bfcc2,0x6f67cf3d3f641dff,0x3d4f3a31df3625f6,0xf2c368fd01dfd4f3,0xf36362e32cb5f318,0x2e3ccd6f3bafe31d,0xdf9bf63cceaf3636,0xe5b6363f3f6cc441,0x8f9cf851dfa31df1,0x48ffbac03f1afac8,0xcb21dffb3cf361df,0xb7b5b5b4c53f4af4,0x8fac8e5b5a1df5b5,0x67fc51dffbace5fc,0xfb4ca1ff51df4cfb,0x8f061dfacfbac58f,0xb161dffbf5f4cacb,0xdf741df28f1e04cf,0x1df0f7f094f8ba41,0x1df00d2f3e0f7f22,0x851dfc60df0505c2,0xb461df5b02bf08b0,0x7bd7f7b05b07b05,0x5052e0e3f03a1df0,0x6f8b094f6f0df8b0,0x5b3f8b506b6b00b,0x4b0a049f0581df0a,0xb2b671df54b04040,0x6ff6fa3f5d81df02,0xf5016f74f2e02b09,0xdf08bf1e0505077,0xbf402ea21f1ea02f,0x70df0505d21df04d,0x11df0070df01af0,0x7b05b07b05b03ea,0xf861df1ea0505044,0xfc7fb2f0581df0cc,0x7f081df50440301d,0x1dfa8f4ea21faa50,0xb54b01e44b01eaf9,0x402b093f5e81df02,0x570dfbdbd570df40,0xfb7f8b8bbafe31df,0x41dfc41df1ea121d,0x1dfc5f8b581df8bd,0xeb4b4f4eb921df82,0x73f381df650df7af,0xbbdc8f570df650df,0x570df3ea111dfbd8,0xb8b7bbd5b561df5b,0xeb44eb7b06f7bbd5,0xeabd570dfbd570df,0xdfeb44eb2ea64f1,0xea64faa8b62f8b65,0xf4444b4b281dfeb7,0xb650df4beb65f417,0x2b8b95f04f4bf8b2,0xdfabdbdbab4eb4eb,0x41e4b1e40a7f0f31,0xabdb48fab1e94e4b,0xb4ab4dbab211dfdb,0xb4b4bab4bdb0e4bd,0xb7bdb5bab7bdb5ba,0xb40e4b1e4dbabdba,0xf2e4b61df44b4b44,0xb44b40e4b1e9401d,0x4b4b5e4a444a44b4,0xb2b4440e4b40e4b4,0xfcfc22b44cf91e42,0xb44b4b1e438b6b32,0x31df2e4f41df40e4,0x3bf323c51df21e94,0x7b45b45b41e4b3e4,0xb1e41e97b47b45b4,0x41e4b1e92e4b41e4,0xe4b44b4b5e4a444a,0xf20022b494442b41,0x4b4b1ea05f0df0ea,0x1e9eb2e4eb40e4b4,0xe4b3ea78f02058f2,0x1e97b45b47b45b41,0x9eb2e4eb41e4b1ea,0xf9aaa4baa4b3ea1e,0x94442b41e4b4eafb,0x3e0e9f066f1e02b4,0xf1e2bf21df098cf9,0xf04c04af4c2e2b81,0x9005cf06a1df006a,0x5b07b05b01e2b09,0x990005f381df07b,0xf0e61dff61df1e2b,0x1df701df20f0d81d,0xb091df2b2b099060,0xdf0a0e81df0a00e2,0x94b0494b01e2b4e0,0xb667c7c681f2b2b4,0xdd82f081dfdd68b8,0xf61e2be2f69e0f96,0x70f8bd81df8b151d,0xf666f51df6531df6,0x27f67a1df7c6611d,0xcbf5b61e2b69967c,0xd11df7b65b67b65b,0x1e2b69968b68b67b,0xf2b2b69962e2bb0f,0xb4bf8ba60e2b191d,0x6494b61e2b47f6a8,0xd3d4cb0f2b2b494b,0xbf9f0df74f9bf4c3,0x42af4ebaaaa8faa5,0x2b091df0e2b98feb,0x51df351df2b2b33f,0x9af30f9be81df9b2,0x4c3d061df4c631df,0x2beb44eb3eabcf3d,0x4c2b2b10f2b60f0e,0xea7b3d5b4c7b3d5b,0x191df0e2beb44eb1,0xdf171df2b2b19f2b,0x1df00f9b4bf9b071,0xb2b7ea9aa801df90,0x2b2beb2b41e2baa2,0xbeb444b681df4beb,0x2552aaa72f59f444,0x44b4b1e45af0df56,0x5d2e45d41e2b0e4b,0xe4811df525161df2,0x47b45b41e2b1e4b3,0x1e2b1e4b1e47b45b,0x2b2b1e4b5d2e45d4,0xe4b44a444a40e2b4,0x10f0e4b2b4b4b2b3,0x6f441df10f60f60f,0xf91dfaa421df5af1,0xf7bfeb4d9f4ebaaa,0xfaaf01f291df451d,0x6f60f10f60fb8f10,0x60f10feb44eb3ea4,0xfeb44eb1ea60f10f,0xaa01df61f391df0b,0x781dfeb2b2eafbfa,0xbdbdbab5b0df4eb4,0x40af84fd2f641dfa,0xf8cf90e4b422fdbf,0xdbabdb361dfab943,0x6fab8a1dfdbabc2f,0xbdbabdbabdbabdbe,0xc61df4f1fb4f4dba,0x4909fe0f9501df44,0xdf937f94d9f2af2e,0xa1df18f424f94891,0xfc1e7b1ea6bf36f3,0x3d331dffc48a1df4,0xf7b1ea3d32f6a1df,0x3dfc44fc1e7b2a1d,0xea0e5b3d79f7a1df,0x4fc4fc5e7b7]) n41_cfg n41_l8 n41_len8 rfl (by decide +kernel)
def n41_d9 : List (List Nat) := n41_d9_0
theorem n41_l9 : LevelN true n41_T 9 n41_d9 := n41_l9_0
def n41_x9 := toC16 n41_d9
set_option maxHeartbeats 0 in
theorem n41_len9 : 27 = n41_d9.length := by decide +kernel
def n41_d10_0 := decStates xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l10_0 : LevelN true n41_T 10 n41_d10_0 := levelStep_fast (nl := 27) (nx := n41_x9) (decHints n41_P 68 [0x2f63f90f5b7b7b5b,0x3f4ba61f25fa41f1,0x3f2b51f4b01f89f7,0xb5b7b02f5b2ba0f3,0x70f5b42f7b5b11f7,0x5b7b5b7b5b7b5b7b,0xf45f4ba20f53fa7b,0xfa2b30f15f2b4b00,0xf2ba35f43fa4ba81,0x2b4b32f4b40]) n41_cfg n41_l9 n41_len9 rfl (by decide +kernel)
def n41_d10 : List (List Nat) := n41_d10_0
theorem n41_l10 : LevelN true n41_T 10 n41_d10 := n41_l10_0
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 11 := lowSearch n41_B n41_l10 (by decide +kernel)

def raw : Nat := 11574521181293442362
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n41_T) (V := 13) (p0 := 4) (p1 := 6) (p2 := 14) (p3 := 30)
    (by decide +kernel) (by decide +kernel) n41_B n41_L h hlt

end PEqualNP.Outside.V_meta_128887__k13

theorem PEqualNP.Outside.V_meta_128887__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574521181293442362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574521181293442362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128887__k13.upper, PEqualNP.Outside.V_meta_128887__k13.lower⟩
