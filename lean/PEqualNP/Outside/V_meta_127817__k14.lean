import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127817__k14
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def bf (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem be {u d} (h : bf u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : bf u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases be h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : bf u d) : bf u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases be h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def bk (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), bf u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ bk u target k (insert (bin d a b) U)
theorem bk.stop {u} {target : Sig} (hp : proper target) : bk u target 0 {target} := ⟨rfl, hp⟩
theorem bk.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : bf u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : bk u target k (insert (bin d a b) U)) :
    bk u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem bk.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), bk u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (bk.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : bf u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : bk u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (bk.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : bk u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : bk u target k S) : ∀ a ∈ S, proper a := by
  induction h using bk.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma cX {u target k S} (h : bk u target k S) : S.card ≤ k + 1 := by
  induction h using bk.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bC (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bR (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma cP (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma ck (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bw {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, cP, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, cP, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def cq (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem cm (i) (d : Bool) (a b : Sig) : bit i (cq d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [cq, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [cq, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (cq d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bw
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, cm, ha, hb, ck, cP, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (cq false) one
  | .or => xs.foldr (cq true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def c9 (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bw <;> intro i <;>
    simp only [ck, bC, bR, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma db {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, bf u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : bf u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases be hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases db ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases be hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases be hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases db hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases be hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases be hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bR] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : c9 u w a) (hb : c9 u w b) :
    c9 u w (cq d a b) ∨ witness u w (nrm u (cq d a b)) := by
  cases u
  · have e : cq d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold c9
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold c9
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem cp {u w} {v : Sig} (h : v = zero ∨ v = one) : c9 u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : c9 u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact cp (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : c9 true w a) : c9 true w (neg a) := by
  unfold c9
  rwa [nrm_neg]
def bg (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → bg g = false) :
    c9 u (w.map (nrm u)) (gv w g) ∨ (bg g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : c9 u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (cq d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (cq d) (if d then zero else one))) := by
    have unit (v : Sig) : cq d v (if d then zero else one) = v := by
      apply bw
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, cm, bR, Bool.and_true]; simp only [ite_true, cm, bC, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (cp (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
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
    | nil => exact cp (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : bk u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ bk u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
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
        have ht : bk u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, bk.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, bg g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !bg g) ∧ bk u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, bk.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if bg g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : bg g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bC _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bR _
    | cons a l ih =>
      change bit i (cq false _ _) = (_ && _)
      rw [cm]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bC _
    | cons a l ih =>
      change bit i (cq true _ _) = (_ || _)
      rw [cm]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [cP, bC]
    | cons a l => exact cP _ _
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
abbrev aV (R : Type) := R → Bool
def inv {R} (a : aV R) : aV R := fun r => !(a r)
def ba {R} (isOr : Bool) (a b : aV R) : aV R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : aV R) : aV R :=
  if d = 0 then ba false a b else if d = 1 then ba true a b else
    if d = 2 then ba false a (inv b) else ba false (inv a) b
def aM {R} (a : aV R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : aV R) : Nat := by
  classical exact if aM a then 1 else 0
noncomputable def mass {R} (xs : List (aV R)) : Nat := (xs.map cost).sum
def ah {R} (u : Bool) (pool : List (aV R)) (v : aV R) : Prop :=
  v ∈ pool ∨ aM v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (aV R)) := ∀ a ∈ xs, ah u pool a
def aY {R} (u : Bool) (roots : List (aV R)) : Nat → List (aV R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (aV R)) (a b : aV R), aY u roots p bank ∧ ah u bank a ∧
      ah u bank b ∧ c = ba op a b :: bank
theorem aY.start {R u} {roots : List (aV R)} : aY u roots 0 roots := rfl
theorem aY.two {R u} {roots : List (aV R)} {p bank a b} (op : Bool) (h : aY u roots p bank)
    (ha : ah u bank a) (hb : ah u bank b) : aY u roots (p + 1) (ba op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem aY.ind {R u} {roots : List (aV R)} {motive : ∀ p bank, aY u roots p bank → Prop}
    (start : motive 0 roots aY.start)
    (two : ∀ {p bank a b} (op : Bool) (h : aY u roots p bank) (ha : ah u bank a)
      (hb : ah u bank b), motive p bank h →
      motive (p + 1) (ba op a b :: bank) (aY.two op h ha hb))
    {p bank} (h : aY u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : aV R) : Nat → List (aV R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : aV R) (rest : List (aV R)), bf u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : aV R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : aV R} {s : Nat} {xs zs : List (aV R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : aV R} {s : Nat} {a b : aV R} {rest : List (aV R)} (op : Nat) (hd : bf u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : aV R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : bf u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cJ {R} (a : aV R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : aV R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem cj {R} {a : aV R} (h : aM a) : aM (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem cU {R} (a : aV R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : aV R) : cost (inv a) = cost a := by
  have : aM (inv a) ↔ aM a := ⟨fun h => cU a ▸ cj h, cj⟩
  by_cases h : aM a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬aM (inv a) from fun x => h (this.mp x), ite_false]
theorem c6 {R u} {bank : List (aV R)} {a} (hu : u = true) (h : ah u bank a) : ah u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (cU a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (cj h))
  · exact Or.inl h
theorem both_constant {R} {a b : aV R} (op) (h : aM a) (g : aM b) : aM (ba op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : aV R} {bank}
    (h : aM a ∨ aM b) (ha : ah u bank a) (hb : ah u bank b) : ah u bank (ba op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [ba, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [ba, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [ba, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [ba, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [ba, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [ba, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [ba, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [ba, ite_true, Bool.or_true]⟩)
theorem bT {R u} {bank v} (w : aV R) (h : ah u bank v) : ah u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (aV R)) {p bank a b} (op) (hp : aY u roots p bank)
    (ha : ah u bank a) (hb : ah u bank b) :
    ∃ q next, aY u roots q next ∧ ah u next (ba op a b) ∧
      (∀ v, ah u bank v → ah u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (ba op a b) := by
  classical
  by_cases c : aM a ∨ aM b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : aM a <;> by_cases cb : aM b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬aM a := fun h => c (Or.inl h)
    have cb : ¬aM b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, aY.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => bT _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (aV R)} {d a b} (hd : bf u d) (ha : ah u bank a) (hb : ah u bank b) :
    ∃ op x y, comb d a b = ba op x y ∧ ah u bank x ∧ ah u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases be hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, c6 hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, c6 hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (aV R)) {p bank a b} (d) (hd : bf u d) (hp : aY u roots p bank)
    (ha : ah u bank a) (hb : ah u bank b) :
    ∃ q next, aY u roots q next ∧ ah u next (comb d a b) ∧
      (∀ v, ah u bank v → ah u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : aV R} (nc : ¬aM goal) {s ws}
    (h : Run u goal s ws) (roots : List (aV R)) {p bank}
    (hp : aY u roots p bank) (hs : supply u bank ws) :
    ∃ q next, aY u roots q next ∧ ah u next goal ∧ q + mass ws ≤ p + s := by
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
    rw [cJ] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [cJ, cJ]
    omega
def observe (a : Sig) : aV Row := fun r => bit r a
def table (f : aV Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bN (f : aV Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem cD (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bN (observe v) ⟨j, hj⟩
theorem observe_table (f : aV Row) : observe (table f) = f := by funext r; exact bN f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact cP _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, ck, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem cY {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma cA (a b : Sig) (U : Finset Sig) :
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
theorem list_run {u} {T : Sig} {k S} (h : bk u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using bk.ind generalizing v with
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
    have bm := cY kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := cY ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact cA a b U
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
theorem table_inv (f : aV Row) : table (inv f) = neg (table f) := by
  rw [← cD (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : aV Row) : table (ba d f g) = cq d (table f) (table g) := by
  apply bw; intro r; rw [bN, cm, bN, bN]; cases d <;> rfl
theorem cF {u} {bank : List (aV Row)} {a} (h : ah u bank a) :
    c9 u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply cp
    cases b
    · exact Or.inl (bw fun i => (bN _ i).trans (bC i).symm)
    · exact Or.inr (bw fun i => (bN _ i).trans (bR i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (aV Row)} {p bank}
    (h : aY u roots p bank) {T k S} (run : bk u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ bk u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using aY.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (cF ha) (cF hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def bn (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all bn = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [bn, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : bn T = true) (nR : roots.all bn = true)
    (h : aY u (roots.map observe) p bank) (hit : ah u bank (observe T)) :
    ∃ k S, k ≤ p ∧ bk u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := cF hit
  rw [cD] at hm
  unfold c9 at hm
  rw [nrm_id (by simp only [bn, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (bk.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, cD, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem ce {u T k S} (h : bk u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using bk.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [ck, ck, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : bk u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ce h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem c7 {u T k S} (h : bk u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using bk.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [ck] at hp hn
      subst none
      rcases be hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
  ∀ p bank, aY u (roots.map observe) p bank → ah u bank (observe T) → L ≤ p
def aE (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬bk u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : bn T = true) (nR : roots.all bn = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : aE u T L roots.toFinset) : Lower u roots T (L + 1) := by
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
theorem cr {v : Sig} (hv : proper v) : ¬aM (observe v) := by
  rintro ⟨b, h⟩
  have hr : c9 false [] v := by
    apply cp
    cases b
    · exact Or.inl (bw fun i => (congrFun h i).trans (bC i).symm)
    · exact Or.inr (bw fun i => (congrFun h i).trans (bR i).symm)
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
theorem aR (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem aP (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem bu (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem cQ (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cu (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [aP, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [aP, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bw; intro r; rw [ck, aR, aR, aR]
  by_cases h0 : o = 0
  · subst h0; exact aP a b _
  by_cases h1 : o = 1
  · subst h1; exact bu a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cQ, aP]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [cQ, aP]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, bf u e ∧ ∀ a b, bin o a b = bin e a b := by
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
  apply bw; intro r; rw [aR, bR]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def bE (R : List Nat) : List Sig := R.map fun i => W (xN i)
def bj (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (bE R) (W T) L
def ay (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bE R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ bn (W T) = true ∧ (bE R).Nodup ∧ (bE R).all bn = true ∧
  (∀ a ∈ bE R, Essential (W T) (bE R) a) ∧ proper (W T)
theorem bX {T R E} (h : ay T R E = true) : BaseP T R := by
  simp only [ay, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ bE R, Essential (W T) (bE R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [aR, aR]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [aR, aR]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (aR 0 T).trans h0; simp only [bn, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (aR 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [bn, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bC, bC] at hd; exact hd rfl
      · intro hh; rw [hh, bR, bR] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : ay T R E = true) (h : aE u (W T) K (bE R).toFinset) :
    bj u R T (K + 1) := by
  have b := bX hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : ay T R E = true) (h : K + 2 ≤ R.length) : bj u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := bX hB
  have := cX run
  rw [List.toFinset_card_of_nodup b.2.2.1, bE, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def bB (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, bf u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (bB ws a b d ka kb).length ≤ cap →
      aE u T (cap - 1) (bB ws a b d ka kb).toFinset) :
    aE u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using bk.ind with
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
      exact cA a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := cY kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (bB ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, cY ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (bB ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := cX tail
    have len : (bB ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def bV (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def bv (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem de (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((bv rest a b z ka kb).map W).toFinset = (bV rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [bv, bV, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (bv rest a b z ka kb).length = (bV rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [bv, bV, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ bv rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [bv, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (bV rest a b z ka kb).Nodup) :
    ((bv rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((bv rest a b z ka kb).map W).toFinset.card = (bV rest a b z ka kb).length := by
    rw [de, List.toFinset_card_of_nodup nk]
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
def af (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, aE u (W T) k (s.map W).toFinset
theorem ak (u T k) : af u T k [] := fun _ h => by cases h
theorem ag {u T k D1 D2} (h1 : af u T k D1) (h2 : af u T k D2) : af u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bM {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem aq {u R T E K W'} (hB : ay T R E = true) (hI : af u T K W')
    (h : W'.contains (R.map xN) = true) : bj u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [bE, List.map_map, Function.comp_def] using this
def an {R S : Type} (rows : S → R) (a : aV R) : aV S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : aV R) (ws) :
    (kept k a ws).map (an rows) = kept k (an rows a) (ws.map (an rows)) := by cases k <;> rfl
theorem da {R S : Type} (rows : S → R) (d) (a b : aV R) :
    an rows (comb d a b) = comb d (an rows a) (an rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (an rows goal) s (ws.map (an rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, da] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬aM (an rows goal)) {roots : List (aV S)} {p bank L}
    (hp : aY u roots p bank) (hs : supply u bank (ws.map (an rows)))
    (hl : ∀ q bs, aY u roots q bs → ah u bs (an rows goal) → L ≤ q) :
    L + mass (ws.map (an rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev aJ := Nat × Nat × List Nat × Bool
def ab (u : Bool) (R : List Nat) (T : Nat) (s : aJ) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bE R, ah u (roots.map observe) (an f (observe a))) ∧
    ¬aM (an f (observe (W T))) ∧
    ∀ p bank, aY u (roots.map observe) p bank → ah u bank (an f (observe (W T))) → s.2.1 ≤ p) ∧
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
theorem dc (v i : Nat) (b : Bool) :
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
theorem cH (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, bu, dc, decide_eq_false hne, Bool.and_false, Bool.or_false]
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
      rw [cH vs _ _ v hv_not, bu, dc, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [bu, dc, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem ad {u R T E R' E' G d L vs w flip} (_hB : ay T R E = true) (hB' : ay G R' E' = true)
    (hL : bj u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : ab u R T (d, L, vs, flip) := by
  have b' := bX hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := aR _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ bE R, ah u ((bE R').map observe) (an f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : an f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, aR, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : an f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact cH vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, bE R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : an f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, aR]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact cr b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : an f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, aR]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => cr b'.2.2.2.2.2 (by rw [← cU (observe (W G))]; exact cj hc)
  · cases flip
    · have obs : an f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, aR]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : an f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, aR]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := c6 hu ha
      rw [cU] at ha'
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
abbrev RF (f : Row → Row) (v : Nat) : aV Row := an f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (aV Row)) (P : List Nat) : Prop := ∀ v ∈ P, ah u bank (RF f v)
theorem cR (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := aR _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [aR] at h; rw [cR, cR]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [cR]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [aR] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [cR, cR]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : aM (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : ah u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := c6 hu e; rwa [cU] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : aY u roots p bank) (hP : PS u f bank P)
    (ha : ah u bank (RF f a)) (hb : ah u bank (RF f b)) :
    ∃ next, aY u roots (p + 1) next ∧ PS u f next P ∧ ah u next (RF f (nb o a b)) ∧ ∀ v, ah u bank v → ah u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, da]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, aY.two op hr hx hy, fun v hv => bT _ (hP v hv), ?_, fun v hv => bT _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : ah u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : aY u roots p bank)
    (hP : PS u f bank P) : ∃ next, aY u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, aY u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, aY.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => bT _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev bA := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def bY (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then bY u d P vs (Nat.add acc 1)
    else if avD u d P m then bY u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cZ (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : bA) : Bool :=
  match bY u c.1 c.2.2.2 rest 0 with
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
theorem dg {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    ah u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem df {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), bY u d P l acc = some s0 →
      (∀ v ∈ l, ah u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [bY, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold bY at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := df dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact dg dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := df dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact dg dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, cJ]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (aV Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((bV rest a b z ka kb).map observe).map (an f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [bV, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : bA) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (aV Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬aM (an f (observe (W T))) ∧ aY u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, aY u (roots.map observe) p bank → ah u bank (an f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (bV rest a b (nb o a b) ka kb).Nodup)
    (h : cZ u k rest a b (nb o a b) ka kb c = true) :
    aE u (W T) k (bV rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cZ at h
  cases hr0 : bY u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := df dom hP rest 0 s0 hr0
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
    have key : ∃ q bank', aY u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ ah u bank' (RF f (nb o a b)) ∧
        (∀ v, ah u bank v → ah u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (dg dom hP ha') (dg dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, dg dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((bV rest a b (nb o a b) ka kb).map observe).map (an f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), ah u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact dg dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact dg dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, cJ] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def aX (u : Bool) (Z : List aJ) (c : Nat × List (Nat × Nat × Nat)) : bA :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem aA {u R T} {Z : List aJ} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, ab u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aX u Z), CutP u R T c := by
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
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (aY.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [aX, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bD (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bN _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bw; intro r; simp only [bD, ck]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bD, bD, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bD f zero ⟨j, hj⟩).trans ((bC _).trans (bC ⟨j, hj⟩).symm)
  · exact (bD f one ⟨j, hj⟩).trans ((bR _).trans (bR ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : bk u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    bk u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using bk.ind with
  | stop hp => simp only [Finset.image_singleton]; exact bk.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact bk.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
def cG (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem dd : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (cG i v) = rename (sig i) (W v) := by
  apply bw; intro r; rw [aR, bD, aR]
  have e : (cG i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold cG; rw [bu, bu, s1, s2, aP, aP, aP]
  rw [e]
  rcases (dd ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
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
def cc (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => cG i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (cc l a) = W (cc l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (cG i a) = W (cG i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bw; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bD, bD, (dd ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (cc l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : aE u (W T) k ((s.map (cc l)).map W).toFinset) : aE u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : aE u (W (cc l T)) k ((s.map (cc l)).map W).toFinset),
      aE u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (cc [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : aE u (W (cG i T)) k ((s.map (cG i)).map W).toFinset := by
        apply ih hl' (cG i T) (s.map (cG i))
        have e1 : (s.map (cG i)).map (cc l) = s.map (cc (i :: l)) := by rw [List.map_map]; rfl
        have e2 : cc l (cG i T) = cc (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (dd ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (cG i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev bt (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def bt.owns {S T} (H : bt S T) : Sig → Row → Row → Prop := H.1
theorem bt.total {S T} (H : bt S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem bt.valid {S T} (H : bt S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem bt.unique {S T} (H : bt S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem bt.rect {S T} (H : bt S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (bt {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : bt (insert (bin d a b) U) T) : Nonempty (bt (insert a (insert b U)) T) := by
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
      rw [ck] at hp hn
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
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : bk false T k S) (tight : S.card = k + 1) :
    Nonempty (bt S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := cX tail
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
def aH (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def bJ (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then bJ m1 e1 m2 e2 w ws
      else if Nat.beq a w then bJ m1 e1 m2 e2 a ws
      else (false, 0)
    else bJ m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := bJ q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := bJ q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : bt ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [aR]; exact tp) (by rw [aR]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [aR] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem cg (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem cM {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem ch (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [aP, hwp, Bool.false_and, cg] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [aP, hwp, Bool.false_and, cg] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [aP, bu]
      by_cases hip : i = p
      · subst hip; rw [hwp, cg]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, cM hip]; rfl
        · rw [cM hip, cM hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [aP, bu, hwq, cg, Bool.or_true, Bool.true_and, cM hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (bJ m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (bJ m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (bJ m1 e1 m2 e2 a ws).2) ∧
    ((bJ m1 e1 m2 e2 a ws).2 = 0 ∨ (bJ m1 e1 m2 e2 a ws).2 = a ∨ (bJ m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold bJ at h ⊢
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
        have hrw : (bJ m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem cw {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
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
    (hT : kwOK T q = true) (h : kwFast l (aH q) = true) : aE false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := cX run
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
  unfold kwFast aH at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (ch q.1) (ch q.2.2.2.1) l 0 hr1
  have ho1 := cw hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := cw hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (bJ (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (ch q.1) (ch q.2.2.2.2.2) l 0 hr2
    have ho3 := cw hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := cw hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (bJ (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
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
    rw [aR, aR] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem c8 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
  have hadd := c8 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem cv {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bZ (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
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
  rw [aP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [bZ, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem cd {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def bq (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (bq N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (bq N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [bq, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + bq N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (bq N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * bq N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + bq N m * x * 2 ^ N < 2 ^ N + bq N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = bq N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * bq N m + 1) * 2 ^ N := by rw [Nat.mul_comm (bq N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (bq N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (bq N (m + 1)) = 2 ^ N * Nat.mul x (bq N m) + x := by
      change x * (1 + bq N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (bq N m)]
      rw [Nat.mul_comm (bq N m) x, Nat.mul_comm (x * bq N m) (2 ^ N)]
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
def bP (bz aZ : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then bz else 0) (Nat.mul (bP bz aZ w ms) aZ)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, bP, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, bP, List.length_cons, Nat.succ_mul, cu]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, bP, bu, cu]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def aW (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (aW w ms) 2)
theorem cT (w : Nat) : ∀ Q : List Nat, aW w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, aW, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := cT w qs
    simp only [List.map_cons, aW, List.length_cons, Nat.pow_succ, cu]
    change ((bif w.testBit q then 1 else 0) ||| (aW w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (aW w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, aW, bu, cu]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (aW w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (aW w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aW w (qs.map (Nat.pow 2)) * 2 = aW w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (aW w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aW w (qs.map (Nat.pow 2)) * 2 = aW w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
    aE uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := cd hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := c7 run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [aR]; exact hpi.2) (by rw [aR]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aR] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := ce run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [aR, aR, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [aR, aR]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def ae (l : List α) : List (List α) := grp16 16 [] l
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
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ ae l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def cB (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : cB (ae l) i = some x) : x ∈ l := by
  unfold cB at h
  cases hb : nth (ae l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev bc := List bA × List KwD × List (List Nat) × List Nat × List Nat
def bc.cuts (t : bc) : List bA := t.1
def bc.kws (t : bc) : List KwD := t.2.1
def bc.perms (t : bc) : List (List Nat) := t.2.2.1
def bc.mts (t : bc) : List Nat := t.2.2.2.1
def bc.xts (t : bc) : List Nat := t.2.2.2.2
def bK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match cB cuts i with
    | some c => cZ u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match cB ap (Nat.sub i n0) with
      | some q => kwFast (bv rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), cB nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := bv rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (cc l w) s))
    | _, _ => false
def bd : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match bd ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def cf (u : Bool) (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (ac aB : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add aG (Nat.add (bl ka) (bl kb))) || !(Nat.beq m au) then some hs
  else match hs with
    | p :: hs' => if bK u k n0 n1 nl cuts ap perms nx (ac ++ aB) a b z ka kb p then some hs else
      match hs' with
      | h :: hs2 => if bK u k n0 n1 nl cuts ap perms nx (ac ++ aB) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none
      | [] => none
    | [] => none
def aU (u : Bool) (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM aw kz : Nat) (ac aB hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor aw kz
  match cf u au k aG n0 n1 nl cuts ap perms nx ac aB a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match cf u au k aG n0 n1 nl cuts ap perms nx ac aB a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match cf u au k aG n0 n1 nl cuts ap perms nx ac aB a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  cf u au k aG n0 n1 nl cuts ap perms nx ac aB a b z false false m0 hs3
def bp (u : Bool) (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM aw : Nat) (ac aB hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else aU true au k aG n0 n1 nl cuts ap perms nx a b z0 kaM kbM aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ac aB hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else aU true au k aG n0 n1 nl cuts ap perms nx a b z1 kaM kbM aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ac aB hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else aU true au k aG n0 n1 nl cuts ap perms nx a b z2 kaM kbM aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ac aB hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else aU true au k aG n0 n1 nl cuts ap perms nx a b z3 kaM kbM aw (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) ac aB hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else aU false au k aG n0 n1 nl cuts ap perms nx a b z0 kaM kbM aw (Nat.land (Nat.land ua ub) (Nat.lor va vb)) ac aB hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else aU false au k aG n0 n1 nl cuts ap perms nx a b z1 kaM kbM aw (Nat.land (Nat.lor ua ub) (Nat.land va vb)) ac aB hs1
def goBK (u : Bool) (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (ac : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: aB, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let aw := Nat.lor prefK sfAfter
    match bp u au k aG n0 n1 nl cuts ap perms nx s a ua va kaM b ub vb kbM aw ac aB hs with
    | none => none
    | some hs' => goBK u au k aG n0 n1 nl cuts ap perms nx s a ua va kaM (b :: ac) bs aB sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (ac : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u au k aG n0 n1 nl cuts ap perms nx s a ua va kaM ac as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u au k aG n0 n1 nl cuts ap perms nx s (a :: ac) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (bz aZ bF au : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := bP bz aZ w PM
  let vw := Nat.mul (aW w QM) bF
  let vw' := bif u then vw else Nat.sub au vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl bz aZ bF au : Nat) (PM QM : List Nat)
    (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u bz aZ bF au PM QM)
    goAK u au k (s.length - 2) n0 n1 nl cuts ap perms nx s [] winfo s (bd winfo) 0 hs
def bU (u : Bool) (T k n0 n1 nl bz aZ bF au : Nat) (PM QM : List Nat)
    (cuts : List (List bA)) (ap : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx s hs with
    | none => false
    | some hs' => bU u T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx ss hs'
abbrev aQ (u : Bool) (R : List Nat) (T : Nat) (t : bc) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : bc) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem aF {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : aQ u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : aQ u R T t)
    (hn : ∀ s ∈ next, aE u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (bV rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bv rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : bK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next) rest a b (nb o a b) ja jb i = true) :
    aE u (W T) k (bV rest a b (nb o a b) ja jb).toFinset := by
  unfold bK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : cB (ae next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ bv rest a b (nb o a b) ja jb, mem1 (cc l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← de]
          apply perm_sound l hsym
          have hsub : (((bv rest a b (nb o a b) ja jb).map (cc l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((bv rest a b (nb o a b) ja jb).map (cc l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (cc l)).map W).Nodup := by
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
          have hcard : (s.map W).toFinset.card ≤ (((bv rest a b (nb o a b) ja jb).map (cc l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : cB (ae (t.kws.map aH)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← de]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (bv rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [bV, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : cB (ae t.cuts) i with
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
def aN (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : aN u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem bh {u P Q m1 m2 l1 l2} (h1 : aN u P Q m1 l1) (h2 : aN u P Q m2 l2) :
    aN u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [bu, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bQ {u P Q x} (hx : WInv u P Q x) : aN u P Q x.2.2.2 [x.1] := by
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
    let vw := Nat.mul (aW w (Q.map (Nat.pow 2))) (bq Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, bP (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bP (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bP (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := bP (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (aW w (Q.map (Nat.pow 2))) (bq N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (aW w (Q.map (Nat.pow 2))) (cT w Q)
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
    rw [mul_mkRep_tb N M (aW w (Q.map (Nat.pow 2))) (cT w Q) i j hi hj, packVraw_tb w Q j hj]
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
    rw [Bool.cond_false, aP, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, cQ, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    aN u P Q ((bd ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := bQ (hxs x (List.mem_cons_self ..))
    unfold bd
    cases hs : bd xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [bu, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact bh hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using bh hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    aN u P Q kz [z] := by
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
    aN u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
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
  · rw [aP, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [cQ, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem bG (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (bV rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [bV, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : bc} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {ac aB hs hs' : List Nat} {extra : List Nat}
    (ht : aQ u R T0 t) (hn : ∀ sx ∈ next, aE u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (bV (ac ++ aB) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bv (ac ++ aB) a b (nb o a b) ja jb, x < 2 ^ 64)
    (cW : s.length - 2 = (ac ++ aB).length) (hfit : (ac ++ aB).length + (bl ja + bl jb) ≤ k)
    (hmc : aN u t.mts t.xts m ((ac ++ aB) ++ extra))
    (hefin : (((ac ++ aB) ++ extra).map W).toFinset = (bV (ac ++ aB) a b (nb o a b) ja jb).toFinset)
    (hbr : cf u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next)
      ac aB a b (nb o a b) ja jb m hs = some hs') :
    aE u (W T0) k (bV (ac ++ aB) a b (nb o a b) ja jb).toFinset := by
  unfold cf at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons p hs1 =>
      dsimp only at hbr
      cases hp : bK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next) (ac ++ aB) a b (nb o a b) ja jb p
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs1 with
        | nil => cases hbr
        | cons h hs2 =>
          dsimp only at hbr
          cases hi : bK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next) (ac ++ aB) a b (nb o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hint_sound ht hn ho4 nk sub hi
      · exact hint_sound ht hn ho4 nk sub hp
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [cW] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : bc} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM aw kz : Nat} {ac aB hs hs' : List Nat}
    (ht : aQ u R T0 t) (hn : ∀ sx ∈ next, aE u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : bf u o)
    (hperm : (a :: b :: (ac ++ aB)).Perm s)
    (hfit : (ac ++ aB).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : aN u t.mts t.xts aw (ac ++ aB))
    (hka : aN u t.mts t.xts kaM [a]) (hkb : aN u t.mts t.xts kbM [b])
    (hkz : aN u t.mts t.xts kz [nb o a b])
    (hchk : aU u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next)
      a b (nb o a b) kaM kbM aw kz ac aB hs = some hs') :
    aE u (W T0) k (bV (ac ++ aB) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (ac ++ aB)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (bV (ac ++ aB) a b z ja jb).Nodup := by
    have n1 := cY jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((ac ++ aB).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, cY ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (ac ++ aB)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bv (ac ++ aB) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aU at hchk
  dsimp only at hchk
  have cW : s.length - 2 = (ac ++ aB).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set au := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := ae t.cuts
  set ap := ae (t.kws.map aH)
  set nx := ae next
  set m0 := Nat.lor aw kz
  cases h1 : cf u au k (s.length - 2) n0 n1 nl cuts ap t.perms nx ac aB a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : cf u au k (s.length - 2) n0 n1 nl cuts ap t.perms nx ac aB a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : cf u au k (s.length - 2) n0 n1 nl cuts ap t.perms nx ac aB a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub cW hfit (bh hkR hkz) (bG (ac ++ aB) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub cW hfit (by have h := bh (bh hkR hkz) hkb; rwa [List.append_assoc] at h) (bG (ac ++ aB) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub cW hfit (by have h := bh (bh hkR hkz) hka; rwa [List.append_assoc] at h) (bG (ac ++ aB) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub cW hfit (by have h := bh (bh hkR hkz) (bh hka hkb); rwa [List.append_assoc] at h) (bG (ac ++ aB) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : bc} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM aw o : Nat} {ja jb : Bool}
    {ac aB hs hs_out : List Nat}
    (ht : aQ u R T t) (hn : ∀ sx ∈ next, aE u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : bf u o)
    (hperm : (a :: b :: (ac ++ aB)).Perm s) (hfit : (ac ++ aB).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : aN u t.mts t.xts aw (ac ++ aB))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : bp u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next)
      s a ua va kaM b ub vb kbM aw ac aB hs = some hs_out) :
    aE u (W T) k (bV (ac ++ aB) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bQ ha) (bQ hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bp at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else aU false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next)
          a b (Nat.land a b) kaM kbM aw (Nat.land (Nat.land ua ub) (Nat.lor va vb)) ac aB hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := bM hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [aP, aP, bu, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aP, aP]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := bM hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [aP, bu, aP, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bu, bu]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else aU true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next)
          a b (Nat.land a b) kaM kbM aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ac aB hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else aU true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next)
            a b (Nat.lor a b) kaM kbM aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ac aB hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aU true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ac aB hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := bM hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aP, aP]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := bM hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bu, bu]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := bM hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@cv ua ub _ ha.1) (@cv va vb _ ha.2.1) (fun i j hi hj => by
              rw [bZ, bZ, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cQ, aP, cQ, aP]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := bM hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@cv ub ua _ hb.1) (@cv vb va _ hb.2.1) (fun i j hi hj => by
              rw [bZ, bZ, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cQ, aP, cQ, aP]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {au k aG n0 n1 nl : Nat} {cuts : List (List bA)} {ap : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs ac : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → aN u P Q prefK ac →
    goBK u au k aG n0 n1 nl cuts ap perms nx s a ua va kaM ac ws wsWs (bd ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (aw : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (ac ++ ws.map Prod.fst) ∧
      aN u P Q aw (pW ++ bW) ∧
      bp u au k aG n0 n1 nl cuts ap perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 aw pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs ac prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : bd tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), bd l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold bd; cases bd tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : bd (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold bd; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : aN u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := bh hkP hsf_cov
        cases hpk_eq : bp u au k aG n0 n1 nl cuts ap perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) ac tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨ac, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : aN u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: ac) := by
              have hc := bh (bQ hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u au k aG n0 n1 nl cuts ap perms nx s a ua va kaM (hd.1 :: ac) tl tlWs (bd tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, aw, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: ac) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, aw, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {au k aG n0 n1 nl : Nat} {cuts : List (List bA)} {ap : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs ac : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → aN u P Q prefK ac →
    goAK u au k aG n0 n1 nl cuts ap perms nx s ac ws wsWs (bd ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (aw : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (ac ++ ws.map Prod.fst) ∧
        aN u P Q aw (pW ++ bW) ∧
        bp u au k aG n0 n1 nl cuts ap perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 aw pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (aw : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (ac ++ ws.map Prod.fst) ∧
        aN u P Q aw (pW ++ bW) ∧
        bp u au k aG n0 n1 nl cuts ap perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 aw pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs ac prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : bd tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), bd l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold bd; cases bd tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : bd (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold bd; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u au k aG n0 n1 nl cuts ap perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 ac tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u au k aG n0 n1 nl cuts ap perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 ac tl tlWs (bd tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, aw, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs ac prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, aw, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, aw, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs ac prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, aw, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : aN u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: ac) := by
              have hc := bh (bQ hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u au k aG n0 n1 nl cuts ap perms nx s (hd.1 :: ac) tl tlWs (bd tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: ac) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: ac) ++ tl.map Prod.fst).Perm (ac ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, aw, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, aw, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, aw, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, aw, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : ay T R E = true) (ht : aQ u R T t)
    (hn : ∀ sx ∈ next, aE u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (bq t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next) s hs = some hs_out) :
    aE u (W T) (k + 1) (s.map W).toFinset := by
  have b := bX hB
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
      (bq t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next)
        s [] winfo s (bd winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aw hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        aN u t.mts t.xts aw (pW ++ bW) →
        bp u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next)
          s p1 u1 v1 k1 p2 u2 v2 k2 aw pW bW hs' = some hs_r →
        bf u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        aE u (W T) k (bV (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aw hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, aw, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, aw, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold bB at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (bB (s.map W) (W a) (W c) d ka kb).toFinset = (bV (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold bB bV; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold bB at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (bB (s.map W) (W a) (W c) d ka kb).toFinset = (bV (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold bB bV; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : ay T R E = true) (ht : aQ u R T t)
    (hn : ∀ sx ∈ next, aE u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    bU u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (bq t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next) Ws hs = true →
    af u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold bU at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (bq t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (ae t.cuts) (ae (t.kws.map aH)) t.perms (ae next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : bc) (n0 n1 bz M N aZ bF au : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aZ (Nat.pow 2 t.xts.length) &&
  Nat.beq bz (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq bF (bq t.xts.length t.mts.length) &&
  Nat.beq au (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def aK (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : bc)
    (n0 n1 bz M N aZ bF au : Nat) (PM QM : List Nat) (cuts : List (List bA)) (ap : List (List KwM)) : Prop :=
  ay T R E = true ∧ aQ u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aZ = Nat.pow 2 t.xts.length ∧
  bz = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  bF = bq t.xts.length t.mts.length ∧
  au = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = ae t.cuts ∧ ap = ae (t.kws.map aH)
theorem az {u R T E t n0 n1 bz M N aZ bF au PM QM} (hB : ay T R E = true) (ht : aQ u R T t)
    (hc : cfgChk t n0 n1 bz M N aZ bF au PM QM = true) :
    aK u R T E t n0 n1 bz M N aZ bF au PM QM (ae t.cuts) (ae (t.kws.map aH)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl bz M N aZ bF au PM QM cuts ap nx}
    (hs : List Nat) (hC : aK u R T E t n0 n1 bz M N aZ bF au PM QM cuts ap)
    (hI : af u T k next) (hnl : nl = next.length) (hnx : nx = ae next)
    (h : bU u T k n0 n1 nl bz aZ bF au PM QM cuts ap t.perms nx Wpart hs = true) :
    af u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match cB cs i with | some v => v | none => 0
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
def rdK (raw : Bool) (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK raw tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK raw tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK raw tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r =>
        let v := Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z
        rdK raw tab n r ((bif raw then v else get16D tab (Nat.add 585 v)) :: acc)
      | _ => (acc.reverse, [])
def aD (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK true tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK false tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def aC (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def goG : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | n + 1, o :: i :: j :: bs, acc => goG n bs ((o, i, j) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])
def goC : Nat → List Nat → List (Nat × List (Nat × Nat × Nat)) → List (Nat × List (Nat × Nat × Nat))
  | 0, _, acc => acc.reverse
  | n + 1, x :: y :: g :: bs, acc => match goG g bs [] with | (l, r) => goC n r ((Nat.add (Nat.mul 16 x) y, l) :: acc)
  | _ + 1, _, acc => acc.reverse
def bx (n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) := goC n (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def aT : List Sig := bE [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (aT.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => aT.getD i.val zero) = aT := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = aT.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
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
  | ⟨0, _⟩ => exact (aR r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (aR r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (aR r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (aR r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (aR r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (aR r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [aR]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates aT).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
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
    (heq : ((execute C.gates aT).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates aT).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : ay (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, bg g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !bg g) ∧ bk u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k aT.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := bX hB
  have goalEq : (execute C.gates aT).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (aR 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (aR 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bw; intro r; rw [cP, aR, aR]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates aT) C.output
  unfold c9 at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates aT legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold aT at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = aT.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run aT a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : ay T [0, 1, 2, 3, 4, 5] E = true) (low : bj u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬bk u (W T) k aT.toFinset := by
  intro k small run
  have nd : aT.Nodup := (bX hB).2.2.1
  have steps := list_run run aT nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (cr (bX hB).2.2.2.2.2) steps (aT.map observe) aY.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem bH (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
private lemma ct (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, bg g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [bg, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP bg = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ bg g = true ∧
      (∀ x ∈ pre, bg x = false) ∧ (∀ x ∈ post, bg x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : bg g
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
      have hz0 : gs.countP bg = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : bg x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cV (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma cK (p q : Nat) (hle : p &&& q = p) :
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
private lemma cE (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma cN (gs : List Gate) :
    gs.countP bg + gs.countP (fun q => !bg q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases bg g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : ay Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : bj true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : ay (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP bg := by
    by_contra hlt2
    have hle1 : C.gates.countP bg ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP bg) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, bg g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        bH C.gates (ct C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cK p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP bg = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [bg, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        bH pre (ct pre lgpre hpre) (x p0) (x p1) rfl (cK p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        bH pre (ct pre lgpre hpre) (x p1) (x p2) rfl (cK p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        bH pre (ct pre lgpre hpre) (x p2) (x p3) rfl (cK p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [cV, cV]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [cV, cV]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := cE g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := cE g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply bH post (ct post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := cE g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply bH post (ct post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := cN C.gates
  have lt : C.gates.countP (fun q => !bg q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : (Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 && T.testBit p0 && !(T.testBit p1)) = true)
    (hB : ay Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : bj true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : ay (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP bg := by
    by_contra hlt2
    have h0 : C.gates.countP bg = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, bg g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      bH C.gates (ct C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cK p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := cN C.gates
  have lt : C.gates.countP (fun q => !bg q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_any {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : ay Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : bj true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : ay (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := cN C.gates
  have lt : C.gates.countP (fun q => !bg q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def memQ (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ ih => bif Nat.beq x z then true else ih) l
theorem memQ_eq (z : Nat) (l : List Nat) : memQ z l = mem1 z l := by
  induction l with
  | nil => rfl
  | cons x l ih => change (bif Nat.beq x z then true else memQ z l) = (Nat.beq x z || mem1 z l); rw [ih]; cases Nat.beq x z <;> rfl
def avQ (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec false (fun x _ ih => bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else ih) P
theorem avQ_eq (d : Nat) (P : List Nat) (m : Nat) : avQ d P m = avD true d P m := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change (bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else avQ d P m) = ((Nat.beq x m || (true && Nat.beq x (Nat.xor d m))) || avD true d P m)
    rw [ih]; cases Nat.beq x m <;> cases Nat.beq x (Nat.xor d m) <;> rfl
def csQ (m d : Nat) : Bool := bif Nat.beq m 0 then true else Nat.beq m d
theorem csQ_eq (m d : Nat) : csQ m d = (Nat.beq m 0 || Nat.beq m d) := by unfold csQ; cases Nat.beq m 0 <;> rfl
def cutRestQ (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc)
    (fun v _ ih acc => bif csQ (Nat.land v d) d then ih (Nat.add acc 1) else bif avQ d P (Nat.land v d) then ih acc else none) l
theorem cutRestQ_eq (d : Nat) (P l : List Nat) : ∀ acc, cutRestQ d P l acc = bY true d P l acc := by
  induction l with
  | nil => exact fun _ => rfl
  | cons v l ih =>
    intro acc
    change (bif csQ (Nat.land v d) d then cutRestQ d P l (Nat.add acc 1) else bif avQ d P (Nat.land v d) then cutRestQ d P l acc else none) = _
    rw [ih, ih, csQ_eq, avQ_eq]; conv => rhs; unfold bY
    dsimp only
    cases h1 : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases h2 : avD true d P (Nat.land v d) <;> simp
def cutBodyQ (d L p : Nat) (P : List Nat) (k a b z : Nat) (ka kb : Bool) (s0 : Nat) : Bool :=
  bif (bif ka then (bif csQ (Nat.land a d) d then false else !(avQ d P (Nat.land a d))) else false) then false else
  bif (bif kb then (bif csQ (Nat.land b d) d then false else !(avQ d P (Nat.land b d))) else false) then false else
  bif (bif csQ (Nat.land z d) d then true else avQ d P (Nat.land z d)) then
    Nat.blt (Nat.add k p) (Nat.add L (Nat.add s0 (Nat.add (bif csQ (Nat.land z d) d then 1 else 0) (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
  else bif (bif csQ (Nat.land a d) d then true else avQ d P (Nat.land a d)) then
    bif (bif csQ (Nat.land b d) d then true else avQ d P (Nat.land b d)) then
      Nat.blt (Nat.add (Nat.add k p) 1) (Nat.add L (Nat.add s0 (Nat.add 0 (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
    else false
  else false
def cutEvalQ (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : bA) : Bool :=
  Option.rec false (fun s0 => cutBodyQ c.1 c.2.1 c.2.2.1 c.2.2.2 k a b z ka kb s0) (cutRestQ c.1 c.2.2.2 rest 0)
theorem cutEvalQ_eq (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : bA) :
    cutEvalQ k rest a b z ka kb c = cZ true k rest a b z ka kb c := by
  unfold cutEvalQ cZ; rw [cutRestQ_eq]
  cases bY true c.1 c.2.2.2 rest 0 with
  | none => rfl
  | some s0 =>
    change cutBodyQ _ _ _ _ _ _ _ _ _ _ _ = _
    unfold cutBodyQ
    simp only [csQ_eq, avQ_eq]
    cases ka <;> cases kb <;> cases (Nat.beq (Nat.land a c.1) 0 || Nat.beq (Nat.land a c.1) c.1) <;> cases (Nat.beq (Nat.land b c.1) 0 || Nat.beq (Nat.land b c.1) c.1) <;>
      cases (Nat.beq (Nat.land z c.1) 0 || Nat.beq (Nat.land z c.1) c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land a c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land b c.1) <;>
      cases avD true c.1 c.2.2.2 (Nat.land z c.1) <;> rfl
def nthQ (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ ih n => bif Nat.beq n 0 then some x else ih (Nat.sub n 1)) l
theorem nthQ_eq (l : List α) : ∀ n, nthQ l n = nth l n := by
  induction l with
  | nil => exact fun n => by cases n <;> rfl
  | cons x l ih =>
    intro n
    change (bif Nat.beq n 0 then some x else nthQ l (Nat.sub n 1)) = _
    cases n with
    | zero => rfl
    | succ n => rw [ih]; rfl
def get16Q (cs : List (List α)) (i : Nat) : Option α := Option.rec none (fun blk => nthQ blk (Nat.mod i 16)) (nthQ cs (Nat.div i 16))
theorem get16Q_eq (cs : List (List α)) (i : Nat) : get16Q cs i = cB cs i := by
  unfold get16Q cB; rw [nthQ_eq]
  cases nth cs (Nat.div i 16) with
  | none => rfl
  | some b => exact nthQ_eq b _
def hintQ (k n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16Q cuts i)
  else bK true k n0 n1 nl cuts ap perms nx rest a b z ka kb i
theorem hintQ_eq (k n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintQ k n0 n1 nl cuts ap perms nx rest a b z ka kb i = bK true k n0 n1 nl cuts ap perms nx rest a b z ka kb i := by
  unfold hintQ
  cases h : Nat.blt i n0
  · rfl
  · unfold bK; rw [h, get16Q_eq]
    change (Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (cB cuts i) : Bool) = (match cB cuts i with | some c => cZ true k rest a b z ka kb c | none => false)
    cases cB cuts i with
    | none => rfl
    | some c => exact cutEvalQ_eq ..
def appQ (l m : List Nat) : List Nat := List.rec m (fun x _ ih => x :: ih) l
theorem appQ_eq (l m : List Nat) : appQ l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons x l ih => change x :: appQ l m = x :: (l ++ m); rw [ih]
def cC (o : Option (List Nat)) (f : List Nat → Option (List Nat)) : Option (List Nat) := Option.rec none f o
def chkBrQ (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (ac aB : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  bif (bif Nat.blt k (Nat.add aG (Nat.add (bl ka) (bl kb))) then true else !(Nat.beq m au)) then some hs
  else List.rec none (fun p hs' _ => bif hintQ k n0 n1 nl cuts ap perms nx (appQ ac aB) a b z ka kb p then some (p :: hs') else
    List.rec none (fun h hs2 _ => bif hintQ k n0 n1 nl cuts ap perms nx (appQ ac aB) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none) hs') hs
theorem chkBrQ_eq (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (ac aB : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) :
    chkBrQ au k aG n0 n1 nl cuts ap perms nx ac aB a b z ka kb m hs = cf true au k aG n0 n1 nl cuts ap perms nx ac aB a b z ka kb m hs := by
  unfold chkBrQ cf
  simp only [hintQ_eq, appQ_eq]
  cases Nat.blt k (Nat.add aG (Nat.add (bl ka) (bl kb)))
  · cases Nat.beq m au
    · rfl
    · cases hs with
      | nil => rfl
      | cons p hs' =>
        change (bif bK true k n0 n1 nl cuts ap perms nx (ac ++ aB) a b z ka kb p then some (p :: hs') else _) = (if bK true k n0 n1 nl cuts ap perms nx (ac ++ aB) a b z ka kb p = true then _ else _)
        cases bK true k n0 n1 nl cuts ap perms nx (ac ++ aB) a b z ka kb p
        · cases hs' with
          | nil => rfl
          | cons h hs2 =>
            change (bif bK true k n0 n1 nl cuts ap perms nx (ac ++ aB) a b z ka kb h then _ else none) = (if bK true k n0 n1 nl cuts ap perms nx (ac ++ aB) a b z ka kb h = true then _ else none)
            cases bK true k n0 n1 nl cuts ap perms nx (ac ++ aB) a b z ka kb h <;> rfl
        · rfl
  · rfl
def chkOpQ (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM aw kz : Nat) (ac aB hs : List Nat) : Option (List Nat) :=
  cC (chkBrQ au k aG n0 n1 nl cuts ap perms nx ac aB a b z true true (Nat.lor (Nat.lor aw kz) (Nat.lor kaM kbM)) hs) fun hs1 =>
  cC (chkBrQ au k aG n0 n1 nl cuts ap perms nx ac aB a b z true false (Nat.lor (Nat.lor aw kz) kaM) hs1) fun hs2 =>
  cC (chkBrQ au k aG n0 n1 nl cuts ap perms nx ac aB a b z false true (Nat.lor (Nat.lor aw kz) kbM) hs2) fun hs3 =>
  chkBrQ au k aG n0 n1 nl cuts ap perms nx ac aB a b z false false (Nat.lor aw kz) hs3
theorem chkOpQ_eq (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM aw kz : Nat) (ac aB hs : List Nat) :
    chkOpQ au k aG n0 n1 nl cuts ap perms nx a b z kaM kbM aw kz ac aB hs = aU true au k aG n0 n1 nl cuts ap perms nx a b z kaM kbM aw kz ac aB hs := by
  unfold chkOpQ aU
  simp only [chkBrQ_eq]
  cases cf true au k aG n0 n1 nl cuts ap perms nx ac aB a b z true true (Nat.lor (Nat.lor aw kz) (Nat.lor kaM kbM)) hs with
  | none => rfl
  | some hs1 =>
    change cC (cf true au k aG n0 n1 nl cuts ap perms nx ac aB a b z true false (Nat.lor (Nat.lor aw kz) kaM) hs1) _ = _
    dsimp only
    cases cf true au k aG n0 n1 nl cuts ap perms nx ac aB a b z true false (Nat.lor (Nat.lor aw kz) kaM) hs1 with
    | none => rfl
    | some hs2 =>
      change cC (cf true au k aG n0 n1 nl cuts ap perms nx ac aB a b z false true (Nat.lor (Nat.lor aw kz) kbM) hs2) _ = _
      dsimp only
      cases cf true au k aG n0 n1 nl cuts ap perms nx ac aB a b z false true (Nat.lor (Nat.lor aw kz) kbM) hs2 with
      | none => rfl
      | some hs3 => rfl
def skipQ (z : Nat) (s : List Nat) : Bool := bif Nat.beq z 0 then true else bif Nat.beq z full then true else memQ z s
theorem skipQ_eq (z : Nat) (s : List Nat) : skipQ z s = (Nat.beq z 0 || Nat.beq z full || mem1 z s) := by
  unfold skipQ; rw [memQ_eq]; cases Nat.beq z 0 <;> cases Nat.beq z full <;> rfl
def zQ (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM aw kz : Nat) (ac aB hs : List Nat) : Option (List Nat) :=
  bif skipQ z s then some hs else chkOpQ au k aG n0 n1 nl cuts ap perms nx a b z kaM kbM aw kz ac aB hs
theorem zQ_eq (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM aw kz : Nat) (ac aB hs : List Nat) :
    zQ au k aG n0 n1 nl cuts ap perms nx s a b z kaM kbM aw kz ac aB hs =
    (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs else aU true au k aG n0 n1 nl cuts ap perms nx a b z kaM kbM aw kz ac aB hs) := by
  unfold zQ; rw [skipQ_eq, chkOpQ_eq]
  cases (Nat.beq z 0 || Nat.beq z full || mem1 z s) <;> rfl
def pairQ (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM aw : Nat) (ac aB hs : List Nat) : Option (List Nat) :=
  cC (zQ au k aG n0 n1 nl cuts ap perms nx s a b (Nat.land a b) kaM kbM aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ac aB hs) fun hs1 =>
  cC (zQ au k aG n0 n1 nl cuts ap perms nx s a b (Nat.lor a b) kaM kbM aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ac aB hs1) fun hs2 =>
  cC (zQ au k aG n0 n1 nl cuts ap perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ac aB hs2) fun hs3 =>
  zQ au k aG n0 n1 nl cuts ap perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM aw (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) ac aB hs3
theorem pairQ_eq (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM aw : Nat) (ac aB hs : List Nat) :
    pairQ au k aG n0 n1 nl cuts ap perms nx s a ua va kaM b ub vb kbM aw ac aB hs = bp true au k aG n0 n1 nl cuts ap perms nx s a ua va kaM b ub vb kbM aw ac aB hs := by
  unfold pairQ bp
  simp only [zQ_eq, Bool.cond_true]
  cases (if (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = true then some hs else aU true au k aG n0 n1 nl cuts ap perms nx a b (Nat.land a b) kaM kbM aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ac aB hs) with
  | none => rfl
  | some hs1 =>
    dsimp only [cC]
    cases (if (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = true then some hs1 else aU true au k aG n0 n1 nl cuts ap perms nx a b (Nat.lor a b) kaM kbM aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ac aB hs1) with
    | none => rfl
    | some hs2 =>
      dsimp only
      cases (if (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = true then some hs2 else aU true au k aG n0 n1 nl cuts ap perms nx a b (Nat.xor a (Nat.land a b)) kaM kbM aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ac aB hs2) with
      | none => rfl
      | some hs3 => rfl
def goBQ (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x _ ih ac bsW sfs prefK hs => List.rec (some hs) (fun _ aB _ => List.rec (some hs) (fun _ sf' _ =>
      cC (pairQ au k aG n0 n1 nl cuts ap perms nx s a ua va kaM x.1 x.2.1 x.2.2.1 x.2.2.2 (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) ac aB hs)
        fun hs' => ih (x.1 :: ac) aB sf' (Nat.lor prefK x.2.2.2) hs') sfs) bsW) bs
theorem goBQ_eq (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : ∀ (ac bsW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goBQ au k aG n0 n1 nl cuts ap perms nx s a ua va kaM bs ac bsW sfs prefK hs = goBK true au k aG n0 n1 nl cuts ap perms nx s a ua va kaM ac bs bsW sfs prefK hs := by
  induction bs with
  | nil => intro _ _ _ _ _; unfold goBK; rfl
  | cons x bs ih =>
    intro ac bsW sfs prefK hs
    obtain ⟨b, ub, vb, kbM⟩ := x
    cases bsW with
    | nil => unfold goBK; rfl
    | cons w aB =>
      cases sfs with
      | nil => unfold goBK; rfl
      | cons sf sf' =>
        change cC (pairQ au k aG n0 n1 nl cuts ap perms nx s a ua va kaM b ub vb kbM (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) ac aB hs)
          (fun hs' => goBQ au k aG n0 n1 nl cuts ap perms nx s a ua va kaM bs (b :: ac) aB sf' (Nat.lor prefK kbM) hs') = _
        have key : ∀ kR, cC (bp true au k aG n0 n1 nl cuts ap perms nx s a ua va kaM b ub vb kbM kR ac aB hs)
            (fun hs' => goBQ au k aG n0 n1 nl cuts ap perms nx s a ua va kaM bs (b :: ac) aB sf' (Nat.lor prefK kbM) hs') =
            (match bp true au k aG n0 n1 nl cuts ap perms nx s a ua va kaM b ub vb kbM kR ac aB hs with
              | none => none
              | some hs' => goBK true au k aG n0 n1 nl cuts ap perms nx s a ua va kaM (b :: ac) bs aB sf' (Nat.lor prefK kbM) hs') := by
          intro kR
          cases bp true au k aG n0 n1 nl cuts ap perms nx s a ua va kaM b ub vb kbM kR ac aB hs with
          | none => rfl
          | some hs' => exact ih ..
        rw [pairQ_eq, key]
        conv => rhs; unfold goBK
        cases sf' <;> rfl
def goAQ (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x xs ih ac asW sfs prefK hs => List.rec (some hs) (fun _ asWs _ => List.rec (some hs) (fun _ sf' _ =>
      cC (goBQ au k aG n0 n1 nl cuts ap perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 xs ac asWs sf' prefK hs)
        fun hs' => ih (x.1 :: ac) asWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) asW) as_
theorem goAQ_eq (au k aG n0 n1 nl : Nat) (cuts : List (List bA)) (ap : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : ∀ (ac asW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goAQ au k aG n0 n1 nl cuts ap perms nx s as_ ac asW sfs prefK hs = goAK true au k aG n0 n1 nl cuts ap perms nx s ac as_ asW sfs prefK hs := by
  induction as_ with
  | nil => intro _ _ _ _ _; unfold goAK; rfl
  | cons x xs ih =>
    intro ac asW sfs prefK hs
    obtain ⟨a, ua, va, kaM⟩ := x
    cases asW with
    | nil => unfold goAK; rfl
    | cons w asWs =>
      cases sfs with
      | nil => unfold goAK; rfl
      | cons sf sf' =>
        change cC (goBQ au k aG n0 n1 nl cuts ap perms nx s a ua va kaM xs ac asWs sf' prefK hs)
          (fun hs' => goAQ au k aG n0 n1 nl cuts ap perms nx s xs (a :: ac) asWs sf' (Nat.lor prefK kaM) hs') = _
        rw [goBQ_eq]; unfold goAK
        cases goBK true au k aG n0 n1 nl cuts ap perms nx s a ua va kaM ac xs asWs sf' prefK hs with
        | none => rfl
        | some hs' => exact ih ..
def stQ (T : Nat) (k n0 n1 nl bz aZ bF au : Nat) (PM QM : List Nat)
    (cuts : List (List bA)) (ap : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else goAQ au k (s.length - 2) n0 n1 nl cuts ap perms nx s (s.map (mkWI true bz aZ bF au PM QM)) [] s (bd (s.map (mkWI true bz aZ bF au PM QM))) 0 hs
theorem stQ_eq (T : Nat) (k n0 n1 nl bz aZ bF au : Nat) (PM QM : List Nat)
    (cuts : List (List bA)) (ap : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) :
    stQ T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx s hs = stOK true T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx s hs := by
  unfold stQ stOK; rw [goAQ_eq]
  cases !(asc s && !(mem1 T s)) <;> rfl
def loopQ (T k n0 n1 nl bz aZ bF au : Nat) (PM QM : List Nat)
    (cuts : List (List bA)) (ap : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true)
    (fun s _ ih hs => Option.rec false ih (stQ T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx s hs)) ss
theorem loopQ_eq (T k n0 n1 nl bz aZ bF au : Nat) (PM QM : List Nat)
    (cuts : List (List bA)) (ap : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : ∀ hs : List Nat,
    loopQ T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx ss hs = bU true T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx ss hs := by
  induction ss with
  | nil => intro _; unfold bU; rfl
  | cons s ss ih =>
    intro hs
    change (Option.rec false (fun hs' => loopQ T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx ss hs') (stQ T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx s hs) : Bool) = _
    rw [stQ_eq]; unfold bU
    cases stOK true T k n0 n1 nl bz aZ bF au PM QM cuts ap perms nx s hs with
    | none => rfl
    | some hs' => exact ih hs'
theorem aj {R T E t k next Wpart n0 n1 nl bz M N aZ bF au PM QM cuts ap nx}
    (hs : List Nat) (hC : aK true R T E t n0 n1 bz M N aZ bF au PM QM cuts ap)
    (hI : af true T k next) (hnl : nl = next.length) (hnx : nx = ae next)
    (h : loopQ T k n0 n1 nl bz aZ bF au PM QM cuts ap t.perms nx Wpart hs = true) :
    af true T (k + 1) Wpart := levelStep_fast hs hC hI hnl hnx (loopQ_eq .. ▸ h)
def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B : ay s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List aJ := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, ab true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := bx 0 []
def s0_t : bc := (s0_C.map (aX true s0_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s0_tp : aQ true s0_R s0_T s0_t := aF (aA s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := ae s0_t.cuts
def s0_K16 := ae (s0_t.kws.map aH)
theorem s0_cfg : aK true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := az s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := aC s0_W 1 [8451]
theorem s0_l_2 : af true s0_T 2 s0_d_2 := aj (nl := 0) (nx := []) (aD s0_P_2 0 []) s0_cfg (ak true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : bj true s0_R s0_T 3 := aq s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : ay s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List aJ := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, ab true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := bx 0 []
def s1_t : bc := (s1_C.map (aX true s1_Z),[],[[]],[2,5,7],[1,4,6])
set_option maxRecDepth 100000 in
theorem s1_tp : aQ true s1_R s1_T s1_t := aF (aA s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,32,128]
def s1_QM : List Nat := [2,16,64]
def s1_C16 := ae s1_t.cuts
def s1_K16 := ae (s1_t.kws.map aH)
theorem s1_cfg : aK true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := az s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_2 : List (List Nat) := []
def s1_d_2 : List (List Nat) := aC s1_W 1 [8451]
theorem s1_l_2 : af true s1_T 2 s1_d_2 := aj (nl := 0) (nx := []) (aD s1_P_2 0 []) s1_cfg (ak true s1_T 1) rfl rfl (by decide +kernel)
theorem s1_L : bj true s1_R s1_T 3 := aq s1_B s1_l_2 (by decide +kernel)
def s2_T : Nat := 7378697629483820646
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s2_B : ay s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List aJ := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, ab true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := bx 0 []
def s2_t : bc := (s2_C.map (aX true s2_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s2_tp : aQ true s2_R s2_T s2_t := aF (aA s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
def s2_C16 := ae s2_t.cuts
def s2_K16 := ae (s2_t.kws.map aH)
theorem s2_cfg : aK true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 5 15 s2_PM s2_QM s2_C16 s2_K16 := az s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s2_P_2 : List (List Nat) := []
def s2_d_2 : List (List Nat) := aC s2_W 1 [258]
theorem s2_l_2 : af true s2_T 2 s2_d_2 := aj (nl := 0) (nx := []) (aD s2_P_2 0 []) s2_cfg (ak true s2_T 1) rfl rfl (by decide +kernel)
theorem s2_L : bj true s2_R s2_T 3 := aq s2_B s2_l_2 (by decide +kernel)
def s3_T : Nat := 2011450875878972394
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s3_B : ay s3_T s3_R s3_E = true := by decide +kernel
theorem s3_s_0 : ab true s3_R s3_T (52428,3,[0,2,3],false) := ad (w := 2) s3_B s0_B s0_L (by decide +kernel)
theorem s3_s_1 : ab true s3_R s3_T (65280,3,[2,1,0],true) := ad (w := 8) s3_B s1_B s1_L (by decide +kernel)
theorem s3_s_2 : ab true s3_R s3_T (12336,3,[0,3],false) := ad (w := 4) s3_B s2_B s2_L (by decide +kernel)
theorem s3_s_3 : ab true s3_R s3_T (20560,3,[1,3],false) := ad (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List aJ := [(52428,3,[0,2,3],false),(65280,3,[2,1,0],true),(12336,3,[0,3],false),(20560,3,[1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, ab true s3_R s3_T s := by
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
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := bx 4 [1099511758896]
def s3_t : bc := (s3_C.map (aX true s3_Z),[],[[]],[1,3,5,6,7,8,9,11,12],[0,2,4,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s3_tp : aQ true s3_R s3_T s3_t := aF (aA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64,128,256,512,2048,4096]
def s3_QM : List Nat := [1,4,16,1024,8192,16384,32768]
def s3_C16 := ae s3_t.cuts
def s3_K16 := ae (s3_t.kws.map aH)
theorem s3_cfg : aK true s3_R s3_T s3_E s3_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s3_PM s3_QM s3_C16 s3_K16 := az s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xeeeeeeeeeeeeeeee,0xe0e0e0e0e0e0e0e0,0xee00ee00ee00ee00,0x5500550055005500,0xa0f0a0f0a0f0a0f0,0xeaeaeaeaeaeaeaea,0xee00ee00ee00ee,0x5544554455445544,0xf0c0f0c0f0c0f0c0,0xbbaabbaabbaabbaa,0x4444444444444444,0xffaaffaaffaaffaa],[0xffccffccffccffcc,0x3300330033003300,0xf000f000f000f000,0xf000f000f000f0]]
def s3_P_3 : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := aC s3_W 2 [434127505748]
theorem s3_l_3 : af true s3_T 3 s3_d_3 := aj (nl := 0) (nx := []) (aD s3_P_3 1 [0]) s3_cfg (ak true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := ae s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := by decide +kernel
def s3_P_4 : List (List Nat) := [[0,1,2,5,4]]
def s3_d_4 : List (List Nat) := aC s3_W 10 [0x451403621505214,0x8750341195034615,0x4032129502184021,3455591659809]
theorem s3_l_4 : af true s3_T 4 s3_d_4 := aj (nl := 2) (nx := s3_x_3) (aD s3_P_4 15 [9324074178318352]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := ae s3_d_4
theorem s3_n_4 : 10 = s3_d_4.length := by decide +kernel
def s3_P_5 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s3_d_5 : List (List Nat) := aC s3_W 9 [0x3159403414034215,0x1503217569032150,0x9215032189579032,13449646137]
theorem s3_l_5 : af true s3_T 5 s3_d_5 := aj (nl := 10) (nx := s3_x_4) (aD s3_P_5 71 [0x7601235402121010,0x1302313030101082,81128569144668178,0xf21c00f2123b00f2,0x303101212120d00,200753]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := ae s3_d_5
theorem s3_n_5 : 9 = s3_d_5.length := by decide +kernel
def s3_P_6 : List (List Nat) := [[0,1,4,5,6,7,8,9,10]]
def s3_d_6 : List (List Nat) := aC s3_W 1 [12820]
theorem s3_l_6 : af true s3_T 6 s3_d_6 := aj (nl := 9) (nx := s3_x_5) (aD s3_P_6 13 [0xfb00f87165041320,3072]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
theorem s3_L : bj true s3_R s3_T 7 := aq s3_B s3_l_6 (by decide +kernel)
def s4_T : Nat := 7668058320836127338
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s4_B : ay s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : ab true s4_R s4_T (204,3,[0,2],false) := ad (w := 2) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List aJ := [(204,3,[0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, ab true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s4_t : bc := (s4_C.map (aX true s4_Z),[],[[]],[3,5,6],[2,4,7])
set_option maxRecDepth 100000 in
theorem s4_tp : aQ true s4_R s4_T s4_t := aF (aA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,64]
def s4_QM : List Nat := [4,16,128]
def s4_C16 := ae s4_t.cuts
def s4_K16 := ae (s4_t.kws.map aH)
theorem s4_cfg : aK true s4_R s4_T s4_E s4_t 1 1 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := az s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P_3 : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := aC s4_W 1 [8451]
theorem s4_l_3 : af true s4_T 3 s4_d_3 := aj (nl := 0) (nx := []) (aD s4_P_3 1 [0]) s4_cfg (ak true s4_T 2) rfl rfl (by decide +kernel)
theorem s4_L : bj true s4_R s4_T 4 := aq s4_B s4_l_3 (by decide +kernel)
def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B : ay s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : ab true s5_R s5_T (85,3,[1,2],false) := ad (w := 0) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List aJ := [(85,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, ab true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s5_t : bc := (s5_C.map (aX true s5_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 100000 in
theorem s5_tp : aQ true s5_R s5_T s5_t := aF (aA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,128]
def s5_C16 := ae s5_t.cuts
def s5_K16 := ae (s5_t.kws.map aH)
theorem s5_cfg : aK true s5_R s5_T s5_E s5_t 1 1 3 5 2 4 341 1023 s5_PM s5_QM s5_C16 s5_K16 := az s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_3 : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := aC s5_W 1 [8451]
theorem s5_l_3 : af true s5_T 3 s5_d_3 := aj (nl := 0) (nx := []) (aD s5_P_3 1 [0]) s5_cfg (ak true s5_T 2) rfl rfl (by decide +kernel)
theorem s5_L : bj true s5_R s5_T 4 := aq s5_B s5_l_3 (by decide +kernel)
def s6_T : Nat := 4389950722111454444
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s6_B : ay s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : ab true s6_R s6_T (21845,4,[1,2,3],false) := ad (w := 0) s6_B s4_B s4_L (by decide +kernel)
theorem s6_s_1 : ab true s6_R s6_T (61680,4,[0,1,3],false) := ad (w := 4) s6_B s5_B s5_L (by decide +kernel)
theorem s6_s_2 : ab true s6_R s6_T (43520,3,[1,2],false) := ad (w := 9) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List aJ := [(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(43520,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, ab true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := bx 3 [65568]
def s6_t : bc := (s6_C.map (aX true s6_Z),[],[[]],[5,6,7,10,11,12],[1,4,9,14,15])
set_option maxRecDepth 100000 in
theorem s6_tp : aQ true s6_R s6_T s6_t := aF (aA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [32,64,128,1024,2048,4096]
def s6_QM : List Nat := [2,16,512,16384,32768]
def s6_C16 := ae s6_t.cuts
def s6_K16 := ae (s6_t.kws.map aH)
theorem s6_cfg : aK true s6_R s6_T s6_E s6_t 3 3 31 6 5 32 34636833 1073741823 s6_PM s6_QM s6_C16 s6_K16 := az s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s6_P_5 : List (List Nat) := [[0,1,2]]
def s6_d_5 : List (List Nat) := aC s6_W 1 [205060]
theorem s6_l_5 : af true s6_T 5 s6_d_5 := aj (nl := 0) (nx := []) (aD s6_P_5 6 [1052704]) s6_cfg (ak true s6_T 4) rfl rfl (by decide +kernel)
theorem s6_L : bj true s6_R s6_T 6 := aq s6_B s6_l_5 (by decide +kernel)
def s7_T : Nat := 7957419012188434030
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s7_B : ay s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : ab true s7_R s7_T (240,3,[0,1],false) := ad (w := 4) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List aJ := [(240,3,[0,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, ab true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s7_t : bc := (s7_C.map (aX true s7_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 100000 in
theorem s7_tp : aQ true s7_R s7_T s7_t := aF (aA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64]
def s7_QM : List Nat := [1,128]
def s7_C16 := ae s7_t.cuts
def s7_K16 := ae (s7_t.kws.map aH)
theorem s7_cfg : aK true s7_R s7_T s7_E s7_t 1 1 3 5 2 4 341 1023 s7_PM s7_QM s7_C16 s7_K16 := az s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s7_P_3 : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := aC s7_W 1 [8451]
theorem s7_l_3 : af true s7_T 3 s7_d_3 := aj (nl := 0) (nx := []) (aD s7_P_3 1 [0]) s7_cfg (ak true s7_T 2) rfl rfl (by decide +kernel)
theorem s7_L : bj true s7_R s7_T 4 := aq s7_B s7_l_3 (by decide +kernel)
def s8_T : Nat := 9404222468949967490
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s8_B : ay s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : ab true s8_R s8_T (170,3,[1,2],true) := ad (w := 1) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List aJ := [(170,3,[1,2],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, ab true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s8_t : bc := (s8_C.map (aX true s8_Z),[],[[]],[1,7],[0,3,5,6])
set_option maxRecDepth 100000 in
theorem s8_tp : aQ true s8_R s8_T s8_t := aF (aA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,128]
def s8_QM : List Nat := [1,8,32,64]
def s8_C16 := ae s8_t.cuts
def s8_K16 := ae (s8_t.kws.map aH)
theorem s8_cfg : aK true s8_R s8_T s8_E s8_t 1 1 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := az s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s8_P_3 : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := aC s8_W 1 [8451]
theorem s8_l_3 : af true s8_T 3 s8_d_3 := aj (nl := 0) (nx := []) (aD s8_P_3 1 [0]) s8_cfg (ak true s8_T 2) rfl rfl (by decide +kernel)
theorem s8_L : bj true s8_R s8_T 4 := aq s8_B s8_l_3 (by decide +kernel)
def s9_T : Nat := 7695080330923502282
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s9_B : ay s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : ab true s9_R s9_T (52428,4,[0,2,3],false) := ad (w := 2) s9_B s7_B s7_L (by decide +kernel)
theorem s9_s_1 : ab true s9_R s9_T (61680,4,[1,0,3],false) := ad (w := 4) s9_B s4_B s4_L (by decide +kernel)
theorem s9_s_2 : ab true s9_R s9_T (43690,4,[2,1,3],true) := ad (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List aJ := [(52428,4,[0,2,3],false),(61680,4,[1,0,3],false),(43690,4,[2,1,3],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, ab true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := bx 3 [65568]
def s9_t : bc := (s9_C.map (aX true s9_Z),[],[[]],[1,3,7,13,14],[2,5,10,12,15])
set_option maxRecDepth 100000 in
theorem s9_tp : aQ true s9_R s9_T s9_t := aF (aA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,8192,16384]
def s9_QM : List Nat := [4,32,1024,4096,32768]
def s9_C16 := ae s9_t.cuts
def s9_K16 := ae (s9_t.kws.map aH)
theorem s9_cfg : aK true s9_R s9_T s9_E s9_t 3 3 31 5 5 32 1082401 33554431 s9_PM s9_QM s9_C16 s9_K16 := az s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P_5 : List (List Nat) := [[1,0,2]]
def s9_d_5 : List (List Nat) := aC s9_W 1 [205060]
theorem s9_l_5 : af true s9_T 5 s9_d_5 := aj (nl := 0) (nx := []) (aD s9_P_5 4 [513]) s9_cfg (ak true s9_T 4) rfl rfl (by decide +kernel)
theorem s9_L : bj true s9_R s9_T 6 := aq s9_B s9_l_5 (by decide +kernel)
def s10_T : Nat := 11074520467475831216
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem s10_B : ay s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : ab true s10_R s10_T (13107,3,[2,3,0],false) := ad (w := 0) s10_B s0_B s0_L (by decide +kernel)
theorem s10_s_1 : ab true s10_R s10_T (43690,3,[1,2,3],false) := ad (w := 1) s10_B s1_B s1_L (by decide +kernel)
theorem s10_s_2 : ab true s10_R s10_T (3840,3,[0,1],true) := ad (w := 8) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List aJ := [(13107,3,[2,3,0],false),(43690,3,[1,2,3],false),(3840,3,[0,1],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, ab true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := bx 3 [268435488]
def s10_t : bc := (s10_C.map (aX true s10_Z),[],[[]],[4,5,7,8,11,12,15],[0,1,3,6,10,13])
set_option maxRecDepth 100000 in
theorem s10_tp : aQ true s10_R s10_T s10_t := aF (aA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,128,256,2048,4096,32768]
def s10_QM : List Nat := [1,2,8,64,1024,8192]
def s10_C16 := ae s10_t.cuts
def s10_K16 := ae (s10_t.kws.map aH)
theorem s10_cfg : aK true s10_R s10_T s10_E s10_t 3 3 63 7 6 64 69810262081 4398046511103 s10_PM s10_QM s10_C16 s10_K16 := az s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x2222222222222222]]
def s10_P_4 : List (List Nat) := [[1]]
def s10_d_4 : List (List Nat) := aC s10_W 1 [3280965]
theorem s10_l_4 : af true s10_T 4 s10_d_4 := aj (nl := 0) (nx := []) (aD s10_P_4 1 [0]) s10_cfg (ak true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := ae s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[1,2,3,0]]
def s10_d_5 : List (List Nat) := aC s10_W 1 [205060]
theorem s10_l_5 : af true s10_T 5 s10_d_5 := aj (nl := 1) (nx := s10_x_4) (aD s10_P_5 4 [12816]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
theorem s10_L : bj true s10_R s10_T 6 := aq s10_B s10_l_5 (by decide +kernel)
def s11_T : Nat := 2170205185142300190
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s11_B : ay s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : ab true s11_R s11_T (85,3,[1,2],false) := ad (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List aJ := [(85,3,[1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, ab true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s11_t : bc := (s11_C.map (aX true s11_Z),[],[[]],[1,2,4],[0,5,6])
set_option maxRecDepth 100000 in
theorem s11_tp : aQ true s11_R s11_T s11_t := aF (aA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,16]
def s11_QM : List Nat := [1,32,64]
def s11_C16 := ae s11_t.cuts
def s11_K16 := ae (s11_t.kws.map aH)
theorem s11_cfg : aK true s11_R s11_T s11_E s11_t 1 1 7 3 3 8 73 511 s11_PM s11_QM s11_C16 s11_K16 := az s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P_3 : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := aC s11_W 1 [8451]
theorem s11_l_3 : af true s11_T 3 s11_d_3 := aj (nl := 0) (nx := []) (aD s11_P_3 1 [0]) s11_cfg (ak true s11_T 2) rfl rfl (by decide +kernel)
theorem s11_L : bj true s11_R s11_T 4 := aq s11_B s11_l_3 (by decide +kernel)
def s12_T : Nat := 2232130624925867770
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s12_B : ay s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : ab true s12_R s12_T (52428,4,[0,2,3],false) := ad (w := 2) s12_B s5_B s5_L (by decide +kernel)
theorem s12_s_1 : ab true s12_R s12_T (21845,4,[2,1,3],false) := ad (w := 0) s12_B s4_B s4_L (by decide +kernel)
theorem s12_s_2 : ab true s12_R s12_T (65280,4,[0,1,2],false) := ad (w := 8) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List aJ := [(52428,4,[0,2,3],false),(21845,4,[2,1,3],false),(65280,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, ab true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := bx 3 [131088]
def s12_t : bc := (s12_C.map (aX true s12_Z),[],[[]],[3,5,6,9,10,12],[2,8,13,14])
set_option maxRecDepth 100000 in
theorem s12_tp : aQ true s12_R s12_T s12_t := aF (aA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64,512,1024,4096]
def s12_QM : List Nat := [4,256,8192,16384]
def s12_C16 := ae s12_t.cuts
def s12_K16 := ae (s12_t.kws.map aH)
theorem s12_cfg : aK true s12_R s12_T s12_E s12_t 3 3 15 6 4 16 1118481 16777215 s12_PM s12_QM s12_C16 s12_K16 := az s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P_5 : List (List Nat) := [[0,2,1]]
def s12_d_5 : List (List Nat) := aC s12_W 1 [205060]
theorem s12_l_5 : af true s12_T 5 s12_d_5 := aj (nl := 0) (nx := []) (aD s12_P_5 3 [528]) s12_cfg (ak true s12_T 4) rfl rfl (by decide +kernel)
theorem s12_L : bj true s12_R s12_T 6 := aq s12_B s12_l_5 (by decide +kernel)
def s13_T : Nat := 2011685990978744768
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
theorem s13_B : ay s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : ab true s13_R s13_T (4294901760,7,[0,1,2,3],false) := ad (w := 16) s13_B s3_B s3_L (by decide +kernel)
theorem s13_s_1 : ab true s13_R s13_T (2863311530,6,[1,4,2,3],false) := ad (w := 1) s13_B s6_B s6_L (by decide +kernel)
theorem s13_s_2 : ab true s13_R s13_T (858993459,6,[3,4,0,2],false) := ad (w := 0) s13_B s9_B s9_L (by decide +kernel)
theorem s13_s_3 : ab true s13_R s13_T (4278255360,6,[4,2,1,0],true) := ad (w := 8) s13_B s10_B s10_L (by decide +kernel)
theorem s13_s_4 : ab true s13_R s13_T (4042322160,6,[1,0,3,4],false) := ad (w := 4) s13_B s12_B s12_L (by decide +kernel)
theorem s13_s_5 : ab true s13_R s13_T (4278190080,3,[2,1,0],true) := ad (w := 24) s13_B s1_B s1_L (by decide +kernel)
theorem s13_s_6 : ab true s13_R s13_T (50529027,3,[4,3,0],false) := ad (w := 0) s13_B s1_B s1_L (by decide +kernel)
theorem s13_s_7 : ab true s13_R s13_T (3435921408,3,[0,2,3],false) := ad (w := 18) s13_B s0_B s0_L (by decide +kernel)
theorem s13_s_8 : ab true s13_R s13_T (21845,3,[2,3,1],false) := ad (w := 0) s13_B s1_B s1_L (by decide +kernel)
theorem s13_s_9 : ab true s13_R s13_T (251662080,3,[1,0,4],true) := ad (w := 8) s13_B s0_B s0_L (by decide +kernel)
theorem s13_s_10 : ab true s13_R s13_T (2281736192,3,[2,4],false) := ad (w := 11) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_11 : ab true s13_R s13_T (808452096,3,[0,3],false) := ad (w := 20) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_12 : ab true s13_R s13_T (538976288,3,[3,4],false) := ad (w := 5) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_13 : ab true s13_R s13_T (1347420160,3,[1,3],false) := ad (w := 20) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_14 : ab true s13_R s13_T (570434048,3,[2,4],false) := ad (w := 9) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List aJ := [(4294901760,7,[0,1,2,3],false),(2863311530,6,[1,4,2,3],false),(858993459,6,[3,4,0,2],false),(4278255360,6,[4,2,1,0],true),(4042322160,6,[1,0,3,4],false),(4278190080,3,[2,1,0],true),(50529027,3,[4,3,0],false),(3435921408,3,[0,2,3],false),(21845,3,[2,3,1],false),(251662080,3,[1,0,4],true),(2281736192,3,[2,4],false),(808452096,3,[0,3],false),(538976288,3,[3,4],false),(1347420160,3,[1,3],false),(570434048,3,[2,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, ab true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := bx 29 [0xe00c00b00a00d0,0x6001004009008003,88175695364608,0x3100101100313100,0x7032210010213030,0x2003011003111000,0x1200103100420311,0x43010120042010,0x4223032004033112]
def s13_t : bc := (s13_C.map (aX true s13_Z),[],[[]],[6,7,8,12,13,14,15,17,19,21,22,23,24,25,27,28],[0,1,2,3,4,5,9,10,11,16,18,20,26,29,30,31])
set_option maxRecDepth 100000 in
theorem s13_tp : aQ true s13_R s13_T s13_t := aF (aA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [64,128,256,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,16777216,33554432,134217728,268435456]
def s13_QM : List Nat := [1,2,4,8,16,32,512,1024,2048,65536,262144,1048576,67108864,536870912,1073741824,2147483648]
def s13_C16 := ae s13_t.cuts
def s13_K16 := ae (s13_t.kws.map aH)
theorem s13_cfg : aK true s13_R s13_T s13_E s13_t 29 29 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s13_PM s13_QM s13_C16 s13_K16 := az s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xaaaa0000aaaa0000,0xff000000ff000000,0xf000f000f000f000,0xeeeeeeeeeeeeeeee,0x3300330033003300,0xf0c0f0c0f0c0f0c0,0xffccffccffccffcc,0xf0f0f000f0f0f0,0x5500550055005500,0xf0f00000f0f00000,0xf0000000f0000000],[0xf500f500f500f500,0xfff00000fff0000,0xeeee0000eeee0000,0xeecceecceecceecc,0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a,0xeeeecccceeeecccc,0x5500ff005500ff00,0xa0a0a0a0a0a0a0a0,0xaaa0aaa0aaa0aaa,0xe0c0e0c0e0c0e0c0,0xe0e0e0e0e0e0e0e0,0x3030303030303030,0xfaaaf000faaaf000,0x4444444444444444,0x2222222222222222],[0xa2a0a2a0a2a0a2a,0xfcccfcccfcccfccc,0x4444cccc4444cccc,0x5555000055550000,0xaa00aa00aa00aa00,0xfaeaf0c0faeaf0c0,0x5544ffcc5544ffcc,0xf000f000f000f0,0xf0c00000f0c00000,0xcececececececece,0xfaaafaaafaaafaaa,0xaaaaaa00aaaaaa,0xf000ff00f000ff00,0xaaff0000aaff0000,0xffccccccffcccccc,0xfafafafafafafafa],[0x1100ff001100ff00,0xee00ee00ee00ee00,0xf3f00000f3f0000,0xf5000000f5000000,0x2a2a2a2a2a2a2a2a,0xfafa0000fafa0000,0xff000000ff0000,0xffaa0000ffaa0000,0xcccc0000cccc0000,0xc0c0c0c0c0c0c0c,0xaa000000aa000000,0xf000f000f000f00,0xcc00cc00cc00cc00,0xee0e0e0eee0e0e0e,0xe0e0e0e0e0e0e0e,0xfaaa0000faaa0000],[0xcc00cc00cc00cc,0x44cc44cc44cc44cc,0xffaaffaaffaaffaa,0xff0f0000ff0f0000,0xf300f300f300f300,0xf0f00000f0f0000,0x3000300030003000,0x3300000033000000,0xe0c00000e0c00000,0xeeeeee00eeeeee,0xaaee00ccaaee00cc,0xeee0eee0eee0eee,0xe0e0c0c0e0e0c0c0,0xeecc0000eecc0000,0xa0f000f0a0f000f0,0xf0c0c0c0f0c0c0c0],[0x50f0f00050f0f0,0x7700770077007700,0xe0e00000e0e00000,0xbb00bb00bb00bb00,0xc0c0f0f0c0c0f0f0,0xaff00000aff0000,0xa0f0a0f0a0f0a0f0,0x5050f0f05050f0f0,0xffaaaaaaffaaaaaa,0xeaeaeaeaeaeaeaea,0x3f003f003f003f00,0xccc0ccc0ccc0ccc,0xcccccc00cccccc,0xa000a000a000a000,0x5000500050005000,0x5500000055000000],[0x8888888888888888,0x3333000033330000,0x5050505050505050,0xeaeae0c0eaeae0c0,0xa2a00000a2a0000,0xeeeeeee0eeeeeee,0xf5d50000f5d50000,0xa2aaaaa0a2aaaaa,0xafafafa0afafafa,0xf5c4f5c4f5c4f5c4,0xeaeac0c0eaeac0c0,0xfafafa00fafafa,0x3100310031003100,0x1f3f00001f3f0000,0x30f0f00030f0f0,0xaafafafaaafafafa],[0xfcccffccfcccffcc,0xe000e000e000e000,0xee000000ee000000,0x1010f0f01010f0f0,0xdd00dd00dd00dd00,0xbbbb0000bbbb0000,0xeccceccceccceccc,0x5f005f005f005f00,0xa0a00000a0a00000,0xfa00fa00fa00fa00,0xfa000000fa000000,0xc4c4c4c4c4c4c4c4,0xafaf0000afaf0000,0xeecccccceecccccc,0xf0a00000f0a00000,0xddccddccddccddcc],[0x5000f0f05000f0f0,0x5000f0005000f000,0xffaaff00ffaaff00,0xffcc0000ffcc0000,0xff330000ff330000,0x3f3f00003f3f0000,0xf3000000f3000000,0xcfff0000cfff0000,0xc0f0f0f0c0f0f0f0,0xf000f0f0f000f0f0,0x3300ff003300ff00,0xc000c000c000c000,0xf0ff0000f0ff0000,0xa0f0f0f0a0f0f0f0,0xcc000000cc000000,0xfff0f0f0fff0f0f0],[0xf0000000f000000,0xfcfcfcfcfcfcfcfc,0x3330333033303330,0x1fff00001fff0000,0x1f00ff001f00ff00,0xef000f00ef000f00,0x10f0f0f010f0f0f0,0xe0f000f0e0f000f0,0xe000eeeee000eeee,0x5f7f00005f7f0000,0xa080aaaaa080aaaa,0x55ccffcc55ccffcc,0x5aaa5aaa5aaa5aaa,0x3ccc3ccc3ccc3ccc,0x55aaaaaa55aaaaaa,0x33cccccc33cccccc],[0xff0f0f00ff0f0f0,0xaafa0000aafa0000,0xb000b000b000b000,0xbb000000bb000000,0xf444f444f444f444,0xff444444ff444444,0xecec0000ecec0000,0xa0ff0000a0ff0000,0xececccccececcccc,0x5f00ff005f00ff00,0xfdccfdccfdccfdcc,0xff0a0a0aff0a0a0a,0xaff0a0a0aff0a0a,0x5000ff005000ff00,0xe0c0e0c0e0c0e0c,0xa0f00000a0f00000],[0xaafa00f0aafa00f0,0x3f0000003f000000,0xffc0c0c0ffc0c0c0,0xfc000000fc000000,0xfcfcfc00fcfcfc,0xff0c0c0cff0c0c0c,0x3000ff003000ff00,0xa080a080a080a080,0xf0c0ffccf0c0ffcc,0x3f0f00003f0f0000,0x3000f0f03000f0f0,0x3000f0003000f000,0xfcccf000fcccf000,0x2a2a0a0a2a2a0a0a,0x3f000f003f000f00,0x4ccc4ccc4ccc4ccc],[0xafff0000afff0000,0xeaaaeaaaeaaaeaaa,0x2aaa2aaa2aaa2aaa,0xfccc0000fccc0000,0xcfffcccccfffcccc,0xeeceeeceeeceeece,0xf5005500f5005500,0x3000330030003300,0x44cccccc44cccccc,0xf5f0f0f0f5f0f0f0,0x7070707070707070,0x7777000077770000,0x2020202020202020,0xd0d0d0d0d0d0d0d0,0x2200220022002200,0x2222000022220000],[0xdddd0000dddd0000,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x5f5f00005f5f0000,0x3232323232323232,0xff0aff0aff0aff0a,0xf5f50000f5f50000,0xdcdcdcdcdcdcdcdc,0xaf00af00af00af00,0x50f050f050f050f0,0x55ff000055ff0000,0x3322332233223322,0xf0a0f0a0f0a0f0a0,0xcceecceecceeccee,0xf050f050f050f050,0xff550000ff550000],[0xddddccccddddcccc,0xa0a0f0f0a0a0f0f0,0xaa00ff00aa00ff00,0xa8a8a8a8a8a8a8a8,0xfc00fc00fc00fc00,0xfcfc0000fcfc0000,0xa2a2a2a2a2a2a2a2,0xff0cff0cff0cff0c,0xf3f30000f3f30000,0x8a8a8a8a8a8a8a8a,0xcf00cf00cf00cf00,0x3030000030300000,0xcfcf0000cfcf0000,0x22aa22aa22aa22aa,0x30f030f030f030f0,0x33ff000033ff0000],[0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c,0xaa22aa22aa22aa22,0xf030f030f030f030,0x88aa88aa88aa88aa,0xc0f0c0f0c0f0c0f0,0xccff0000ccff0000,0x2222aaaa2222aaaa,0x3030f0f03030f0f0,0x8888aaaa8888aaaa,0xcc00ff00cc00ff00,0xaaa0aaa0aaa0aaa0,0xccc0ccc0ccc0ccc0,0xfff00000fff00000,0xaa0aaa0aaa0aaa0a,0xccfcccfcccfcccfc],[0xa0aaa0aaa0aaa0aa,0xcfcccfcccfcccfcc,0xa0aaaaa0a0aaaaa,0xfcfcccccfcfccccc,0xf0000000f00000,0xf00ff000f00ff00,0xa0a0aaaaa0a0aaaa,0xcfcfcccccfcfcccc,0xaa00aaaaaa00aaaa,0xccffccccccffcccc,0xaa00aa00aa00aa,0xfff0fff0fff0fff0]]
def s13_P_3 : List (List Nat) := [[2]]
def s13_d_3 : List (List Nat) := aC s13_W 4 [0x541cafa841ca5984,7487802971426892]
theorem s13_l_3 : af true s13_T 3 s13_d_3 := aj (nl := 0) (nx := []) (aD s13_P_3 1 [0]) s13_cfg (ak true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := ae s13_d_3
theorem s13_n_3 : 4 = s13_d_3.length := by decide +kernel
def s13_P_4 : List (List Nat) := [[30,31,29,0,32,3,1]]
def s13_d_4 : List (List Nat) := aC s13_W 26 [0x6085da5035e900d5,0x5290698552078da5,0x851591985521ca08,0x521198b1d521ca19,0x529085395119fa85,0xa5104c3551035c1d,0x21d1d19852791987,0x2904c4521198e1d5,0x7935394179353952,0x9a1d1a5135f1d395,0x34951a91afc5521a,0x34957354939564a0,0x3451ca593454a069,117498]
theorem s13_l_4 : af true s13_T 4 s13_d_4 := aj (nl := 4) (nx := s13_x_3) (aD s13_P_4 14 [620554877993042]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := ae s13_d_4
theorem s13_n_4 : 26 = s13_d_4.length := by decide +kernel
def s13_P_5 : List (List Nat) := [[1,0,2,4,6,32,3,51,34,36,38,45,46]]
def s13_d_5 : List (List Nat) := aC s13_W 117 [0xd999c952102d085,0x35e96109937bc961,0x12d560835e96208b,0x8da521085da62108,0x1985622907856210,0x598562119855210,0x810d562960855291,0x98b35616355c5210,0x520d6214a0836105,0xd5106983562103,0x80a6108353961035,0x9622906984622907,0x2101987a62290848,0x11987a5215919846,0x9849b62119fa8462,0x30a5229084396211,0x4d6212a34896212a,0x6207347b6212a34a,0x9934b4d610993439,0xd4d610c4d9934610,0x1099e4d346109934,0x79930a60799347b6,0x34c1d6109930a510,0xc346210f4d346210,0xd5211945a9b62104,0x3561600b55103522,0x5516790356179ab0,0x3962791934567903,0x5527934395217934,0x279b9432d579ab03,0x5c939521d930dc95,0x37a52134f1d39613,0x55211a3442d6211a,0x510a940d5521a91a,0x621a91a7a5160a95,0x1a442d621a91afc4,0x4961034b439621a9,0x6106935496214a03,0x24a0734966073549,0x3549396076935496,0xde9627344939610,0xa621b073e9627345,0x5620734da660345d,0x621ca03462906934,0x1ca1934615919345,0x357a6211934b1d62,0x396119fa34562119,0x61034552d6290345,0x35092b606934509,0x693460345093966,0x34614a6c034614a,0x39611b069356164a,0x610362d539617345,0x93405d627b940989,0x34627919347a6211,0x11934e1d621d1d19,0x425d621193415d62,0x8966034098962603,0x2d03b409628a0409,0x409625b069409627,0xd6210335d526060d,0x210445d516c73470,0x210355d513489395,0x213475d5210465d5,69665112982]
theorem s13_l_5 : af true s13_T 5 s13_d_5 := aj (nl := 26) (nx := s13_x_4) (aD s13_P_5 194 [0xf131316d10f1020,0xf10f2410ff10f0e1,0x9320f2410f8120f5,0x28510410f520f00,0xf5361212195e10f,0x219820fd10f30272,0x20f09920f0a00f85,0x2c20f09520fb20fa,0x720f016010404619,0x29292101c20f820f,0x3912429020139421,0x1f20f01020139424,72605216361648786,72340173642334991,0x30f1230f0130f101,0x717430f01430f702,0x120f5f10f1e10f07,0xf320f8530f530f0,0x20f630f020092363,0x7230f1430f232195,0x30a20f920f30210f,0xf210fa00f20b20f2,0xa00f700f160700]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := ae s13_d_5
theorem s13_n_5 : 117 = s13_d_5.length := by decide +kernel
def s13_P_6 : List (List Nat) := [[1,0,2,4,7,6,3,10,18,20,13,47,51,98,17,108],[23,117,37,40,41,80,99,103,124,12,133,141]]
def s13_d_6_0 : List (List Nat) := aC s13_W 175 [0x3480d62073480d6,0xa3c95229108c9626,0x859a610993c95212,0xb956210835e97210,0x856210853a62108,0x55c5210857c62291,0x783572108b356213,0x835610598356210,0x210a9452108bb516,0x2101984622907846,0x2910598472119845,0x82d346229608462,0x2a34621090d34621,0xa34721592a346217,0x6212a82d34621602,0x162a346212a90d34,0x92d346216345c62,0xa2d6210598b34721,0x347210347b621034,0x6105999346210799,0x610d999451609934,0x934a2d6109990d34,0x7b6109992d346109,0xa710799346109934,0x7210830a62107830,0x3420d621073420d,0x3489721069834721,0x3972103400d62108,0x5210b2d356210834,0x6160356a61cb036a,0x103a5d46210395d4,0x3a0d462073a0d462,0x45a61603c2d46260,0xa52101945a622907,0x62296045a6211945,0xc5d1034621b5d034,0xd2d45210d5d3462,0x4e2d721034e5d621,0x6d6210f5d4521603,0x1034f2d097210340,0x34f97211934f962,0x9626034f90972296,0x134f9396213b0d4f,0x3d0356216b0d952,0x3d0346166b035621,0xd034616cb0346211,0x452103422d61cb13,0xaa52100b55210bb9,0xd4621600b462100b,0xa621790356216023,0x229790346217903a,0x9ab0347279034096,0x4c0d721ab0346217,0x721034c0d6217903,0x2679034621679034,0x2790355279034db6,0x2793b94527903aa5,0x3432d6216d790346,0xd6279ab03462790,0x6210d9c95279034c,0x2102d034616035c9,0x6d10346211934c96,0x436d62134c939622,0xd462103446d62103,0x46210a9356160333,0x346211a3452101a3,0xaa5210a95521040d,0x45210a91a46210a9,0x621a9456d521a91a,0x107a946210a940d4,0x10748c62160a9462,0x1043d45216048c62,0x73489716035ba62,0x934621053d34629c,0x462103470d6eb105,0x103470d6eb1053d3,0x466d621063d356eb,0xd721734d0d62103,0x34b473d7216034d,0x34b472103473d621,0xb46105934b462107,0xa6210d9549616034,0x2107354972105499,0x3549ea620735496,0x354961059354962,0x90a621073490a716,0x7210693449721034,0x734497210344989,0x344972073490a626,0x6207344989720769,0x34493972103492b,0xfb456210d949a621,0x456210d94e9610d9,0x46160d945610d999,0x21030d346210d9b9,0x7d946210d930d46,33]
theorem s13_l_6_0 : af true s13_T 6 s13_d_6_0 := aj (nl := 117) (nx := s13_x_5) (aD s13_P_6 1026 [0x2062d10f06010206,0x2012f10f05e10f26,0x20f020f132031313,0x1231316136220f21,0x420f320f02010623,0x9a9720f620f9901,0x202106a20fb9090,0x31020f0230b20f21,0x20f3a10fc20f1060,0x29161e20f993021d,0x916c20f1616a9216,0xf1b930120f32302,0x130f290030f190b2,0x392990230f610162,0x620f601530f0430f,0x730f06096630f010,0x20930f09830f720f,0xb9090630f20391a9,0x5143040102a30f39,0xf2430b30f4614124,0x6464241461621c30,0x30f1430b30f46414,0x640204641046264d,0x30102b20f1010164,0x1641415c20f05414,0x430105e30f054140,0x56212515e30f4509,0xf0f30f1530521051,0x5105626009151e10,76290049699803222,0x501096140f00956,0x905009240f15053,0xf009f10f05340f1,0x530306640f540f44,0xf30606440f009509,0x6061610540f64230,0x156310640f10b30f,0x439202910e20f35,0x840f05201514740f,0x4140151c30f430f,0x940f040210030f19,0x6f30f14a30f130f2,0x202301050531010,0x2025302032020372,0x2020a40f2702010,0x4154610102120262,0x3060103140210141,0x2140710734207624,0xf19210102107414,0x2105102010210b4,0x21c40f21023b40f2,0xf215313502c40f1,0x202021f40fe40fd4,0xfd40f20323102c90,0x2521515151525150,0x40f515150fe40f15,0xf2125251250f52f,0x902020450f232135,0x50f120450f23102c,0x152525151250f523,0x5c40f2e10f10550f,0x1650f52f40fe40f,0x202c90230202d10f,0x50f150f13750f210,0x50102102650f122,0xf014136101010931,0x101510950f143850,0x10c50fb50f10a50f,0x1a50fd50f0101010,0x101010f50f1e50f0,0xc50f10101050b50f,72344570986254352,0x646147105305c50f,0xf140464654619714,85621599317026320,0x6561041646014606,0x505151561510171,0x30106101010060f5,0x490160f131010130,0x3460f1616161d901,0x316161610101560f,0x9059305910190491,0x161640401d9660f4,0x6e91d96164910516,0x1010e9560f101061,0x201e9660f060f24,0x1310101313050131,0x1050101010101010,0xf10101412101010,35253361053781]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := aC s13_W 170 [0x60459a62104e99a6,0x3483d6210749a61,0xd621034e0d09721,0x793d60345621734e,0x60345e96160345e9,0xde9721034e983d7,0x72103450d6210345,0x20734e96210734e9,84781563556830886,0x34da6210345da721,0x3457229073457210,0x4572119345621019,0x6296034562910593,0x310d457a3d10345,0x3456210310d4621,0x97207345097b3d1,0x7603450961059345,0x214a0346214a0734,0x7693457211b07357,0x734571069345610,0x3456210376d4616,0x52b6f0d160356ac1,0x3961603453971603,0x36210701d3610345,0x621073bb6216001d,0x2103486d621603bb,0x3411d62073411d6,0x9409616034c3d626,0x409627b94095207b,0x46218a0b946260b9,0x173b94897218a7b9,0x6d0346296d103462,0x34621034b6d621a,0x34626bc034621d3d,0x1734890c72bcd3d0,0xe3d3462c6d103462,0x93a621034d6d6210,0x962604093a620740,0x22907340a7207340,0x734897229069346,0x47a7229034896229,0xb7210fa346210193,0x210349b621019349,0x1934cc6215919346,0x47a6211934e6d621,0xb62119fa34621193,0x22903b3462119349,0x60341c7210f6d346,0x3962296069347229,0x62103452d6229034,0x103f3d462103407d,0x9340972103417d62,0x9721034098972106,0x734090a72607340,0x921d628a0740962,0x8972069340962074,0x2034098962073409,0x3b340972ac034096,0x9397203b34096210,0x260341c097210340,0x60409626034092b7,0x9726040931d625b,0x6034093972606934,0xd340962034093962,0x4d62103427d62004,0x62137d0346207341,0x210347d5218a0fb4,0x73b0d462103457d6,0x467d62107d2d4621,0x47211b0341d62107,0x1b034897211b0693,0x7346216c0734721,0xd47210351d0a616c,0x3451d8972107377,0x397d6210787d3621,0x97218a024d462107,0x1a7d0346218a0348,0x3d3472104dc21d62,0x621034dc8972107e,0x1069348962173439,0x734897216934396,0x896210b7d3489716,0x4516034896105934,0x6ac1059346210c7d,0x1342c3961634d034,0x3b34721d7d03462,0x2103b34e7d72172d,0x604f7d6216043d46,0xd2b62f0d1031c621,0x721608d346210361,0x63444d621603444d,0xd462103461d39721,0x5b106934725b1054,0xd346216060d3472,0x472104ec31d62106,0x34ec39721603f3d,0xd396264d16934621,0x10362d4397213474,2]
theorem s13_l_6_1 : af true s13_T 6 s13_d_6_1 := aj (nl := 117) (nx := s13_x_5) (aD s13_P_6 820 [0x1717131351353013,0x1050517140702310,0x20f5059105910590,0x17860f1414101511,0x3960f860f1010414,0x3131321220f60101,0x40a60f320f303131,0xb10fb60f420f041,0xf12069699b60f42,0xf795210620f424d6,0xf0070ff60f430e60,0x79270f02170f720,0xf30e60f256961a9,0x2370f6901902b9a6,0x20f20470f5050530,0x603250502502020a,0x3021089361893720,0xf770f8930670f32,0xf1d20f60870f146,0x70f10970f1020216,0x70f0b70f1960f40a,0x9505f9560fb70f18,0xa70f15896924912,73466072745876881,0x9350a51010105101,0x70f65154101670f1,0x60f650f130f1521d,0x24230f9770f370f6,0x2343253134131020,0xf3232432432343,0x6021923e70f2435,72676511970297650,0x1318313232151301,0x4023246342020420,0x9239230f60203723,0x308282430f424246,0x82542024754530f2,0x2e60f024630f2525,0x3041862819641424,0x9080f30470f70f24,0x4730f0180f2070fc,0xf280f07830f170f0,0xf3070f4794779270,0xa40f930f48020380,0xf302862828687948,0x70f24a30f2782480,0x20423470f2710193,0x3011a82420232354,0xf680f703671a20,0xf680f27892436035,0x8202020328727e70,0x301027420780f286,0x3980f19880f0670f,0x971a880f20132302,0x3203770f27407271,0x202106235736237,0x80f6104137101027,0x61510151b70f401a,0x1970f50601415151,0x1a80f61010b80f6,0xc80f704134230141,0xf702078680f2023,0xf9e91914242023c8,0x2a547512a702a547,0x51a80a170a12540a,0x521310f521012a54,0x282780f021424140,0xe80f505313501020,0x541414150250e80f,0xf80f03060f415010,0x2020425980f2880f,0x90f15125203f80f0,0xf414119090f11950,420420976]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (s13_d_6_0 ++ s13_d_6_1)
theorem s13_l_6 : af true s13_T 6 s13_d_6 := (ag s13_l_6_0 s13_l_6_1)
def s13_x_6 := ae s13_d_6
theorem s13_n_6 : 345 = s13_d_6.length := by decide +kernel
def s13_P_7 : List (List Nat) := [[1,0,2,4,3,5,7,6,8,12,9,10,13,11,16,17],[15,18,21,19,46,272,22,20,78,102,187,195,238,274,296,302],[343,344]]
def s13_d_7_0 : List (List Nat) := aC s13_W 68 [0x103418d6210346a6,0x3428d62103480d62,0x1d721073471d7210,0x621083c962160347,0xa62108b946210835,0xc622910846210843,0x452102a346210847,0xb34621345c5212a3,0x9345210993462108,0x9834721078347109,0x38d6216083472105,0xd621048d34621034,0x210b2d3462103458,0x78d3462103468d6,0x6ac96216b036a621,0xa6a6210356a62103,0xa72107346a72103a,0x210388d462160346,0x3c2d462103a0d46,0x45a621045a3a621,0x5a72107345a72291,0x621098d346216034,0x1034e2d62103441d,0x34a8d621034f2d62,0x90c6213b94f96210,0x72291034f972134f,0x4f981d721034f909,0xea7210734f972103,0x216034f9721034f9,0x6b035621034f9db7,0xd034621034b8d621,0x34521cb03462103,0x4f962166b03471cb,0xb452100b3462103,0xd034521023d45210,0x90345217903462c8,2325943109159]
theorem s13_l_7_0 : af true s13_T 7 s13_d_7_0 := aj (nl := 345) (nx := s13_x_6) (aD s13_P_7 808 [0x1031021010414104,0x10201e10f01d10f3,0x10101d10f3510102,0x270101e10f350102,0x2020f42f10f42449,0x249220f20590120f,0xf420f21320f0121,0x11959720f620f352,0xa20f59920f19820f,0x20f4c20f59b20f10,0x4803138413420fd,0x20ff10f010520f41,0xf130f030ff20fb96,0x401330f04e94230,0x20f419020720f41,0x630f41530f40430f,0x1830f4910f730f40,0x930f03034020f190,0xf0b30f4910fa30f4,0x30f23820f1980910,0xf01430f0b9920f3c,0x4a10f4e30f01d30,0xf70593205919219,0x90d30f7f30fe9153,0x9240f1140f0040fe,0x3120f190340f5945,0x4540f040593440f0,0x40f840f0740f640f,0x30a20fb40fa40f49,0xc40f4430f63f20f0,0x140f4508630fd40f,0xf40ff910091940f,0x14230f212b20f124,0x46e30f1730f4530f,0xf5902010f9240f1,0xf830f01330f303c2,0x90d30f70c30f1b30,0xf1f9340f590050f3,0x1344914101010150,0x4250f010101b9013,0x4134101015904013,0x91091242491350f2,0x34450f1312250f11,0x1010145384030410,0x10450f7213031010,0x50f049020550f470,0x2750f031650f015,0x50f249219219850f,0xf0204204950f206,0xd50f02c50fb50fa5,0x5550f290e50f2901,0x23a50f0302750f0,0x650f70f50f39202,0x303950f209850f05,0xf04194040102d50f,0x4921160f01041060,0x260f414141313141,0x4921460f0101360f,0x141410a62560f101,0x3041434343419414,0xf4760f604264016,0xa043103434017086,0xf2140960f403420,0x41456041421040a6,0x1401291414061291,0x360f014714713010,0xf71960f860f72031,72444691931470688,0xf109d60f21c60f21,0x8d60f02020204e60,0x10f60f21201f60f0,0xf802350f190070f,0xf60f72e60f12017,74598630105222969,0x370f20141401401,0x8570f470f1042082,0x14901670f820370f,0x3210131770f84913,0x70f1414101014582,0x70f02020283970f8,0x70fc70f82b70f32a,0xf080ff70fe70f1d,0x80f141414280f018,0xf680f2580f8480f3,0xf21980f2880f8780,68976]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := aC s13_W 65 [0x103aac9621035c96,0x34c97213b94c962,0x972103409c972291,0x1034c9db7216034c,0x3f8d46210e8d3462,0x91d7210333d46210,0x21603491d7210734,0x10a9346210a94ba6,0x104ba8c6210a9452,0x103409d621048c52,0x3419d6210341c62,0x3baaa621035ba621,0x4ba7210734ba7210,0x462103429d621603,0x721039d34629c073,0xeb1034629c105934,0x21034ba6eb103452,0x59d34621049d346,0x3d346269d1034621,0xb4621034d0d62106,0x4972103549621034,0xa620734496210734,0x105934497203449e,0xd934572160344972,0xd9346210d9456210,0x3459a7210d945210,0x49a5210459a6210,0x345721034e0d621,0x96210345e97293d1,0x72103b945721034e,0x1033c4572103453a,0x3457c72291034572,0xb456210345097210,0x5ea721073457103f,0x4561059345621034,5635]
theorem s13_l_7_1 : af true s13_T 7 s13_d_7_1 := aj (nl := 345) (nx := s13_x_6) (aD s13_P_7 1004 [0x380f870f470f2091,0x70f4b80f21a80f21,0x70f4212480f970f5,0x2304323194580f33,0xf42c80f0202a70f0,0x4032d80f0202f10,0x32023102b70f023,0xe80f7770f670f212,0x180f080f25d70f71,0x70701f80f72b80f1,0x280f01307210090f,0x1201010101341012,0x1010290f13190f10,72340174448689488,92606371187454217,0xf01301390f310101,0x101690f08590f490,0x990f890f790f1010,0xf01c90f0b90fa90f,0x10101b90e90f1d90,0xa0f10f90f10149,0x9149211a0f010101,0xf15101010101316,0xa0f1310119790f39,0xf010101890f0102,0x1014081401f90fd9,0x10a0fe90f0101010,0x102a0f7010101010,0xf161540404030470,0x1515414a0f4543a0,0x545a0f16144a0f64,0xa0f750d930303419,0x4d95a0f16a0f3914,0x47a0f50303419545,72340485163026959,0x3012101013013031,0xf051013151515131,0xf401404030349a0,0xa0f1c10fba0f41aa,0xa0f1aa0f7303190c,0xfa0f693469ea0fd,0x9d9191b0f690b0f1,0xf0169011919a0f1,0xf693469013b0f32b,0xb0f16b0f05b0f4b0,0xa0f4841808b0f697,0xab0f9b0f4fa0f10b,0xf10cb0f1a14b0f0,0xf05b0feb0f4845db,0x6b0f40400c0f1fb0,0xf140b0f14aa0f141,0x9ca0f10101a147b0,0xc0f3901b0f706916,0x2c0f11a08b0f6901,0x9012a2101010db0f,0x9104c0f101015915,0x95c0f101492a1011,0x7c0f6c0f102b0f15,0x9c0f059018c0f020,0xfc60f10590591901,0x440f590ac0f10a80,85877563340143631,0xa1313131220f312a,0xcc0f1313220f1592,0xc0f13149dc0f3b0f,0xf1012091810f13e,0x1d0f10d0f6210fc,79095572372394003,0x6910119102d0f101,0xc0f315c0f0101202,0x3d0f1369320f101c,0xc0f5d0f303104d0f,0x1010697d0f6d0f1f,0x9d0f8d0f6901369,0x121bd0f21691ad0f,0x32420f411938c0f2,0x1021240203131321,72638226924314644,0x2342021019020202,72345830100574241,72728364264181007,0xe0ffd0fed0f02019,0xe0f990991e0f1010,0xe0f4e0f03e0f9902,0x6e0f21021019015,0x1303020202720f02,0xf20a302379310190,0xe0f7e0f0320200d0,0x1931939e0f790798,0xbc0f01343434c0f4,0x6be0fae0f1ec0f21,0xd0f151d0f181fc0f,0x119ce0fa20f9d0f8,0xd0f302025b0f4b0f,0xf103ade0f17e0fe,0x101190100f0f10fe,0xad0f0101301f0f10,0x20f18101016b0f01,0x8e0f1e0f2137b0fb,0xdc0f37c0f01093a1,0x3d0f2d0f01051971,0x60f1450fc20f4d0f,0x33f0f72f0f0b80fe,0xf0303018b0f2a0f,0xf4f0f13a79e0f2e,285085535]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := aC s13_W 67 [0x3489d621079d346,0x34aa72103499d621,0x4bb621001d352107,0x343a62103bb52103,0xc3d62103411d6210,0x47210b9409621034,0x62173b94621073b9,0x1603b947213b942c,0x9d034621034a9d62,0x34721c9d034621b,0x521034d9d621684d,0x521bc03462e9d034,0x621f9d03462bc034,0x2160340c7217340c,0x1034dc6210340ad6,0x342ad62101ad3462,0x43a62103ad346210,0xa72104093a62103c,0x2160343a72107343,0x345ad6210344ad6,0x346ad62103409621,0x3c47210733c47210,0x46210347ad621603,0x4521019346229073,0x34721348ad521193,0x291034cc72291059,0x3d10346229603462,0xad346210349ad62a,0xad62b3d10346210a,0x62103cad4621034b,0x210dad34621034ec,0x734096210734097,0x4092c7203409ea62,0xc721059340972103,0x160340972103409c,0x3409db6260340962,2268630537760]
theorem s13_l_7_2 : af true s13_T 7 s13_d_7_2 := aj (nl := 345) (nx := s13_x_6) (aD s13_P_7 813 [0x1010414014191314,0x1024101010101010,0x7f0f206f0f194940,0xf3413d20f413183,0xf138f0f4913149d2,0xf320320420439f0,0x31cf0f32bf0f31af,0x313df0f2320af0f2,8781795343404848,0xf0f353058f0f6f0f,0x2ef0f382101f292b,0x262ff0f201f35326,0xf0f7f0f34323301f,0x53af0f72401f3929,0x1f3df0f209cf0f3,0x808041010131320,0x7210501f2101501f,0x31010601f390501f,0x3515491013414131,0x31801f31701f3838,0xf2131901f8498131,0x1f12913530310701,0x701f71b01f3913a0,0x280131321801f353,0x202c01f020302410,0xd01f20420202020,0x2e01f0203050202,0xe01f62025032f01f,0x1f0202020202062,0x202041041010102f,0x2079c9037932020,0x302c908202020202,0x2020279020232020,72340175925150256,0x45111f46a50ff20f,0x5c9032362032ed0f,0x5411f311f24a6252,0x16b50f030f052851,0x80f40760f41511f0,0x5030302032fd0f0d,0x811f711f2611f652,0x5a11f2710f911f25,0x11fb11fc50f130f0,0x350303710f0e0fc,0x5e11f710fd11f503,0x610262230f523108,0x11f604a62621e0f4,0xf892042911f62026,0x942021f892892f11,0x30f02a11f8928928,0x9121f02860fd50f3,0x257902022e0f9903,0x5252321f394a221f,0xe0f9901701702701,0x2611f75099099323,0x1410149052421f39,0xf202120252525404,0xf3230310131356e0,0x7903621f02032521,0x802303230721f323,0x921f5a250303103,0x23028305040a21f2,0x27e0fb21f4293203,0xf0f30d21f2c21f03,0xa290e01f232ff0fe,0x31fc93031ff21f26,0x3102c90230320301,0x2320206141202032,0x6a5a2628e0f00a23,0x231f202320402320,0x793102892894331f,0x1f431f25a5303792,0x79279320502020a2,0x9631f531f02960f3,0xf0f01f001f29e0f7,0x6a931fe9831f2731,0x79c31f0b31fa31f2,22076454994691]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := aC s13_W 63 [0x3414d621034fad6,0x40bd621073fb4721,0xd462103b0d462103,0x21073481d721031b,0xb0734721073441d7,0x40a62107340a7211,0x4721073451d72103,0x18a073472107324d,0x73421d7218a03462,0x9347210734dc7210,0x8972106934621076,0x4721034896210734,0x6216073472105973,0x2103bd45210342bd,0x10494d52103494d6,0x345bd624bd103462,0x73462106bd346210,0x34ea72ac10346210,0x46210347bd621059,0x2134d03462108bd3,0x349bd62160342c7,0x6934721abd034621,0x2105934bbd721059,0x34dbd621034cbd6,0x3b346210ebd34621,0x3472160341c7210,0x62160342b72f0d16,0x1603461d7210342b,0x603472160354d472,0x31d725b1034625b1,0x7216034ec7216034,0x4d16034721606934,0x3439621603439726,0xbd621603474d7210,0x62100cd34621034f,553667892]
theorem s13_l_7_3 : af true s13_T 7 s13_d_7_3 := aj (nl := 345) (nx := s13_x_6) (aD s13_P_7 943 [0x31d31f32420d31f4,0xf31f29379e31f379,0x292e31f35d31f292,0x202120210202041f,0x2020a60f141f2119,0x20202020341f241f,0x2910202020341f28,0x641f6140541f441f,0xf404641f6061291,73328764571816142,72217728128393029,0x1b41f6a40f181513,0x11f30303eb0f9b0f,0xf1810130101b21f1,0xf6101313ab0fb40,0xb41f60c41f101ba,0xf41fe41f36d41f16,0x623051f292bf0f30,0xf0201f290051f290,0x5151f2292029c21,0x1f0129252903295,0x51f02030505041f1,0x1f29328352303012,0x3029202d21f32335,0x26351f290451f102,0xf61741f6106551f,0x651f612909de0ffb,0x2f9167a760960961,0x923a091a61061071,0xa626a5a4a6206202,0x21010967a091a98,0x41f841f168015102,0x1f151f20c0f3a0fd,0x1f311fa01f301f55,0xf618917a096189f2,0xa51f210707109951,0xf17a09109072070,0x1f8921cb0f8912f4,0x891092031f921f41,0x9291c51f09b51f1,99456002689472006,0x9fe0fdb0f5010101,0x9a21f5020302020,0x68391c51f951f091,72340516442021689,0x3420451549101041,0x51f0521581012042,0x303101010105149d,0x214541010202302,0x51509152c958302,0x1f521f0fa9010101,0xfa909750a9020213,0x1616096a92915e51,0x414014161029e51f,0x51f1010921208041,0x1f1091510971092f,0x1015101061f392f5,0x29102121161f202,0x6092916b51f16a96,0x21092129e51f7609,0x4142020414141414,0x1f20261f21414141,0x1f231ff11f892036,0x461f010980980933,0x61f7069101561f21,95454179802415894,0x391702f0f70661f7,0x39d91201d9539107,0xf0f739761f710910,0x301391631f390303,0x1f10131c0f109101,0xb0f71a61f961f786,0x70b61f170761f701,0x70732c61f7079302,0x2d61f39731f0c61f,0xf09903999020e61f,0x2093530239902f61,0x392831f3071f393,0xf270071f703171f2,0x1f72d61f72070271,0x71c51f7139931f22,0x1f7217618a76371f,0x21039a939139137,0xf0fb61f391739172,0x8a76a31f271f3924,0x1060571f1471f391,0x1a91098a62060292,0xf6f80fb60f12150f,0xf321f625f0fa92c0,0x61f651f62b31f431,0xf51f709109721a90,72348489778405234,0x790790230303101,0x3130202101010101,0x950952c31f50]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := (((s13_d_7_0 ++ s13_d_7_1) ++ s13_d_7_2) ++ s13_d_7_3)
theorem s13_l_7 : af true s13_T 7 s13_d_7 := (ag (ag (ag s13_l_7_0 s13_l_7_1) s13_l_7_2) s13_l_7_3)
def s13_x_7 := ae s13_d_7
theorem s13_n_7 : 263 = s13_d_7.length := by decide +kernel
def s13_P_8 : List (List Nat) := [[1,5,8,0,11,9,4,3,2,12,14]]
def s13_d_8 : List (List Nat) := aC s13_W 32 [0x21083462103471d6,0x210345a6210346a6,0x216b034621034f96,0x103491d621034c96,0x9c1034621034ba62,0x34496210341cd62,0x1034aa6210345621,0x84d03462103b9462,0x343a6210340c621,0x91034621033c4621,0x34096210347c622,0x3481d62103fb4621,0xd103462107346210,0x342c621034ea622c,0x34cc621059346210,0x34db62160346210,33]
theorem s13_l_8 : af true s13_T 8 s13_d_8 := aj (nl := 263) (nx := s13_x_7) (aD s13_P_8 1044 [0x10f41e10f42d10f4,0xf430345020f409f,0x320f5450220f3012,0x20f520f7d10f420f,0x50010f820f720f66,0xf5b20f2a20f920f,0x5019e20fd20f51c2,0xf7010f030f70f20f,0x230f3540010f0130,72412801574855170,0xf3090093630f530f,0x930f830f3454730,0x30f0367b30fa30f3,0x1e30f52450d30f3c,0x54040f5810ff30f5,0xf0810f240f140f4,0x540f74320440f834,0x71317640f354230f,0xf709309840f3740f,0x40f7373735325940,0xf3d40fc40fb40fa,0xf150f050ff40fe4,0x248350f52830f525,0x50f21550f286450f,0xf203850f219750f6,0xc50f4b50fa50f950,0x9f50fe50f2d50f12,0x2930f320f7060f20,0x2260f160f3737325,0xf2560f460f8360f,0xf54860f5760f366,0x2a60f509960f5195,0x10c60f3b60f03675,0xff60fe60fd60f040,0x40f3170f4070f430,0x9370f35270f02326,0x3501503470f00930,0xf036036670f570f,0xf14075150870f377,0xb70fa70f10606970,0xd70f17610f7c70f2,0x4080ff70f119e70f,0x30280f109180f121,0xf51310360363151,0xff70f480f525438,0x67680f51580f511,0xf7980f880f780f06,0x10f0b80f7110fa80,0xfd80fc80f430901,0xf090f630f3f80fe8,0x232840f3290f4190,0x131490f370f390f3,0x3420f535690f590f,0xf160f350f35a30f,0x790f519680f53557,0x90fa90f990f890f3,0x3e90fd90f19c90fb,0xf51a0f190a0ff90f,0xa0f513a0f52542a0,0x670f260fb30f5194,0x4541935a0f036709,0x520f8a0f7a0f6a0f,0x68790f6360fa40f7,0xf409aa0f419a0f4,0xea0fda0fca0f42ba,0x1b0f760b0ffa0f86,0xf2809a0f2483052,0x34b0f2093b0f212b,0xf26b0f125b0f4520,0xf29b0f4098b0f7b0,0xfab0f2424236b40,0xb0f0505230f063bb,0xeb0f8101db0f042c,0xf0c0f709009fb0f,0x42478890f0140f62,0x3c0f82c0f1c0f02,0xf075c0f45404c0f8,0x7c0f6c0f42408990,0xc0f411c0f8c0f409,0x240f720f0ac0f809,0xf51bc0f460fc40f,0xc0f140606510f0a9,0xfdc0fcc0f106067,0x510f0d0ffc0f12ec,0x1093d0f2d0f11d0f,0xf4095d0f124d0f45,0x178b90f07820f6d0,0xf0505430f0181814,0xf62026db0f017d0,0xd0f6f00f9d0f048d,0xfc90f560fd40fa,0x4142c0f060ca0f6f,0xd0fcd0fbd0f06061,0xe0ff00ffd0fed0fd,0x543e0f62e0f1e0f0,0x424d90f19674e0f4,0x4194196e0f415e0f,0x505630f019867e0f,0x8202fb0f8098e0f0,0xe0f81019d0f09e0f,0x948081908e40f04a,0x20f120f1980be0f1,0x40fce0f340fc30ff,0xffe0fee0f5de0f6,0x1770fb60f2f40f0f,0xe90f880f780fa70f,0xf2f0f41f0f5a0f09,0xfdb0f5f0f4f0f3f0,0x3c0fab0f2ea0fda0,0xd0fbd0fcc0f19c0f,0xf0f21be0f097e0fc,0x29f0f8f0f097f0f6,0x91bf0f209af0f21,0xf0f140835cf0f171,0x1f12128ff0fef0fd,0x4201f101f1510900,0xf0401f1310f301f1,0xf0f90f980f102050,0x10606dd0f1026310,0x25212310f2501f12,0x9301f24701f601f,0x8fa0f237137801f2,0xf31901f3128ed0f1,0x5a01f35840f38030,0x8190a0fa80fc70f3,0xd0ffb0f84b01f34,0x137f0fc01f09fd0f,0x1faf0f2e01f3d01f,0x1ff01f2521921950,0x373719111f212401,0xf1920e0f1d0f837,0xf440fd30f130f22,0x1fc60f660f850f15,0xf411f5311f370f21,0xb80f1870f611f511,0xf4b0f0b0f1a0f19,0xf811f4711f4c0fbb,0xf9d0fb11fa11f911,0x2e0f1e0f2d0f1ac0,0xf2d11f7f0fc11f19,0x1bf0f021ff11fe11,0x121f15119119901f,0xf019321f1214221f,0xf1060619760f250,107668904254]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_x_8 := ae s13_d_8
theorem s13_n_8 : 32 = s13_d_8.length := by decide +kernel
def s13_P_9 : List (List Nat) := [[29,30,31,32,33,34,35,36,37]]
def s13_d_9 : List (List Nat) := aC s13_W 1 [2163525]
theorem s13_l_9 : af true s13_T 9 s13_d_9 := aj (nl := 32) (nx := s13_x_8) (aD s13_P_9 33 [0x20f620f876543210,0x20fe00f920f820f7,0x20fd20fc20fb20fa,0x30f130f030ff20fe,0x30f530f430f330f2,0x30f930f830f730f6,52361375994]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
theorem s13_L : bj true s13_R s13_T 10 := aq s13_B s13_l_9 (by decide +kernel)
def s14_T : Nat := 9114861777597660798
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s14_B : ay s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List aJ := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, ab true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := bx 0 []
def s14_t : bc := (s14_C.map (aX true s14_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 100000 in
theorem s14_tp : aQ true s14_R s14_T s14_t := aF (aA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64]
def s14_QM : List Nat := [1,128]
def s14_C16 := ae s14_t.cuts
def s14_K16 := ae (s14_t.kws.map aH)
theorem s14_cfg : aK true s14_R s14_T s14_E s14_t 0 0 3 6 2 4 1365 4095 s14_PM s14_QM s14_C16 s14_K16 := az s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xcececececececece,0xc4c4c4c4c4c4c4c4,0xdcdcdcdcdcdcdcdc],[0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xa2a2a2a2a2a2a2a2,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030]]
def s14_P_2 : List (List Nat) := []
def s14_d_2 : List (List Nat) := aC s14_W 15 [0x1319213092130433,0x4913625323913292,0x179306913059130,0x9302993028938713,45690922]
theorem s14_l_2 : af true s14_T 2 s14_d_2 := aj (nl := 0) (nx := []) (aD s14_P_2 0 []) s14_cfg (ak true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := ae s14_d_2
theorem s14_n_2 : 15 = s14_d_2.length := by decide +kernel
def s14_P_3 : List (List Nat) := [[5,10,0,1,2,3,4,6,7]]
def s14_d_3 : List (List Nat) := aC s14_W 12 [0x21c940421402134,0x6021402154021d94,0x2714021f94021e94,0x11a40210a4802140,2]
theorem s14_l_3 : af true s14_T 3 s14_d_3 := aj (nl := 15) (nx := s14_x_2) (aD s14_P_3 17 [0xf800f870065432,0xfd00fc00fb00f119,3584]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := ae s14_d_3
theorem s14_n_3 : 12 = s14_d_3.length := by decide +kernel
def s14_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s14_d_4 : List (List Nat) := aC s14_W 1 [531]
theorem s14_l_4 : af true s14_T 4 s14_d_4 := aj (nl := 12) (nx := s14_x_3) (aD s14_P_4 12 [0xf900f876543210,721146]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
theorem s14_L : bj true s14_R s14_T 5 := aq s14_B s14_l_4 (by decide +kernel)
def s15_T : Nat := 4538571777592016636
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s15_B : ay s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : ab true s15_R s15_T (43690,5,[1,2,3],false) := ad (w := 1) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List aJ := [(43690,5,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, ab true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s15_t : bc := (s15_C.map (aX true s15_Z),[],[[]],[2,4,6,9,11,13],[0,1,8,14,15])
set_option maxRecDepth 100000 in
theorem s15_tp : aQ true s15_R s15_T s15_t := aF (aA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,16,64,512,2048,8192]
def s15_QM : List Nat := [1,2,256,16384,32768]
def s15_C16 := ae s15_t.cuts
def s15_K16 := ae (s15_t.kws.map aH)
theorem s15_cfg : aK true s15_R s15_T s15_E s15_t 1 1 31 6 5 32 34636833 1073741823 s15_PM s15_QM s15_C16 s15_K16 := az s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P_5 : List (List Nat) := [[0]]
def s15_d_5 : List (List Nat) := aC s15_W 1 [205060]
theorem s15_l_5 : af true s15_T 5 s15_d_5 := aj (nl := 0) (nx := []) (aD s15_P_5 1 [0]) s15_cfg (ak true s15_T 4) rfl rfl (by decide +kernel)
theorem s15_L : bj true s15_R s15_T 6 := aq s15_B s15_l_5 (by decide +kernel)
def s16_T : Nat := 9150891124380827390
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
theorem s16_B : ay s16_T s16_R s16_E = true := by decide +kernel
theorem s16_s_0 : ab true s16_R s16_T (65280,5,[0,1,2],false) := ad (w := 8) s16_B s14_B s14_L (by decide +kernel)
def s16_Z : List aJ := [(65280,5,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, ab true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s16_t : bc := (s16_C.map (aX true s16_Z),[],[[]],[1,2,4,7,11,13,14],[0,15])
set_option maxRecDepth 100000 in
theorem s16_tp : aQ true s16_R s16_T s16_t := aF (aA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,16,128,2048,8192,16384]
def s16_QM : List Nat := [1,32768]
def s16_C16 := ae s16_t.cuts
def s16_K16 := ae (s16_t.kws.map aH)
theorem s16_cfg : aK true s16_R s16_T s16_E s16_t 1 1 3 7 2 4 5461 16383 s16_PM s16_QM s16_C16 s16_K16 := az s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P_5 : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := aC s16_W 1 [205060]
theorem s16_l_5 : af true s16_T 5 s16_d_5 := aj (nl := 0) (nx := []) (aD s16_P_5 1 [0]) s16_cfg (ak true s16_T 4) rfl rfl (by decide +kernel)
theorem s16_L : bj true s16_R s16_T 6 := aq s16_B s16_l_5 (by decide +kernel)
def s17_T : Nat := 3182967604875373612
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s17_B : ay s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : ab true s17_R s17_T (170,3,[1,2],false) := ad (w := 1) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List aJ := [(170,3,[1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, ab true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s17_t : bc := (s17_C.map (aX true s17_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxRecDepth 100000 in
theorem s17_tp : aQ true s17_R s17_T s17_t := aF (aA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,32]
def s17_QM : List Nat := [1,2,16,64,128]
def s17_C16 := ae s17_t.cuts
def s17_K16 := ae (s17_t.kws.map aH)
theorem s17_cfg : aK true s17_R s17_T s17_E s17_t 1 1 31 2 5 32 33 1023 s17_PM s17_QM s17_C16 s17_K16 := az s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s17_P_3 : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := aC s17_W 1 [8451]
theorem s17_l_3 : af true s17_T 3 s17_d_3 := aj (nl := 0) (nx := []) (aD s17_P_3 1 [0]) s17_cfg (ak true s17_T 2) rfl rfl (by decide +kernel)
theorem s17_L : bj true s17_R s17_T 4 := aq s17_B s17_l_3 (by decide +kernel)
def s18_T : Nat := 3385069721987198714
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s18_B : ay s18_T s18_R s18_E = true := by decide +kernel
theorem s18_s_0 : ab true s18_R s18_T (21845,4,[1,2,3],false) := ad (w := 0) s18_B s17_B s17_L (by decide +kernel)
theorem s18_s_1 : ab true s18_R s18_T (52428,4,[0,2,3],false) := ad (w := 2) s18_B s5_B s5_L (by decide +kernel)
theorem s18_s_2 : ab true s18_R s18_T (65280,3,[0,1,2],false) := ad (w := 8) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List aJ := [(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,3,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, ab true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := bx 4 [9042387921862656]
def s18_t : bc := (s18_C.map (aX true s18_Z),[],[[]],[3,4,7,9,10,11,13],[0,2,8,12,15])
set_option maxRecDepth 100000 in
theorem s18_tp : aQ true s18_R s18_T s18_t := aF (aA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,128,512,1024,2048,8192]
def s18_QM : List Nat := [1,4,256,4096,32768]
def s18_C16 := ae s18_t.cuts
def s18_K16 := ae (s18_t.kws.map aH)
theorem s18_cfg : aK true s18_R s18_T s18_E s18_t 4 4 31 7 5 32 1108378657 34359738367 s18_PM s18_QM s18_C16 s18_K16 := az s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcc00cc00cc00cc00,0xcccccccccccccccc,0xf000f000f000f000,0xeeaaeeaaeeaaeeaa,0xf000f000f000f00]]
def s18_P_3 : List (List Nat) := []
def s18_d_3 : List (List Nat) := aC s18_W 2 [22317958708]
theorem s18_l_3 : af true s18_T 3 s18_d_3 := aj (nl := 0) (nx := []) (aD s18_P_3 0 []) s18_cfg (ak true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := ae s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := by decide +kernel
def s18_P_4 : List (List Nat) := [[5,4,2,1,3]]
def s18_d_4 : List (List Nat) := aC s18_W 3 [0x427510542510324,1]
theorem s18_l_4 : af true s18_T 4 s18_d_4 := aj (nl := 2) (nx := s18_x_3) (aD s18_P_4 6 [262945]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := ae s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := by decide +kernel
def s18_P_5 : List (List Nat) := [[0,1,4,5,3,6]]
def s18_d_5 : List (List Nat) := aC s18_W 1 [66596]
theorem s18_l_5 : af true s18_T 5 s18_d_5 := aj (nl := 3) (nx := s18_x_4) (aD s18_P_5 6 [5517840]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
theorem s18_L : bj true s18_R s18_T 6 := aq s18_B s18_l_5 (by decide +kernel)
def s19_T : Nat := 16918030148870662856
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s19_B : ay s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List aJ := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, ab true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := bx 0 []
def s19_t : bc := (s19_C.map (aX true s19_Z),[],[[]],[3,9,13,14],[1,2,10,12])
set_option maxRecDepth 100000 in
theorem s19_tp : aQ true s19_R s19_T s19_t := aF (aA s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,512,8192,16384]
def s19_QM : List Nat := [2,4,1024,4096]
def s19_C16 := ae s19_t.cuts
def s19_K16 := ae (s19_t.kws.map aH)
theorem s19_cfg : aK true s19_R s19_T s19_E s19_t 0 0 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16 := az s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P_3 : List (List Nat) := []
def s19_d_3 : List (List Nat) := aC s19_W 1 [205060]
theorem s19_l_3 : af true s19_T 3 s19_d_3 := aj (nl := 0) (nx := []) (aD s19_P_3 0 []) s19_cfg (ak true s19_T 2) rfl rfl (by decide +kernel)
theorem s19_L : bj true s19_R s19_T 4 := aq s19_B s19_l_3 (by decide +kernel)
def s20_T : Nat := 3381916279688329968
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,1,17)]
theorem s20_B : ay s20_T s20_R s20_E = true := by decide +kernel
theorem s20_s_0 : ab true s20_R s20_T (3435973836,6,[0,2,4,3],false) := ad (w := 2) s20_B s15_B s15_L (by decide +kernel)
theorem s20_s_1 : ab true s20_R s20_T (2863311530,6,[2,3,4,1],false) := ad (w := 1) s20_B s16_B s16_L (by decide +kernel)
theorem s20_s_2 : ab true s20_R s20_T (4278255360,6,[0,1,2,4],false) := ad (w := 8) s20_B s18_B s18_L (by decide +kernel)
theorem s20_s_3 : ab true s20_R s20_T (252645135,4,[0,4,1,3],false) := ad (w := 0) s20_B s19_B s19_L (by decide +kernel)
theorem s20_s_4 : ab true s20_R s20_T (2290649224,5,[2,3,4],false) := ad (w := 3) s20_B s14_B s14_L (by decide +kernel)
theorem s20_s_5 : ab true s20_R s20_T (1145324612,4,[2,4,3],false) := ad (w := 2) s20_B s7_B s7_L (by decide +kernel)
theorem s20_s_6 : ab true s20_R s20_T (3422604288,4,[0,2,4],false) := ad (w := 10) s20_B s5_B s5_L (by decide +kernel)
theorem s20_s_7 : ab true s20_R s20_T (1426085120,4,[1,2,4],false) := ad (w := 8) s20_B s17_B s17_L (by decide +kernel)
theorem s20_s_8 : ab true s20_R s20_T (3342387,3,[0,2,4],false) := ad (w := 0) s20_B s1_B s1_L (by decide +kernel)
theorem s20_s_9 : ab true s20_R s20_T (5570645,3,[1,2,4],false) := ad (w := 0) s20_B s1_B s1_L (by decide +kernel)
theorem s20_s_10 : ab true s20_R s20_T (4042260480,3,[0,1,3],false) := ad (w := 20) s20_B s0_B s0_L (by decide +kernel)
theorem s20_s_11 : ab true s20_R s20_T (4278190080,3,[0,1,2],false) := ad (w := 24) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List aJ := [(3435973836,6,[0,2,4,3],false),(2863311530,6,[2,3,4,1],false),(4278255360,6,[0,1,2,4],false),(252645135,4,[0,4,1,3],false),(2290649224,5,[2,3,4],false),(1145324612,4,[2,4,3],false),(3422604288,4,[0,2,4],false),(1426085120,4,[1,2,4],false),(3342387,3,[0,2,4],false),(5570645,3,[1,2,4],false),(4042260480,3,[0,1,3],false),(4278190080,3,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, ab true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := bx 39 [0x500b00400800a0,0x3009020114006007,0x202031402021400,0x170310120200140,0x4032312010014020,0x2132003201202101,0x2200401310220432,0x1021121020043221,0x1101031104322122,0x3210412203210212,0x1041220221042210,0x4112032104112022,0x2320310422310210,0x2041232021051240,0x4211032103203102,0x1212210201200210,64]
def s20_t : bc := (s20_C.map (aX true s20_Z),[],[[]],[4,5,7,9,11,12,14,15,17,18,19,21,22,23,25,26,27,29],[0,1,2,3,8,10,16,20,24,28,30,31])
set_option maxRecDepth 100000 in
theorem s20_tp : aQ true s20_R s20_T s20_t := aF (aA s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,128,512,2048,4096,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s20_QM : List Nat := [1,2,4,8,256,1024,65536,1048576,16777216,268435456,1073741824,2147483648]
def s20_C16 := ae s20_t.cuts
def s20_K16 := ae (s20_t.kws.map aH)
theorem s20_cfg : aK true s20_R s20_T s20_E s20_t 39 39 4095 18 12 4096 (ofL [281543712968705,281543712968705,281543712968705,16781313]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) s20_PM s20_QM s20_C16 s20_K16 := az s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xffff0000ffff0000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcccc0000cccc0000,0xfffff0f0fffff0f0,0xf0f00000f0f0,0xf0f00000f0f0000,0x2222aaaa2222aaaa,0xeeeeaaaaeeeeaaaa,0xf0f00000f0f00000,0x3030f0f03030f0f0,0xf000f000f000f000,0x3333000033330000,0xccccc0c0ccccc0c0],[0xcccc0c0ccccc0c0c,0xc0c0c0c0c0c0c0c0,0x3f3f00003f3f0000,0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000ff00f000ff00,0xc0c00000c0c00000,0xff000000ff000000,0xaaaa0000aaaa0000,0xf000f000f000f00,0xff000f00ff000f00,0x2a2a2a2a2a2a2a2a,0xaaaa0a0aaaaa0a0a,0xff000000ff00,0xfff00000fff0000,0xfcfcf0f0fcfcf0f0],[0xcccc00cccccc00cc,0xcf000f00cf000f00,0x3333f0f03333f0f0,0xccccf0f0ccccf0f0,0xa0a0a0a0a0a0a0a0,0x55ff000055ff0000,0xc0c0ccccc0c0cccc,0xc0c0c0c0c0c0c0c,0xc000ff00c000ff00,0x22222a2a22222a2a,0xaaaafafaaaaafafa,0xff00fff0ff00fff0,0x3f3ff0f03f3ff0f0,0xcece0a0acece0a0a,0x5f5f00005f5f0000,0x50f050f050f050f0],[0xffffaa00ffffaa00,0x5050f0f05050f0f0,0xffffc0c0ffffc0c0,0x3f003f003f003f00,0xf300f300f300f300,0xf3f30000f3f30000,0xffff0f00ffff0f00,0xcc000000cc000000,0x3300ff003300ff00,0xccc0ccc0ccc0ccc,0xc0ccc0ccc0ccc0cc,0xaa00faf0aa00faf0,0xff3fff00ff3fff00,0x3f3f30303f3f3030,0xff30fff0ff30fff0,0x30f0f0f030f0f0f0],[0xc0f000f0c0f000f0,0xf3330000f3330000,0x3030f0303030f030,0xeeeeaaeeeeeeaaee,0xffffa0a0ffffa0a0,0xfaf0faf0faf0faf0,0xf0f0f000f0f0f0,0xc000c000c000c000,0xf300ff00f300ff00,0xf0f0fff0f0f0fff0,0xd0d05050d0d05050,0xf0ff0000f0ff0000,0xf0000000f0000000,0xf0ff0f00f0ff0f0,0xaaaaa0a0aaaaa0a0,0xeeeeeaeaeeeeeaea],[0xccccfcfcccccfcfc,0xff0fff00ff0fff00,0xa0a0a0a0a0a0a0a,0xaaaa0000aaaa,0xc0c00000c0c0000,0xcccc0000cccc,0xfffff000fffff000,0xce000a00ce000a00,0xc000cf00c000cf00,0xeeee0a0aeeee0a0a,0xf2f20000f2f20000,0xcc000f00cc000f00,0x22220a0a22220a0a,0xcccc8080cccc8080,0xececa0a0ececa0a0,0xc4c40000c4c40000],[0xcccc0808cccc0808,0xff000a00ff000a00,0xaf0f0000af0f0000,0xcccc8800cccc8800,0x55ff50f055ff50f0,0xaf0faa00af0faa00,0xf000fa00f000fa00,0x3fff00003fff0000,0xc0ff0000c0ff0000,0xff003f00ff003f00,0xcff00000cff0000,0x7070f0f07070f0f0,0xf2f2fafaf2f2fafa,0xdddd0000dddd0000,0x2a2aaaaa2a2aaaaa,0xa2a2aaaaa2a2aaaa],[0x22aaaaaa22aaaaaa,0xccccc000ccccc000,0xcccc0ccccccc0ccc,0x3f3300003f330000,0xcccc0c00cccc0c00,0xccccc0ccccccc0cc,0x2222a2a22222a2a2,0x2222aa222222aa22,0xc4c4c4c4c4c4c4c4,0xffff0a0affff0a0a,0xf5f50000f5f50000,0xfafaf0f0fafaf0f0,0xcccc4444cccc4444,0xf0f0fafaf0f0fafa,0xf0f05050f0f05050,0xc0c00000c0c0],[0xc000c000c000c00,0xffff0c0cffff0c0c,0xc0c00000c0c,0xcc000000cc00,0x8888000088880000,0xf0f0fcfcf0f0fcfc,0xf0f03030f0f03030,0xff003300ff003300,0xf0000000f000,0xf0000000f000000,0xf0000000f00,0xc0ccccc0c0ccccc,0xf00ff000f00ff00,0x3333303033333030,0xff00f000ff00f000,0xa0a0aaaaa0a0aaaa],[0xcccccc00cccccc,0xfff0f0f0fff0f0f0,0xccccffccccccffcc,0xf0f000f0f0f000f0]]
def s20_P_3 : List (List Nat) := []
def s20_d_3 : List (List Nat) := aC s20_W 1 [1151924]
theorem s20_l_3 : af true s20_T 3 s20_d_3 := aj (nl := 0) (nx := []) (aD s20_P_3 0 []) s20_cfg (ak true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := ae s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := by decide +kernel
def s20_P_4 : List (List Nat) := [[1,39,6,2,15]]
def s20_d_4 : List (List Nat) := aC s20_W 30 [0x49432c5024be0d35,0x5604fa3501433b50,0x753c253995615399,0xd35153997504fa3,0x9d95016934c5604f,0x93950119d9756011,0xa402198a39505c21,0x8501291939502198,0xc5012196c5011939,0x9501201d55012197,0x50129a095111d250,0xa501533b5012aa09,0xa501aad93501d939,84058889353567545,5256337040131125]
theorem s20_l_4 : af true s20_T 4 s20_d_4 := aj (nl := 1) (nx := s20_x_3) (aD s20_P_4 9 [4567609632]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := ae s20_d_4
theorem s20_n_4 : 30 = s20_d_4.length := by decide +kernel
def s20_P_5 : List (List Nat) := [[1,0,4,3,2,7,5,10,21,15,8,43,6,46,13]]
def s20_d_5 : List (List Nat) := aC s20_W 175 [0x601241d35bc12535,0x3612535b5012535b,82916071837946325,83067231619390773,82389936868500533,0x60cc494350124b35,82532323507343827,0x57b1253501436b86,0x67be92435012a1d3,0xa61253ca501253ca,0x61243ca76122943c,0x4943a960243a95a,0x43b1d604943a9766,0xc1d36012432c6012,0x8b60243a9dc60124,0xf9601438b8601253,0x961253f976122953,83197817397602623,0xb01242a602d1d435,0x4892a60124992a69,0x1242a601252a5601,0x43e1d601242a8660,0xf1d366014ec36012,0xab7660143ab60124,0x69356014d9360143,0x2d24350127935012,0x2439966014399600,0xfa35024fa399603c,0x5399501253996024,0x1589360143997612,0x1434c60158937660,0xbb43660169893660,0x312d601bb4376601,0xb25350fc24350124,0x24b93661cb4351c,0x30a76604b930a6db,0x96000d24b93604b9,82253405629096512,81790511233519765,82201097222111382,0x6028a43501240986,0x6014339860125339,81519531564282413,0x2195396016a21956,0x219eb50121939501,0x29195601219fb501,0x1957660121956012,0xd53601219586012,0x960132d250960121,0x242d509601210d50,0x39096016a2509601,0x960122950960125,0x9860125097660125,0x936012552d501250,0x2d5015d93766015d,0x33960fc253501256,0x35028a5339605c25,0x86012953396028a5,0xc6012572d5015339,0xa601257c36012536,0x535db12535012535,0x9a5012539a6120d2,0xaa53601253a50123,0x1a2535012aa35012,0x230d359602c95350,0x935950123595a601,0x9359601a23595612,0x598602c93595012c,0xc6018c24361e923,0xd3501430c7660143,0x43501292d3501282,0x43502c9435a601a2,0xc3601243a2d602c9,0xd350141c37660141,0xd5012c2d35012b2,0xd6014340d512434,0x6601240b60126935,0x12690b6601260d69,0x930b601260d69560,0xda36012690b50126,0x791b560c94356014,0x241b502b241b5012,0x93a60127933a601a,0x3a5012793a501247,0x3601a270d3501a24,0x502b2793502b2479,0x12793d2d601a2793,0xc94375014da3760,0x2ac7a5080d24da36,0xa39c60127ae2d501,295]
theorem s20_l_5 : af true s20_T 5 s20_d_5 := aj (nl := 30) (nx := s20_x_4) (aD s20_P_5 323 [0x10105212b00f4025,0x109720f127302730,0x1010101010161010,0x820f16820f160606,0x4040206403105119,0x10710f920f103906,0xf6c20f02939a20f,0xf410f0190a20f41,0x929b00f039d20fa2,0xd20f920f0c20f294,0xff20f4975729549,0x39061016030f503,0x610f019606050406,0xf070590920f703,0x870230f130f590b,0x7530f430f330f072,0x830f009730f630f0,0x4930f0808080020f,0x130f630f40808080,0x804230f08a30f57,0x594b30f09059730f,0x9d30f24c30f0097,0x30f29130f2020090,0xf040f4f30f710fe,0x30f3330f01024923,0xf0610f530f0120f4,0xf0202730fe30f630,0x101010313930f830,0xf30f1f30fc30f703,0x2d30f52a30f140f3,0x103031240f51040f,0x10f1610f13710f13,0xf10340f340f40314,0x2505050101041110,0x9031900f131900f1,0xf1932810f4440f01,1088]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := ae s20_d_5
theorem s20_n_5 : 175 = s20_d_5.length := by decide +kernel
def s20_P_6 : List (List Nat) := [[0,1,2,3,5,4,9,6,7,8,10,11,14,17,13,15],[16,18,87,88,177,179,19,82,86,113,119,165,20]]
def s20_d_6 : List (List Nat) := aC s20_W 182 [82249752154022966,82256281664306086,0x2f2d3501243ba876,0xd243603d01243601,0x4360125390d60113,0x436012436b601cc2,0xa9601243ca67b012,0x97024943a9601253,82255113433027642,0x43a98701243a9776,0x24360e9243a96012,0xf96012438b60123d,0x70122943f9701253,0x1243f977601243f9,0x233d3501243f9870,0x3d4360143d243601,0x2a601253a0d60125,0xea601242a5012489,0xb60124ec36012893,0x370124d93601243a,0x9b0124369b012489,0x48939970124363d6,0x5893601243996012,0x8936601248937012,0x9387014893766014,0x360124373d601248,0x601243b0d601bb24,0x124393d683d01243,0x1253ea601cb24360,0x143ea7660143ea60,0x243a3d60124eb360,0xb930a60125b93601,0x937012294b937024,0x70124b937760124b,0x24b934a60124b938,82200932708059488,0x6a2453701253c0d6,0x453397016a243601,0x43fb601243396012,0x4537012294537012,0x5387012453776012,0x95501253b3d60124,0x5095012530960121,0xa25360125d936012,0x339601253b0d6016,0x3fb60125eb360125,0x30a6012495360125,0x2536012295360125,0x1253860125376601,0x12534a601e925360,0x1c3d24360125350,0xe3d2436012d3d436,0x590a601249359601,0x5960122935960123,0x9860123597660123,0xa601e92359601235,0x6012430c60123594,0x1230d4360249430a,0x2436d0d012494370,0xa701243f3d6d0d01,82249680299529269,92679372722705463,0x2494387014943766,0x41c360249434a601,0x24360124304d6012,0x4360124314d6db01,0x76601430a60120d2,0x60e92430a601430a,83672242187416141,82247100616819574,0x6012438612294386,0x7601294366122943,0x24350d701e922943,0x6936601246937601,0x6935601269360124,0x43766012344d6012,0x4d24366014386612,0x33a7701241b76015,0x43a501243a760124,0x937701270d376012,0x9360127937601247,0x9436012793501247,0x437602b243760122,0x2435011a243601a2,0x243876601243601a,0x24364d8701438761,0x4da360124da38701,0x4387080d24386012,0x43602c94386012c9,0x438702c9435012c9,0x360124374d601e92,0x601243dc6084d124,0x294d34a60e92434a,0x47a360127a34a601,0xd24360127a35012,1281196515344]
theorem s20_l_6 : af true s20_T 6 s20_d_6 := aj (nl := 175) (nx := s20_x_5) (aD s20_P_6 1870 [0x5405820f01720f05,0x46a20f920f504208,0xf5720f06921b20f5,0xc20f29052a20f920,0x405404d20f50948,94330345345912577,0x130f030f5405d20f,0x5050520690d20f1,0x30f06450420230f4,0x405530f61430f53,0xf305730f01630f05,0xf930f54606542830,0xf0151c30fb30fa30,0xf930f1630f01430,0x12139139121269a3,0x47917947901230f0,0x60f30fe30fd30f1,0x124040f041b30f06,0x15210140f41e30f2,0x4240ff30fc30f014,0x830f012104530f01,0x54340f189189091,0x64440f5198450404,0x5269440f0525540f,0x20740f640f50690,0xf58840f519640f06,0x9459740f094940,0x403029540425540f,0x252302304050a40f,0x216c40fb40f16120,0xf40f64e40f56d40f,0x709417906024050f,0x17097e9671150f01,0xf450f67109350f0,0x291615941597155,0x21291b40f86f9591,0xa914023089901086,0x40f291780950f340,0x290a50f29029610c,0x9d50f1c50f4b50f1,0xf629f50fe50f102,0x912e40f121060fa5,0x810f50fe50f10129,0x1029f40f260f160f,0xf9450fe90d40f862,0xf8160f360f29a50f,0xf60196862626460,0x780819260f060f55,0x717901709050f291,0x2760f0660f560f1,0x9010190860f14014,73626638226751898,0x41a60f02960f059,0x80201960f010a912,0x6020802a60f560f0,0x71601094189660f0,0x1391230391097171,0xf412091717170170,0xfc60f71717109b60,0xf717010e91701d60,0xf061412170421c60,0x17e60f1209417d60,0x70ff60f15271717,0x270f40a512121212,0x1302570f470f370f,0x89901080161f60f8,0x70f191712041010,0x8670f1646a916191,0x109870f61191a019,0xf597171717160139,0x70f8592016020270,0x520180160f190f93,0xf06470f19171208,0x70f2917121291926,0x70f010a529870f05,0xb70fa70f10a25219,0xf70fe70fd70fc70f,0xf180f080f1510f12,0x510f1510f380f280,0x52525269480f0525,0x680f580f69252692,0x2980f880f1780f52,0xc80fb80fa80f1691,0xf1521269169d80f,0xfe50f1aa70f159e8,0xf090ff80f5910f50,0x181a01205880fb70,0x13901190f5020310,0x5250101960f0290f,0x90f1490f39390f10,0xfd70fc70f192025,0x90f690f119010198,0x70f189890f152127,0x1397171990f0139e,0xf201a90f01692139,0x13913917f70f1220,0x31b90f017139152,0x1d90fc90f010152,0x40f205a80f080f03,0x31059690f020106,0x2058b80f180f320f,0xf90f3e90f80f80f,0xa0f1a0f00a0f5023,0xc80f280f3a0f3392,0x20303190090f740f,0xf04a0f103901205,0x29790f029d80f38,0x3075230313139131,0x3039211a010a2301,0x1389041059041029,0x36a0f2a037917303,0x5903070705207030,0xf08087a0f02a3590,0x90f1937a0f0382a0,0x2903198a0f37050f,0xf029aa0f9a0f070,0x7ba0f3032a8917ba,0xf017179307052039,0xa0fda0f171679ca0,0x162a10906010417e,0x204034917103049,0x2140230202fa0f01,0x2416014b9300b0f1,0xf1c92b0f4931214,0x63606a0fb90f49d3,0x3e30f03049710493,0x30f3434930da0fe9,0xc90943603ea0f6f,0x7171414212101401,0x6b0f5b0f714b0f01,0x404420f0c910109,0x1c90f013b60f202,0xf1209b9302027b0f,0x201c10f0401308b0,0x5b0f01d904d90f01,0x36b0f0403c60f403,0x14243010b914d60f,0x1019402030602010,0x101090306b9340a9,0x60c910402902010,0x10f0f9520f9b0f06,0x830d9ab0f07a0f37,0x460f20cb0f8bb0f5,0x180120120184180,0xf80bb0feb0fdb0f8,0xffb0f8130380460,0xf83180c20f1c0f0c,0x3031802180180840,0x306203038990808,0x31090203c0f32c0f,0x4c0f190194193031,0x203066c0f5c0f30,0xf050190947c0f19,0x306ac0f349c0f8c,0xa91905023040a0f5,0xc0f190306bc0f370,0xf1906061cc0f1908,0x30199c0f7c0f04c0,79097796720843791,0xf19119016012016,0x1190940f131606fc,0xd905930311902160,0xf070405c0fe10f0,0x10f0306b93dc0fcc,0x10f0ac0f0906c0fd,0x60430ec0f10bc0f6,0xf13131313109030,0x601d10f009606161,0x318a0f610f03a0f1,0xb0f0303899010830,0x201d0f30d0fab0f9,0x912d0f2c0f020940,0xf2c0f2912912012,0x902d0f704f10f00d,0x9b10f049030c94,0xa0f1093c0f04913a,0x9013049014901409,0xf009b10f00913a14,0xf3a04a0f13a01b10,0xc0f2b0f014901aa0,0x923ba0f1d91d0f3,0x320120431313601,0x31340fb93121423,0x703910930140093,0x4142121301307093,0x10f1701701760171,0xf00914d0f093d0f8,0x5d0f01810f009810,0x1204620f03039739,0xc949049049e60f20,296387646332992]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := ae s20_d_6
theorem s20_n_6 : 182 = s20_d_6.length := by decide +kernel
def s20_P_7 : List (List Nat) := [[0,5,1,2,6,9,3,12,7,11,4,10,16,13,17,72],[106,14,147,19,168,171,182,183,18,214]]
def s20_d_7 : List (List Nat) := aC s20_W 20 [0x124390d601243ba6,0x1243f9601243a960,0x24893601243a0d60,0x24b93601243ea601,0x6012535012453601,0x6012359501243c0d,0x6012430a60124943,0x7660124360122943,0x2436012438601243,1255013745129]
theorem s20_l_7 : af true s20_T 7 s20_d_7 := aj (nl := 182) (nx := s20_x_6) (aD s20_P_7 650 [0xf193820f720f1319,0x931b20fa20f51920,0x9e20fd20f13c20f1,0x30f19101f20f3131,0x13330f230f1130f0,0xf630f530f1430f3,0x19a30f930f830f73,0xf193131c30fb30f,0xf040ff30fe30f1d3,0xf340f240f193140,0xf3101540f313144,0xf24940f269740f64,0xfd40fc40fb40fa40,0xf693050ff40fe40,0xf350f250f524215,0xf26934242550f45,0x50f0850f750f2465,0xc50f693b50fa50f9,0x43402e50fd50f042,0x60ff50f650f940f,0x460f360f260f160f,0x60f3760f660f560f,0xb60fb40f279960f8,0xe60fd60f850fc60f,0xf150f3f60f24f50f,0xf24279389160fc50,0x4370f270f170f070,0xf670f570f3470f42,0x9430ff20f920f770,0xf870f540fd30f38,0x89c70fb70fa70f97,0xff70f89e70f3d70f,0xf380f280f180f080,0xf0680f793580f480,0xf880fa50f780fe40,0x6062793980f64060,0xfb80f4a80f680f3,0xff80fe80fd80fc8,0x9132139139190f09,0xf2391391530f7513,0xf242423290f23940,0xf27992a80f424e70,0xf790f690f590f490,0xfa90f5997990f890,0xe90f7d90fc90fb90,0x90f24650f21910f1,0xa0f1a0f0a0f0997f,0x1910f012423a0f2,0x70f27260f402910f,0xf4a0f0997b80f40f,0x103015496a0f75a0,0x30f49a9630f50535,0x7a0f030b40f5490e,0x70f49a9360f50535,0xfb95c80f490080f0,0xc9aa0f0a9490f9a0,0xea0fda0f0505ca0f,0xa20f8a9fa0fc9b9,0xb0f80f30f86730f8,0xf0350f250f810810,0xf170f86460f8d50,0x2b0f1b0fd80f8018,0xf8a50f04b0f3b0f,0xa0f06b90fa90f35b,0xa0fe9d9ea0fda0f4,83896454679064220,0x3039b0f291d99a0f,0xf0cb0f1bb0fab0f,0xfeb0f303db0f29e4,0xfb901c0f0c0ffb0,0x610713c0f6790f2c,0xfd96c0f5c0f4c0f,0xf296830f505297c,0x5e50f0450f529004,0x280f270f296560f,0xa0f06c90f5e80f29,0x1069c0f8c0fd9b95,0xf09850f01ac0f09,0xa0f7c0fe90cc0fbc,0xfec0f107dc0f590,0xc0fc901d0f0d0ffc,0x59930f090b20f092,0x90550f090140f09,0x380f370f0959660f,0x90590d90ff80f090,0x92d0f9c0f8c0fe9c,0x7321361f91f91f95,0x50f24242f961a30f,0xf46480f243d0f23f,0xd0f4d0f6490f2090,0x6fa0f6a0f70a0f25,0x21a10f10a70a2d0f,0xf8d0f2437d0f060f,0xbd0f0790fad0f9d0,82226598271461903,0x60f402a10f01a10f,0xf7190f40580f277,684265]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := ae s20_d_7
theorem s20_n_7 : 20 = s20_d_7.length := by decide +kernel
def s20_P_8 : List (List Nat) := [[2,12,39,40,41,42,43,44,45]]
def s20_d_8 : List (List Nat) := aC s20_W 1 [74805]
theorem s20_l_8 : af true s20_T 8 s20_d_8 := aj (nl := 20) (nx := s20_x_7) (aD s20_P_8 26 [0x1e20f8765014320,0x230f130f030ff20f,0x30f530f430f1330f,0x30f930f830f730f6,10]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
theorem s20_L : bj true s20_R s20_T 9 := aq s20_B s20_l_8 (by decide +kernel)
def s21_T : Nat := 16928163402653428460
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s21_B : ay s21_T s21_R s21_E = true := by decide +kernel
theorem s21_s_0 : ab true s21_R s21_T (3855,3,[0,1,3],false) := ad (w := 0) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List aJ := [(3855,3,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, ab true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s21_t : bc := (s21_C.map (aX true s21_Z),[],[[]],[2,3,5,9,11,14],[1,4,10,12])
set_option maxRecDepth 100000 in
theorem s21_tp : aQ true s21_R s21_T s21_t := aF (aA s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,512,2048,16384]
def s21_QM : List Nat := [2,16,1024,4096]
def s21_C16 := ae s21_t.cuts
def s21_K16 := ae (s21_t.kws.map aH)
theorem s21_cfg : aK true s21_R s21_T s21_E s21_t 1 1 15 6 4 16 1118481 16777215 s21_PM s21_QM s21_C16 s21_K16 := az s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P_4 : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := aC s21_W 1 [205060]
theorem s21_l_4 : af true s21_T 4 s21_d_4 := aj (nl := 0) (nx := []) (aD s21_P_4 1 [0]) s21_cfg (ak true s21_T 3) rfl rfl (by decide +kernel)
theorem s21_L : bj true s21_R s21_T 5 := aq s21_B s21_l_4 (by decide +kernel)
def s22_T : Nat := 4390157430297524460
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,10,26)]
theorem s22_B : ay s22_T s22_R s22_E = true := by decide +kernel
theorem s22_s_0 : ab true s22_R s22_T (1431655765,6,[1,2,3,4],false) := ad (w := 0) s22_B s9_B s9_L (by decide +kernel)
theorem s22_s_1 : ab true s22_R s22_T (4294901760,6,[0,1,2,3],false) := ad (w := 16) s22_B s6_B s6_L (by decide +kernel)
theorem s22_s_2 : ab true s22_R s22_T (4278255360,6,[0,2,1,4],false) := ad (w := 8) s22_B s6_B s6_L (by decide +kernel)
theorem s22_s_3 : ab true s22_R s22_T (65535,5,[2,1,0,3],false) := ad (w := 0) s22_B s21_B s21_L (by decide +kernel)
theorem s22_s_4 : ab true s22_R s22_T (21845,3,[2,1,3],false) := ad (w := 0) s22_B s1_B s1_L (by decide +kernel)
theorem s22_s_5 : ab true s22_R s22_T (1140868096,3,[2,4],false) := ad (w := 10) s22_B s2_B s2_L (by decide +kernel)
theorem s22_s_6 : ab true s22_R s22_T (1347420160,3,[1,3],false) := ad (w := 20) s22_B s2_B s2_L (by decide +kernel)
theorem s22_s_7 : ab true s22_R s22_T (2852126720,3,[1,2],false) := ad (w := 25) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List aJ := [(1431655765,6,[1,2,3,4],false),(4294901760,6,[0,1,2,3],false),(4278255360,6,[0,2,1,4],false),(65535,5,[2,1,0,3],false),(21845,3,[2,1,3],false),(1140868096,3,[2,4],false),(1347420160,3,[1,3],false),(2852126720,3,[1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, ab true s22_R s22_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := bx 8 [4506900041695312,16386]
def s22_t : bc := (s22_C.map (aX true s22_Z),[],[[]],[2,5,6,11,12,14,15,18,19,21,22,23,26,27,28,29],[0,1,4,8,9,10,17,20,24,25,30,31])
set_option maxRecDepth 100000 in
theorem s22_tp : aQ true s22_R s22_T s22_t := aF (aA s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,32,64,2048,4096,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,268435456,536870912]
def s22_QM : List Nat := [1,2,16,256,512,1024,131072,1048576,16777216,33554432,1073741824,2147483648]
def s22_C16 := ae s22_t.cuts
def s22_K16 := ae (s22_t.kws.map aH)
theorem s22_cfg : aK true s22_R s22_T s22_E s22_t 8 8 4095 16 12 4096 (ofL [281543712968705,281543712968705,281543712968705,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s22_PM s22_QM s22_C16 s22_K16 := az s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccc0000cccc0000,0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0x3300ff003300ff00,0xccc0ccc0ccc0ccc,0xeeeeaaaaeeeeaaaa,0x3030f0f03030f0f0,0xfaaafaaafaaafaaa,0xff000000ff000000,0xeaeaeaeaeaeaeaea,0xcccc00cccccc00cc],[0x3f003f003f003f00,0xc000c000c000c000,0xcc00cc00cc00cc00,0xff000000ff00,0xf000ff00f000ff00,0xc0c0c0c0c0c0c0c,0xc0f000f0c0f000f0,0xfcfcf0f0fcfcf0f0,0xffaaaaaaffaaaaaa,0xeeeeaaeeeeeeaaee,0xf000f000f000f00,0x3030f0303030f030,0x3000f0003000f000,0xcf000f00cf000f00,0xcccc0000cccc,0x3300330033003300],[0x5500550055005500,0xf0f00000f0f00000,0xf0f00000f0f0000,0xcfcc0f00cfcc0f00,0xfc00f000fc00f000,0xf3f0fff0f3f0fff0,0x3000f0003000f00,0xc0c000c0c0c000c0,0xc0c00000c0c00000,0x3f3f00003f3f0000,0xeaaaeaaaeaaaeaaa,0xf300f300f300f300,0xc000cc00c000cc00,0xfcccf000fcccf000,0xc0ccc0ccc0ccc0cc,0xccc00cc0ccc00cc],[0xfafafafafafafafa,0x5050505050505050,0x3222faaa3222faaa,0x3232fafa3232fafa,0xeaeaaaaaeaeaaaaa,0xfbaafbaafbaafbaa,0x3f0f33003f0f3300,0xeaeeeaeeeaeeeaee,0x3f0033003f003300,0xfcccffccfcccffcc,0x3000330030003300,0xe0e0e0e0e0e0e0e0,0xeeee0000eeee0000,0xc8c8c8c8c8c8c8c8,0x2a2a2a2a2a2a2a2a,0x4040404040404040],[0x5454545454545454,0xfc00fc00fc00fc00,0xfcfc0000fcfc0000,0xcfcf0000cfcf0000,0xcc000000cc000000,0xbbaabbaabbaabbaa,0xc0f0c0f0c0f0c0f0,0xccff0000ccff0000,0x2222aaaa2222aaaa,0xff003300ff003300,0xc0c0f0f0c0c0f0f0,0xaaa0aaa0aaa0aaa,0xf0000000f0000000,0xfff00000fff0000,0xafafaaaaafafaaaa,0xc0c0ccccc0c0cccc],[0xaaaaaa00aaaaaa,0xcccccc00cccccc,0xeeeeeeeeeeeeeeee,0x4444444444444444,0x5555000055550000,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0x3333000033330000]]
def s22_P_3 : List (List Nat) := []
def s22_d_3 : List (List Nat) := aC s22_W 4 [0x4382909421929094,0x60a02a43916909]
theorem s22_l_3 : af true s22_T 3 s22_d_3 := aj (nl := 0) (nx := []) (aD s22_P_3 0 []) s22_cfg (ak true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := ae s22_d_3
theorem s22_n_3 : 4 = s22_d_3.length := by decide +kernel
def s22_P_4 : List (List Nat) := [[1,8,9,10,11,6,0]]
def s22_d_4 : List (List Nat) := aC s22_W 37 [0x4910795491590795,0x29c9521907295f9,0x9095439199095219,0x4a05211903a54232,0x91a5261902952119,0x8521190d9521902,0xaa05211950951619,0x3852e90d9352119,0x953095ba10385e96,0x603829514a03852e,0x5153809525329095,0x8520d93da5ca6038,0x8095391608560d93,0x59b523915095163,0x9a95391089a9521,0x3095391606953910,0x32a5160a06951669,0x2a5210a0ea56069,8458]
theorem s22_l_4 : af true s22_T 4 s22_d_4 := aj (nl := 4) (nx := s22_x_3) (aD s22_P_4 17 [0x443332621210510,4]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := ae s22_d_4
theorem s22_n_4 : 37 = s22_d_4.length := by decide +kernel
def s22_P_5 : List (List Nat) := [[0,2,1,3,6,14,8,10,11]]
def s22_d_5 : List (List Nat) := aC s22_W 89 [0x2159089621053ab6,0x590fa64215907964,0x5764215900b6421,0x762159075a62159,0x6215907a96249159,0x7621590554215907,0x96421730964211b0,0x4211b08964108937,0x1073796421893096,0x1037964160379649,0xbb07649103795449,0x1907642073296421,0x573621190576421,0x91076205732962e9,0x910764f921076423,0xc9642cb2b106f924,0x6205329c96211905,0x9160996f924910c9,0x9930964391099543,0x993642103b36416,0x36a642103db641b9,0x36421033a641b90,0x936426032964214a,0x103641603864210d,0x329642153096424b,0x852119029521190,0x51a6216190562119,0x5362e91038621190,0x3a62ba105362e960,0x296214a053621053,0x1a62605329621038,0x862105d936205329,0x386210383a616053,0x38621038da62ca10,0x16056160385210d9,0xb105362391055239,0x1530952165309624,0x391089621aa05362,0x60a9542391009642,0x9a96160893a96391,0x5b6160693516030,0x6b642103fb6421eb,0x3641b903b3642103,0x41b9036b640c1b90,0x10a069541b9031c6,0x6932a621069ea362,528]
theorem s22_l_5 : af true s22_T 5 s22_d_5 := aj (nl := 37) (nx := s22_x_4) (aD s22_P_5 202 [0xf16020216026010,0x3241077213232090,0xf0231883124900f1,0x21321013c00fc00,0x541d00f20132d00f,0x50110f010f87f00f,0x10f53310f103210f,0x510f41410f0310f0,0x10f710f0610f110f,0x810f01910f710f38,0xa10fa10ff00f5101,0xc10fb10f010fb10f,0x10f2610f210f110f,0x1d10fb10f710f303,0xf03e10f10a10f10,0x20f03f10ff10f81,0xf0120f020fe10f3,0x420f1320f120f22,0xf02220f320f0201,0xfd10fc10f910f41,0xf320fc00f520f51,0x620f520f720f262,0xf620f820f520f01,0x820f0a20f2720f92,0x2131213232010102,0x20f121c20fb20f23,0xa20fc20fb20f29]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := ae s22_d_5
theorem s22_n_5 : 89 = s22_d_5.length := by decide +kernel
def s22_P_6 : List (List Nat) := [[0,1,2,3,6,17,21,23,4]]
def s22_d_6 : List (List Nat) := aC s22_W 78 [0x6213c0354212c036,0x627b1053642104c3,0x5416037a6210538b,0x421590737491037a,0x6421590542159076,0x4210736c7421075c,0x2108936421078937,0x1037964210737974,0x730b742107fa3742,0x5736421057374210,0x60737210735a6210,0x736424910737421,0x7c521073a962491,0x9c103548c1035421,0x422b103642107362,0x49103c9621053c96,0x6210bc3521ac0352,0x218a099374160993,0x10cc542109939a74,0x1ec0354210dc3642,0x6a9a74218a036a72,0x3296421190542103,0x6053742103864210,0x1905521190536421,0xe9105362105fc521,0x2105386210532962,0x1a62160536210385,0xd103521053521053,0x10d36216035a6200,0x9105423916064210,0x89374216020d6423,0x9642160309742160,0x421630d037421030,0x603a9542160340d7,0x21050d542105b361,0x1b9036421060d364,0x4f9210541b903542,0x491070d5f9249105,0x2106935210380d52]
theorem s22_l_6 : af true s22_T 6 s22_d_6 := aj (nl := 89) (nx := s22_x_5) (aD s22_P_6 598 [0x2020102020202120,0x2102012120800f23,0x1202020201020210,0xf1b00fa00f900f0,0xfe00fd00f010c0,0x50210f20152010ff,0xf310f0201501012,0x36702610f6410f90,0x3136810f6a00f031,0x10fb10fa10f910f0,0xc00f13d10f1b00fc,0xd10f1313e10f1213,0x183f10f210fd00f0,0x101010120f020f10,0x220f0201012e00f0,0x3320f021410f910f,0xf00f21313a10f032,0xf810f032301420f0,81083416540355344,72379755256742145,0x20f013810102520f,0xf032101010720f16,0x320303030101820,0xf010101a20f920f,0x20fc20f0102313b2,0x314203031302023d,0x412f20f020e20f31,0x30f31232301e10f2,0xf13d10f131130f00,0x3330f1030f013230,0x530f4202323430f0,0xf430f0230f1030f,0xf420240401313163,0x30f830f302140730,0x2424620ff10f0249,0x13031030b30fa30f,0x181020fc30f31313,0x801210e30fd30f10,0xf3730f040f0f30f3,0xf120f140f3131830,0xf30f0340f240f720,0xf320930f303440f1,0x640f540f0140fc30,0xf03940f840f740f,0x31c40fb40fa30fa4,0x240fd30ff30fd40f,0x40fe40fa40f540f0,0xb30f0103050f101f,0x20203103010340f1,0x50f0301010102101,0x21b40f2920f250f1,0x20f201220f350f21,0x50f02101010c40fa,0x250f01450f7910f1,0x137550fe40fb20f7,0x2f40f630f410f03,0x50f650f142131212,0x750f01550f0450f3,0x20f1213210101012,0xc20f131313850f0c,0x13f20f2d20f950f0,0xc50fb50fa50f1313,0x2320320f1313d50f,0x2323820f0420f23,0x60ff50f1e50f0202,1695482112]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := ae s22_d_6
theorem s22_n_6 : 78 = s22_d_6.length := by decide +kernel
def s22_P_7 : List (List Nat) := [[0,1,2,3,4,5,7,21,41]]
def s22_d_7 : List (List Nat) := aC s22_W 23 [0x103a0d642190d036,0x1038b6427b103642,0x3b0d6421037a642,0xd10364210736421,0x3d0d642103c9642c,0x36a6421099364210,0x1053542105364210,0x2103e0d621035a52,0x421031a642160364,0x421039a64218a036,0x5249103542491036,2163625]
theorem s22_l_7 : af true s22_T 7 s22_d_7 := aj (nl := 78) (nx := s22_x_6) (aD s22_P_7 370 [0x4900f21800f02020,0xf1212020201202,0x121212102b00f10a,0xf02020120c00f2,0xf021321210e00f2d,0x10f0110f010f2f00,0x410f010102310f62,0xf13810f710f610f7,0x1b10fa10f0103910,0xfe10f1d10f0c10f,0x101120f060020ff1,0x104320f15220f010,0xf1010520f10420f,0xf304420f0720f62,0xf040830170101082,0x20f0c20f2b20fa20,0xf20f304e20f0106d,0x30f320130f2030f0,0xf31313401026302,0x401a10f430f3033,0xf630f043431530f,0xc00fb00f03830f73,0xb30f08a30f930f34,0xd30f620fb10fc30f,72129058820121359,0xf0101140f01c10f,0x40f203010f30f324,0x201026540f0440f3,0x740f07640f1d00f5,0xf5a20f01d10f840f,0xf10140f1d30f530,0x40f15153a40f1394,0x30f1015c40f1010b,0xf2b20f10131510e,0x16d40f131231303,0xf050ff40f15e40f1,0x50f21313130f2c20,0x232302301e10f261,0xf250f20204232321,0x20f0f10fe00f5350,0xf453230450f2837,0x40f501020f010555,11]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := ae s22_d_7
theorem s22_n_7 : 23 = s22_d_7.length := by decide +kernel
def s22_P_8 : List (List Nat) := [[5,4,7,8,9,10,11,12,13]]
def s22_d_8 : List (List Nat) := aC s22_W 1 [4329525]
theorem s22_l_8 : af true s22_T 8 s22_d_8 := aj (nl := 23) (nx := s22_x_7) (aD s22_P_8 32 [0xfe00f8127065432,0xf0210f110f010ff0,0x610f1510f410f310,0x10f910f0810f710f,0xfd10fc10fb10f1a,225]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
theorem s22_L : bj true s22_R s22_T 9 := aq s22_B s22_l_8 (by decide +kernel)
def s23_T : Nat := 2304189318492200954
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem s23_B : ay s23_T s23_R s23_E = true := by decide +kernel
theorem s23_s_0 : ab true s23_R s23_T (13107,5,[0,2,3],false) := ad (w := 0) s23_B s14_B s14_L (by decide +kernel)
def s23_Z : List aJ := [(13107,5,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, ab true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s23_t : bc := (s23_C.map (aX true s23_Z),[],[[]],[3,4,7,8,11,12],[0,2,13,14,15])
set_option maxRecDepth 100000 in
theorem s23_tp : aQ true s23_R s23_T s23_t := aF (aA s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,128,256,2048,4096]
def s23_QM : List Nat := [1,4,8192,16384,32768]
def s23_C16 := ae s23_t.cuts
def s23_K16 := ae (s23_t.kws.map aH)
theorem s23_cfg : aK true s23_R s23_T s23_E s23_t 1 1 31 6 5 32 34636833 1073741823 s23_PM s23_QM s23_C16 s23_K16 := az s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s23_P_5 : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := aC s23_W 1 [205060]
theorem s23_l_5 : af true s23_T 5 s23_d_5 := aj (nl := 0) (nx := []) (aD s23_P_5 1 [0]) s23_cfg (ak true s23_T 4) rfl rfl (by decide +kernel)
theorem s23_L : bj true s23_R s23_T 6 := aq s23_B s23_l_5 (by decide +kernel)
def s24_T : Nat := 287671815721845758
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s24_B : ay s24_T s24_R s24_E = true := by decide +kernel
theorem s24_s_0 : ab true s24_R s24_T (21845,4,[1,2,3],false) := ad (w := 0) s24_B s11_B s11_L (by decide +kernel)
def s24_Z : List aJ := [(21845,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, ab true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s24_t : bc := (s24_C.map (aX true s24_Z),[],[[]],[1,2,4,5,9],[0,10,11,13])
set_option maxRecDepth 100000 in
theorem s24_tp : aQ true s24_R s24_T s24_t := aF (aA s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,16,32,512]
def s24_QM : List Nat := [1,1024,2048,8192]
def s24_C16 := ae s24_t.cuts
def s24_K16 := ae (s24_t.kws.map aH)
theorem s24_cfg : aK true s24_R s24_T s24_E s24_t 1 1 15 5 4 16 69905 1048575 s24_PM s24_QM s24_C16 s24_K16 := az s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P_4 : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := aC s24_W 1 [205060]
theorem s24_l_4 : af true s24_T 4 s24_d_4 := aj (nl := 0) (nx := []) (aD s24_P_4 1 [0]) s24_cfg (ak true s24_T 3) rfl rfl (by decide +kernel)
theorem s24_L : bj true s24_R s24_T 5 := aq s24_B s24_l_4 (by decide +kernel)
def s25_T : Nat := 287948677903744972
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,16,20),(3,0,8),(4,1,17)]
theorem s25_B : ay s25_T s25_R s25_E = true := by decide +kernel
theorem s25_s_0 : ab true s25_R s25_T (1431655765,6,[1,2,3,4],false) := ad (w := 0) s25_B s12_B s12_L (by decide +kernel)
theorem s25_s_1 : ab true s25_R s25_T (2863311530,6,[1,2,3,4],false) := ad (w := 1) s25_B s23_B s23_L (by decide +kernel)
theorem s25_s_2 : ab true s25_R s25_T (252645135,6,[0,1,3,4],false) := ad (w := 0) s25_B s15_B s15_L (by decide +kernel)
theorem s25_s_3 : ab true s25_R s25_T (858993459,6,[0,3,4,2],false) := ad (w := 0) s25_B s6_B s6_L (by decide +kernel)
theorem s25_s_4 : ab true s25_R s25_T (4294901760,5,[0,1,2,3],false) := ad (w := 16) s25_B s24_B s24_L (by decide +kernel)
theorem s25_s_5 : ab true s25_R s25_T (2694881440,4,[1,3,4],false) := ad (w := 5) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List aJ := [(1431655765,6,[1,2,3,4],false),(2863311530,6,[1,2,3,4],false),(252645135,6,[0,1,3,4],false),(858993459,6,[0,3,4,2],false),(4294901760,5,[0,1,2,3],false),(2694881440,4,[1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, ab true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := bx 14 [0x2130020030050040,9342757013368882,0x3231003131003201,0x320110323110000,1]
def s25_t : bc := (s25_C.map (aX true s25_Z),[],[[]],[7,8,11,12,13,17,18,20,25],[0,1,4,5,16,26,27,28,29,31])
set_option maxRecDepth 100000 in
theorem s25_tp : aQ true s25_R s25_T s25_t := aF (aA s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [128,256,2048,4096,8192,131072,262144,1048576,33554432]
def s25_QM : List Nat := [1,2,16,32,65536,67108864,134217728,268435456,536870912,2147483648]
def s25_C16 := ae s25_t.cuts
def s25_K16 := ae (s25_t.kws.map aH)
theorem s25_cfg : aK true s25_R s25_T s25_E s25_t 14 14 1023 9 10 1024 (ofL [1127000493261825,1049601]) (ofL [1152921504606846975,1073741823]) s25_PM s25_QM s25_C16 s25_K16 := az s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff000000ff0000,0xff000000ff000000,0xf0f00000f0f0000]]
def s25_P_5 : List (List Nat) := [[1]]
def s25_d_5 : List (List Nat) := aC s25_W 1 [40046678]
theorem s25_l_5 : af true s25_T 5 s25_d_5 := aj (nl := 0) (nx := []) (aD s25_P_5 1 [0]) s25_cfg (ak true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := ae s25_d_5
theorem s25_n_5 : 1 = s25_d_5.length := by decide +kernel
def s25_P_6 : List (List Nat) := [[1,0,3,14,4,12,7,9,11]]
def s25_d_6 : List (List Nat) := aC s25_W 3 [0x564263106421075,16945]
theorem s25_l_6 : af true s25_T 6 s25_d_6 := aj (nl := 1) (nx := s25_x_5) (aD s25_P_6 43 [0xf140800f041040,0x202500f16565655,0xf31202600f87331,868618237147232]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := ae s25_d_6
theorem s25_n_6 : 3 = s25_d_6.length := by decide +kernel
def s25_P_7 : List (List Nat) := [[2,3,13,10,14,15,0,16]]
def s25_d_7 : List (List Nat) := aC s25_W 1 [4337925]
theorem s25_l_7 : af true s25_T 7 s25_d_7 := aj (nl := 3) (nx := s25_x_6) (aD s25_P_7 11 [8131463754256]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
theorem s25_L : bj true s25_R s25_T 8 := aq s25_B s25_l_7 (by decide +kernel)
def s26_T : Nat := 283725599769362158
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
theorem s26_B : ay s26_T s26_R s26_E = true := by decide +kernel
theorem s26_s_0 : ab true s26_R s26_T (1431655765,7,[1,2,3,4],false) := ad (w := 0) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List aJ := [(1431655765,7,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, ab true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s26_t : bc := (s26_C.map (aX true s26_Z),[],[[]],[9,10,12,13,16,18,21,22,25],[0,4,8,20,26,27,29])
set_option maxRecDepth 100000 in
theorem s26_tp : aQ true s26_R s26_T s26_t := aF (aA s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [512,1024,4096,8192,65536,262144,2097152,4194304,33554432]
def s26_QM : List Nat := [1,16,256,1048576,67108864,134217728,536870912]
def s26_C16 := ae s26_t.cuts
def s26_K16 := ae (s26_t.kws.map aH)
theorem s26_cfg : aK true s26_R s26_T s26_E s26_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := az s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s26_P_7 : List (List Nat) := [[0]]
def s26_d_7 : List (List Nat) := aC s26_W 1 [4399365]
theorem s26_l_7 : af true s26_T 7 s26_d_7 := aj (nl := 0) (nx := []) (aD s26_P_7 1 [0]) s26_cfg (ak true s26_T 6) rfl rfl (by decide +kernel)
theorem s26_L : bj true s26_R s26_T 8 := aq s26_B s26_l_7 (by decide +kernel)
def s27_T : Nat := 12948046500200494
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s27_B : ay s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List aJ := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, ab true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := bx 0 []
def s27_t : bc := (s27_C.map (aX true s27_Z),[],[[]],[1,2,3,5],[0,7,9,11])
set_option maxRecDepth 100000 in
theorem s27_tp : aQ true s27_R s27_T s27_t := aF (aA s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32]
def s27_QM : List Nat := [1,128,512,2048]
def s27_C16 := ae s27_t.cuts
def s27_K16 := ae (s27_t.kws.map aH)
theorem s27_cfg : aK true s27_R s27_T s27_E s27_t 0 0 15 4 4 16 4369 65535 s27_PM s27_QM s27_C16 s27_K16 := az s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P_3 : List (List Nat) := []
def s27_d_3 : List (List Nat) := aC s27_W 1 [205060]
theorem s27_l_3 : af true s27_T 3 s27_d_3 := aj (nl := 0) (nx := []) (aD s27_P_3 0 []) s27_cfg (ak true s27_T 2) rfl rfl (by decide +kernel)
theorem s27_L : bj true s27_R s27_T 4 := aq s27_B s27_l_3 (by decide +kernel)
def s28_T : Nat := 9851774511022115000
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s28_B : ay s28_T s28_R s28_E = true := by decide +kernel
theorem s28_s_0 : ab true s28_R s28_T (61680,3,[3,1,0],true) := ad (w := 4) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List aJ := [(61680,3,[3,1,0],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, ab true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s28_t : bc := (s28_C.map (aX true s28_Z),[],[[]],[4,5,7,15],[1,6,13])
set_option maxRecDepth 100000 in
theorem s28_tp : aQ true s28_R s28_T s28_t := aF (aA s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,128,32768]
def s28_QM : List Nat := [2,64,8192]
def s28_C16 := ae s28_t.cuts
def s28_K16 := ae (s28_t.kws.map aH)
theorem s28_cfg : aK true s28_R s28_T s28_E s28_t 1 1 7 4 3 8 585 4095 s28_PM s28_QM s28_C16 s28_K16 := az s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P_3 : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := aC s28_W 1 [205060]
theorem s28_l_3 : af true s28_T 3 s28_d_3 := aj (nl := 0) (nx := []) (aD s28_P_3 1 [0]) s28_cfg (ak true s28_T 2) rfl rfl (by decide +kernel)
theorem s28_L : bj true s28_R s28_T 4 := aq s28_B s28_l_3 (by decide +kernel)
def s29_T : Nat := 16927605795639193544
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
theorem s29_B : ay s29_T s29_R s29_E = true := by decide +kernel
theorem s29_s_0 : ab true s29_R s29_T (65535,5,[1,3,0,2],false) := ad (w := 0) s29_B s21_B s21_L (by decide +kernel)
theorem s29_s_1 : ab true s29_R s29_T (16711935,4,[0,1,2,4],false) := ad (w := 0) s29_B s19_B s19_L (by decide +kernel)
theorem s29_s_2 : ab true s29_R s29_T (4278255360,4,[4,2,1,0],true) := ad (w := 8) s29_B s27_B s27_L (by decide +kernel)
theorem s29_s_3 : ab true s29_R s29_T (1431655765,4,[1,2,3,4],false) := ad (w := 0) s29_B s28_B s28_L (by decide +kernel)
theorem s29_s_4 : ab true s29_R s29_T (50529027,3,[0,3,4],false) := ad (w := 0) s29_B s1_B s1_L (by decide +kernel)
def s29_Z : List aJ := [(65535,5,[1,3,0,2],false),(16711935,4,[0,1,2,4],false),(4278255360,4,[4,2,1,0],true),(1431655765,4,[1,2,3,4],false),(50529027,3,[0,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, ab true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := bx 7 [4505799456194560,3449127379216]
def s29_t : bc := (s29_C.map (aX true s29_Z),[],[[]],[3,6,8,10,13,17,21,29,30],[0,1,2,5,12,20,24,26,28])
set_option maxRecDepth 100000 in
theorem s29_tp : aQ true s29_R s29_T s29_t := aF (aA s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,64,256,1024,8192,131072,2097152,536870912,1073741824]
def s29_QM : List Nat := [1,2,4,32,4096,1048576,16777216,67108864,268435456]
def s29_C16 := ae s29_t.cuts
def s29_K16 := ae (s29_t.kws.map aH)
theorem s29_cfg : aK true s29_R s29_T s29_E s29_t 7 7 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s29_PM s29_QM s29_C16 s29_K16 := az s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xff00ff00ff00ff00,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafafafafa,0xf0f0f0f0f0f0f0f0,0xeeeeeeeeeeeeeeee,0x3232323232323232,0xc8c8c8c8c8c8c8c8,0x5050505050505050]]
def s29_P_4 : List (List Nat) := []
def s29_d_4 : List (List Nat) := aC s29_W 4 [0x4825105275104635,272790800]
theorem s29_l_4 : af true s29_T 4 s29_d_4 := aj (nl := 0) (nx := []) (aD s29_P_4 0 []) s29_cfg (ak true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := ae s29_d_4
theorem s29_n_4 : 4 = s29_d_4.length := by decide +kernel
def s29_P_5 : List (List Nat) := [[1,7,2,8,9,10,5,6]]
def s29_d_5 : List (List Nat) := aC s29_W 4 [0x2510453261056326,1112943169603]
theorem s29_l_5 : af true s29_T 5 s29_d_5 := aj (nl := 4) (nx := s29_x_4) (aD s29_P_5 13 [0x7020654021301]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := ae s29_d_5
theorem s29_n_5 : 4 = s29_d_5.length := by decide +kernel
def s29_P_6 : List (List Nat) := [[1,2,3,4,0,7,8,9,10]]
def s29_d_6 : List (List Nat) := aC s29_W 1 [1069861]
theorem s29_l_6 : af true s29_T 6 s29_d_6 := aj (nl := 4) (nx := s29_x_5) (aD s29_P_6 20 [0x4320432180176051,17184]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
theorem s29_L : bj true s29_R s29_T 7 := aq s29_B s29_l_6 (by decide +kernel)
def s30_T : Nat := 9836030569660586416
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
theorem s30_B : ay s30_T s30_R s30_E = true := by decide +kernel
theorem s30_s_0 : ab true s30_R s30_T (65535,6,[0,1,2,3],false) := ad (w := 0) s30_B s10_B s10_L (by decide +kernel)
def s30_Z : List aJ := [(65535,6,[0,1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, ab true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s30_t : bc := (s30_C.map (aX true s30_Z),[],[[]],[4,5,7,8,11,23,27,31],[0,6,9,13,19,21,24,30])
set_option maxRecDepth 100000 in
theorem s30_tp : aQ true s30_R s30_T s30_t := aF (aA s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,128,256,2048,8388608,134217728,2147483648]
def s30_QM : List Nat := [1,64,512,8192,524288,2097152,16777216,1073741824]
def s30_C16 := ae s30_t.cuts
def s30_K16 := ae (s30_t.kws.map aH)
theorem s30_cfg : aK true s30_R s30_T s30_E s30_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s30_PM s30_QM s30_C16 s30_K16 := az s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s30_P_6 : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := aC s30_W 1 [4399365]
theorem s30_l_6 : af true s30_T 6 s30_d_6 := aj (nl := 0) (nx := []) (aD s30_P_6 1 [0]) s30_cfg (ak true s30_T 5) rfl rfl (by decide +kernel)
theorem s30_L : bj true s30_R s30_T 7 := aq s30_B s30_l_6 (by decide +kernel)
def s31_T : Nat := 3237011625050123500
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s31_B : ay s31_T s31_R s31_E = true := by decide +kernel
theorem s31_s_0 : ab true s31_R s31_T (43690,4,[1,2,3],false) := ad (w := 1) s31_B s7_B s7_L (by decide +kernel)
def s31_Z : List aJ := [(43690,4,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, ab true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s31_t : bc := (s31_C.map (aX true s31_Z),[],[[]],[5,6,7,10,11,13],[1,4,9,12,14,15])
set_option maxRecDepth 100000 in
theorem s31_tp : aQ true s31_R s31_T s31_t := aF (aA s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [32,64,128,1024,2048,8192]
def s31_QM : List Nat := [2,16,512,4096,16384,32768]
def s31_C16 := ae s31_t.cuts
def s31_K16 := ae (s31_t.kws.map aH)
theorem s31_cfg : aK true s31_R s31_T s31_E s31_t 1 1 63 6 6 64 1090785345 68719476735 s31_PM s31_QM s31_C16 s31_K16 := az s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s31_P_4 : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := aC s31_W 1 [205060]
theorem s31_l_4 : af true s31_T 4 s31_d_4 := aj (nl := 0) (nx := []) (aD s31_P_4 1 [0]) s31_cfg (ak true s31_T 3) rfl rfl (by decide +kernel)
theorem s31_L : bj true s31_R s31_T 5 := aq s31_B s31_l_4 (by decide +kernel)
def s32_T : Nat := 1079191527864536826
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s32_B : ay s32_T s32_R s32_E = true := by decide +kernel
theorem s32_s_0 : ab true s32_R s32_T (21845,4,[1,2,3],false) := ad (w := 0) s32_B s17_B s17_L (by decide +kernel)
def s32_Z : List aJ := [(21845,4,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, ab true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s32_t : bc := (s32_C.map (aX true s32_Z),[],[[]],[3,4,7,9,10],[0,2,8,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s32_tp : aQ true s32_R s32_T s32_t := aF (aA s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,16,128,512,1024]
def s32_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s32_C16 := ae s32_t.cuts
def s32_K16 := ae (s32_t.kws.map aH)
theorem s32_cfg : aK true s32_R s32_T s32_E s32_t 1 1 127 5 7 128 270549121 34359738367 s32_PM s32_QM s32_C16 s32_K16 := az s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s32_P_4 : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := aC s32_W 1 [205060]
theorem s32_l_4 : af true s32_T 4 s32_d_4 := aj (nl := 0) (nx := []) (aD s32_P_4 1 [0]) s32_cfg (ak true s32_T 3) rfl rfl (by decide +kernel)
theorem s32_L : bj true s32_R s32_T 5 := aq s32_B s32_l_4 (by decide +kernel)
def s33_T : Nat := 4539134736135503614
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s33_B : ay s33_T s33_R s33_E = true := by decide +kernel
theorem s33_s_0 : ab true s33_R s33_T (21845,4,[1,2,3],false) := ad (w := 0) s33_B s7_B s7_L (by decide +kernel)
def s33_Z : List aJ := [(21845,4,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, ab true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := bx 1 [0]
def s33_t : bc := (s33_C.map (aX true s33_Z),[],[[]],[1,2,4,6,7,9,11,13],[0,8,14,15])
set_option maxRecDepth 100000 in
theorem s33_tp : aQ true s33_R s33_T s33_t := aF (aA s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,16,64,128,512,2048,8192]
def s33_QM : List Nat := [1,256,16384,32768]
def s33_C16 := ae s33_t.cuts
def s33_K16 := ae (s33_t.kws.map aH)
theorem s33_cfg : aK true s33_R s33_T s33_E s33_t 1 1 15 8 4 16 286331153 4294967295 s33_PM s33_QM s33_C16 s33_K16 := az s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s33_P_4 : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := aC s33_W 1 [205060]
theorem s33_l_4 : af true s33_T 4 s33_d_4 := aj (nl := 0) (nx := []) (aD s33_P_4 1 [0]) s33_cfg (ak true s33_T 3) rfl rfl (by decide +kernel)
theorem s33_L : bj true s33_R s33_T 5 := aq s33_B s33_l_4 (by decide +kernel)
def s34_T : Nat := 12154274953883855020
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s34_B : ay s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List aJ := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, ab true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := bx 0 []
def s34_t : bc := (s34_C.map (aX true s34_Z),[],[[]],[2,3,5,11,15],[6,9,10])
set_option maxRecDepth 100000 in
theorem s34_tp : aQ true s34_R s34_T s34_t := aF (aA s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,8,32,2048,32768]
def s34_QM : List Nat := [64,512,1024]
def s34_C16 := ae s34_t.cuts
def s34_K16 := ae (s34_t.kws.map aH)
theorem s34_cfg : aK true s34_R s34_T s34_E s34_t 0 0 7 5 3 8 4681 32767 s34_PM s34_QM s34_C16 s34_K16 := az s34_B s34_tp (by decide +kernel)
def s34_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s34_P_3 : List (List Nat) := []
def s34_d_3 : List (List Nat) := aC s34_W 1 [205060]
theorem s34_l_3 : af true s34_T 3 s34_d_3 := aj (nl := 0) (nx := []) (aD s34_P_3 0 []) s34_cfg (ak true s34_T 2) rfl rfl (by decide +kernel)
theorem s34_L : bj true s34_R s34_T 4 := aq s34_B s34_l_3 (by decide +kernel)
def stop_T : Nat := 1098878175581825760
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,0,16),(5,8,40)]
theorem stop_B : ay stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : ab true stop_R stop_T (6148914691236517205,10,[1,3,5,4,2],false) := ad (w := 0) stop_B s13_B s13_L (by decide +kernel)
theorem stop_s_1 : ab true stop_R stop_T (3689348814741910323,9,[0,5,4,2,3],false) := ad (w := 0) stop_B s20_B s20_L (by decide +kernel)
theorem stop_s_2 : ab true stop_R stop_T (71777214294589695,9,[0,4,2,1,5],false) := ad (w := 0) stop_B s22_B s22_L (by decide +kernel)
theorem stop_s_3 : ab true stop_R stop_T (18446744069414584320,8,[0,3,1,4,2],false) := ad (w := 32) stop_B s25_B s25_L (by decide +kernel)
theorem stop_s_4 : ab true stop_R stop_T (17361641481138401520,8,[0,1,3,5,4],false) := ad (w := 4) stop_B s26_B s26_L (by decide +kernel)
theorem stop_s_5 : ab true stop_R stop_T (4294967295,7,[0,2,1,4,3],false) := ad (w := 0) stop_B s29_B s29_L (by decide +kernel)
theorem stop_s_6 : ab true stop_R stop_T (18446462603027742720,7,[2,5,3,1,0],true) := ad (w := 16) stop_B s30_B s30_L (by decide +kernel)
theorem stop_s_7 : ab true stop_R stop_T (5787213827046133840,7,[1,3,5,4],false) := ad (w := 4) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_8 : ab true stop_R stop_T (71777214277877760,6,[0,4,2,1],false) := ad (w := 32) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_9 : ab true stop_R stop_T (12297829379609722880,6,[3,1,2,4],false) := ad (w := 33) stop_B s23_B s23_L (by decide +kernel)
theorem stop_s_10 : ab true stop_R stop_T (57421771435671756,6,[0,2,4,5],false) := ad (w := 2) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_11 : ab true stop_R stop_T (3472328296227680304,6,[0,5,4,3],false) := ad (w := 4) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_12 : ab true stop_R stop_T (2459565876494606882,6,[2,3,4,5],false) := ad (w := 1) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_13 : ab true stop_R stop_T (6124988953138320640,5,[1,5,2,4],false) := ad (w := 8) stop_B s31_B s31_L (by decide +kernel)
theorem stop_s_14 : ab true stop_R stop_T (18374686483949813760,5,[0,1,5,2],false) := ad (w := 24) stop_B s32_B s32_L (by decide +kernel)
theorem stop_s_15 : ab true stop_R stop_T (16711935,5,[2,4,0,1],false) := ad (w := 0) stop_B s21_B s21_L (by decide +kernel)
theorem stop_s_16 : ab true stop_R stop_T (14699973487531969536,5,[0,2,5,4],false) := ad (w := 10) stop_B s33_B s33_L (by decide +kernel)
theorem stop_s_17 : ab true stop_R stop_T (65535,4,[0,2,1,3],false) := ad (w := 0) stop_B s19_B s19_L (by decide +kernel)
theorem stop_s_18 : ab true stop_R stop_T (56294136361779,4,[0,3,5,2],false) := ad (w := 0) stop_B s19_B s19_L (by decide +kernel)
theorem stop_s_19 : ab true stop_R stop_T (17361376567555522560,4,[5,3,1,0],true) := ad (w := 20) stop_B s34_B s34_L (by decide +kernel)
theorem stop_s_20 : ab true stop_R stop_T (361700864190383365,4,[5,4,3,1],false) := ad (w := 0) stop_B s34_B s34_L (by decide +kernel)
theorem stop_s_21 : ab true stop_R stop_T (2459565875921944576,5,[2,3,4],false) := ad (w := 33) stop_B s14_B s14_L (by decide +kernel)
theorem stop_s_22 : ab true stop_R stop_T (57420895262343168,4,[0,2,5],false) := ad (w := 18) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_23 : ab true stop_R stop_T (3472328295419215872,4,[0,3,4],false) := ad (w := 36) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_24 : ab true stop_R stop_T (14699749187159851008,4,[0,2,5],false) := ad (w := 26) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_25 : ab true stop_R stop_T (67555025202708480,4,[0,1,4],false) := ad (w := 36) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_26 : ab true stop_R stop_T (22518341739479120,4,[1,4,5],false) := ad (w := 4) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_27 : ab true stop_R stop_T (5570645,3,[2,4,1],false) := ad (w := 0) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_28 : ab true stop_R stop_T (1431633920,3,[3,1,2],true) := ad (w := 16) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_29 : ab true stop_R stop_T (50529027,3,[0,4,3],false) := ad (w := 0) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_30 : ab true stop_R stop_T (3674937296789962752,3,[0,5,2],false) := ad (w := 24) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_31 : ab true stop_R stop_T (3458817291183992832,3,[0,5,4],false) := ad (w := 12) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_32 : ab true stop_R stop_T (38281180948201472,3,[2,4],false) := ad (w := 35) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List aJ := [(6148914691236517205,10,[1,3,5,4,2],false),(3689348814741910323,9,[0,5,4,2,3],false),(71777214294589695,9,[0,4,2,1,5],false),(18446744069414584320,8,[0,3,1,4,2],false),(17361641481138401520,8,[0,1,3,5,4],false),(4294967295,7,[0,2,1,4,3],false),(18446462603027742720,7,[2,5,3,1,0],true),(5787213827046133840,7,[1,3,5,4],false),(71777214277877760,6,[0,4,2,1],false),(12297829379609722880,6,[3,1,2,4],false),(57421771435671756,6,[0,2,4,5],false),(3472328296227680304,6,[0,5,4,3],false),(2459565876494606882,6,[2,3,4,5],false),(6124988953138320640,5,[1,5,2,4],false),(18374686483949813760,5,[0,1,5,2],false),(16711935,5,[2,4,0,1],false),(14699973487531969536,5,[0,2,5,4],false),(65535,4,[0,2,1,3],false),(56294136361779,4,[0,3,5,2],false),(17361376567555522560,4,[5,3,1,0],true),(361700864190383365,4,[5,4,3,1],false),(2459565875921944576,5,[2,3,4],false),(57420895262343168,4,[0,2,5],false),(3472328295419215872,4,[0,3,4],false),(14699749187159851008,4,[0,2,5],false),(67555025202708480,4,[0,1,4],false),(22518341739479120,4,[1,4,5],false),(5570645,3,[2,4,1],false),(1431633920,3,[3,1,2],true),(50529027,3,[0,4,3],false),(3674937296789962752,3,[0,5,2],false),(3458817291183992832,3,[0,5,4],false),(38281180948201472,3,[2,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, ab true stop_R stop_T s := by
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := bx 872 [0x10510d1091002081,0xb00a00610110f007,0x800600f10c10d00,0x1041050320170070,0x404301300310a102,0x1400302101204231,0x433130102160421,0x100e12011e041012,0x2011614111603201,0x1191210110432140,0x2241022021115120,0x3201905304212405,0x540210220421110,0x101100b150141022,0x1104201202131203,0x220510421210323,0x1053021124041021,0x1200205203112000,72374262279766546,0x3021021032319052,0x4131203203132005,0x210423120422110,0x1051242322042132,0x5203113005322102,0x620311430300642,0x1043211052043020,0x5233112005322122,0x2320200311320200,0x4020115132219054,0x5134302005402112,0x2413220421210210,81070574872436818,0x2005324202005401,0x512320210542303,0x2243320052243020,0x3006015304213405,0x301200620101430,0x34302002001c054,0x4202005014332005,0x210511320200501,0x50143020054332,0x5423222005114302,0x1420200511420200,0x4031120042313053,0x1012005223132005,0x1430200410110530,0x3011043031320031,0x1013005013202004,0x501322200630540,0x3042121050331120,0x4332005013132005,0x1200511322200511,0x6032231320053310,0x1014323004111022,0x632540101300620,0x1143030032032321,0x2004333132006233,0x3101430300542313,0x64232031330065,0x3203006423223133,0x2320311300653321,0x3031330021112064,0x6523201013006204,0x300311520430300,0x3331330064050132,0x2005203012006224,0x542210210320430,0x3021134041021222,0x6403013033006015,0x3220632423311300,0x32041320050142,0x3202005205403113,0x303200423110513,0x31132010130032,0x1012006324233133,0x653311423300320,0x1232321054032021,0x2032003204032005,0x311101430300430,0x2020064020110130,0x4132004201101014,0x311300320100522,0x2054310130064152,0x2006531014323005,0x521430200303322,0x1130054052331130,0x4203032005205433,0x2432210320433200,0x1052054010130051,0x5331013005413202,0x430542313300642,90918617913295136,0x3202003014202001,0x3200303432200301,0x32243220052143,0x4203132003114202,0x3313200311423200,78552483079782466,0x3006203114323001,0x1422200520523311,0x2220043030320010,0x3003233132003034,0x2320210642320430,0x1062010143130054,0x3113033005324232,0x650201430300620,0x2043030050121022,0x6425223133006324,0x1432200311401200,0x1120030143020010,0x2003112032002013,0x211430200411322,0x2143020043021320,0x4322004303222003,0x3200421311200311,0x54331120042131,0x1014303005213132,0x601410210320623,0x3030062031140330,0x5203113006532014,0x620311423300421,0x343220020143020,0x3232005234302002,0x2200323433200430,0x31142220031343,0x5324102204223132,0x1303200410420210,0x62243031330054,0x3113006324223133,0x323413200520503,0x330060152031130,0x5302012006425203,0x430120431101200,0x3130320054330120,0x3132003113032004,0x1300322413200203,0x3240320062031140,0x5301013004321205,0x642522301300520,85904844301533984,0x3132002014332003,0x3200431313200201,0x2053242320021143,0x3202104201004121,0x611430313300410,0x2030065343132330,0x5422133006233113,0x3200522403200632,0x2321032210054131,0x3002104222103103,72391872689148161,0x3252210130064253,0x2006534113233006,72412951046271763,0x343320030341320,0x3232003033132003,0x1200531423200431,0x3010010110051332,0x4333005302102204,0x542213220620101,0x2320061132031330,0x1005402032005423,0x203100303100301,0x76352152043040,0x2102206401012013,0x653101422300532,0x2030064230343030,0x2014323006423034,0x3200531403200653,0x30143220010140,0x5332012005223032,0x2413200531413200,0x3220054021320053,0x2005332132002114,0x533211200530211,0x40310050121320,0x3111004331002011,0x3100211100313100,0x1042131032110021,0x6403014113006015,0x210601540210320,0x4010143130052243,0x3223005412102106,0x1522430300653101,0x65242231130031,0x3232006115423203,0x2200533413200411,0x32132020032343,0x4033003231004231,72409656805363969,0x41110120130063,0x4323002013111013,0x1320313300623101,81066996880506929,0x1003111012004111,0x653101433300413,0x343230032042221,0x2005423012006423,0x540322200201432,0x3310130043021022,0x6423224113005205,0x3300430433313300,0x3331130031143031,0x6324223113006224,0x3300642322311300,85904845156188465,0x4132004033032004,0x1200321313200301,0x53121320054021,0x5403212005322132,0x413210201403200,0x1031153010130043,0x5301013005134212,0x3210501410210620,0x4230342230032041,0x3202002104122206,0x1303200310120540,0x3021221032012030,0x3133005432102105,0x511420300541430,0x50152241032063,0x4223006231014333,0x201311300651303,0x52152043030063,0x3133005213203133,0x3200412110320522,0x31143320043043,0x3113222003113132,0x3101322311400000,0x2053352310130076,0x3114203005014302,0x3300421310210653,0x2043330062253341,0x3003203222006324,0x1433300633411101,0x1110143330064010,0x3006403113203003,0x2320300320542313,0x2030041311060154,0x4214102106401013,0x3300630201313300,0x1342330063142331,0x6224102103206513,0x1403300421422210,0x41043021062310,0x4203006403201013,0x2303320300653101,0x64031332030064,0x3133006114334203,0x210421310320322,0x60141021232063,0x3203006224331013,0x2320101300630101,0x64030132030064,0x4333006423203033,0x1433320300522511,0x1065342132031061,0x1013006322104213,0x543101300631540,0x62243210130053,0x3102106301014203,0x1300421420210420,90919717675803408,0x3004223232106203,0x1313300622432303,0x42231321063320,0x4303006225034303,0x1523430300611433,0x51152043030051,0x3203006205114303,0x1320430300611430,0x52151143330031,0x4333006403223133,0x3311320300320313,0x2040032232320060,0x4302107631015423,0x630101422300420,85575265674269488,0x4303133006423203,0x611433423300320,0x2221061143332330,0x4303002011505324,0x1320403300642520,85573002510602341,0x4301013006325431,0x3210541323210622,0x3242210130042132,0x1013004104232106,0x1540301300611320,0x62254230330061,0x4323006223034303,0x320303300622303,0x62243330330064,0x4232406324223033,0x501520430300501,0x2330052243031330,0x3001011816403113,0x1101300320303403,0x42141321032041,0x4323006115204303,0x2313323300311320,0x1061232042131064,0x4133106413234103,0x2522410320632423,0x54053310130063,0x3232106225401013,0x632420101300410,0x1221031110142030,0x6324203033004212,0x300601320303300,0x1343330051152243,0x3205413133004203,0x1310632210422310,0x2010140060121043,0x5322103107524325,0x1430400201101642,0x2331140074262031,0x3204033007425205,0x300421423210601,0x3042030061130332,0x6225134303006114,0x3300611522430300,0x2243040043132031,0x1014224007631015,0x1420413310730653,0x3242351143340042,0x7524235203114007,0x3300430303403300,0x4031021062243040,0x1013004303232105,0x532423220611430,0x2041321054021021,0x1013004234132104,0x2430303300601320,0x43132030330062,0x3232106402013113,0x323313433300543,0x3030050352243030,0x4304203006015204,0x521313433300311,0x2230031142331330,0x4304332306035324,0x311620101430400,90078805476254001,0x4213107423203111,0x3533101400632212,0x5343143040073252,0x5205403114007216,0x2520543311400742,0x61140332030074,0x4033003201014033,0x210432220652320,0x1042221031042022,0x3033005223132203,0x423313300311320,0x31143032330043,0x3133004305033133,0x1423433300430520,0x42331343330031,0x3233006433113203,0x501422210620311,0x1330062254231330,0x3002021516425203,0x2322300640511320,81068173734318420,0x2004113032004113,0x203433200203413,0x4132220021343320,0x7504303111014005,0x732640101320400,90078873924145201,0x2103207403203111,0x3311101400601430,0x4221242131073252,0x7224325423034006,0x742303532420400,0x74232031143040,0x2207324235203114,0x542323210410320,0x1242221032341321,0x2122105324122105,0x301320432300542,0x2330031143030330,0x4304233006204113,0x611430323300611,0x2231031152343030,0x4304233006123204,0x430322313300311,0x2221062243232330,0x3201014034005114,0x601430211340311,90078865334211377,0x1014007224333111,0x1101300703311320,0x2241342031062031,0x7523205231014006,0x523653431430400,0x72365343143040,0x4007034313203134,0x3400742320540311,0x1140074232031131,0x3134007423205233,0x401300703541320,0x2040131330031132,0x4033005224322103,0x403313300311320,0x1321054032022032,0x3205231013004203,0x3300430303313300,0x3020330064031130,0x4302033133003114,0x1300640311203300,0x1132330062353041,0x6403133233006304,0x3300653413320300,0x343030061132041,0x6034303133003115,0x300522513430300,0x3031330043152343,0x4303233133006234,0x2300430523313300,0x4031130061353242,0x6322124223106225,0x311500432213200,0x2141087310162243,0x2104207426123204,0x311400601622410,0x1110140074360152,0x4111014007402013,0x2410320320762320,0x62241032032065,0x4007631015204304,0x1400722430311101,0x2240075262243310,0x4224007326531014,0x2311400720653101,0x1110140076310142,0x4104203107324223,0x632413420310601,0x1331042053141331,0x5422103105314234,0x631542210310632,0x3040062253241032,0x3034007423035224,0x313400732422542,0x2031340061162043,0x5012103207114303,0x501542210320540,0x74232043031340,0x4006206533114304,0x3400763431320313,0x1340072243331142,0x3134007224334233,0x3311400711432320,0x1021232074232054,0x6025203113006224,0x762320541313400,0x1061164232031340,0x3114202105124302,0x2300311101422300,85905943828824899,0x6205014303006402,0x300603521430300,0x2243030060152343,0x3205224303006015,0x3300653321430300,0x2331031052250143,0x4213103233106413,0x31c0310422323310,0x1032054331330020,0x3203006325104223,0x1542320300501542,0x1221052143221051,0x2104222122105432,0x541212210210212,0x72010143020240,0x4107201014322024,0x3410740210421413,0x1041042142053241,0x4104107422104214,0x1311500421501520,0x2141086032062310,0x4134107326422104,0x3413410751632423,0x2341341075363242,0x5422104107635314,0x1400101150701410,0x1340076232040131,0x1014007623204013,0x1403400761320403,0x330340076232010,0x4302014007613204,0x2433410310311101,0x5243052010140062,0x3106423204133107,0x2320310642510320,0x1110143040064251,0x6413233103107203,0x3310612323421310,0x1032331064251232,0x6014103223104213,0x1310640210421310,0x1041031061242342,0x6014104213104212,0x1400421520410310,90075364935934736,0x4213107523203111,0x1320101400642210,0x4021041331072331,0x6325305231014006,0x3310612423413310,0x2341331064221041,0x5224234133105324,0x310642210410310,0x2041031050153041,0x6201012023005015,0x750320523101400,90077495812034609,0x3114007406013201,0x1430400760201430,0x1143040073242351,0x5234304007326235,0x1423430400763311,0x2331143040076331,0x6203114304006206,0x3311423433400741,0x4262031143240076,0x6016224102124207,0x730421520311400,0xb076331142331340,0x6233113204003231,0x620531210300640,0x5074060152031140,0x5135423203001011,0x1300430101403300,0x3042321010143020,0x2206401013223004,0x420313220430212,0x1242321041031021,0x4102102104102105,0x300520410210530,0x2031221065330142,0x2106413203013004,0x423312210310432,85575270001738544,0x2013133003114302,0x622433201300430,0x1330062031120130,0x5304133006215304,0x612523432310622,0x1330063241332030,0x4133203003205224,0x311501430300651,0x3030051152143030,0x3234303003115214,0x320501423200642,0x2043030062141021,0x3105033212006113,0x3422310612323421,0x2241021232061232,0x3006113204323006,0x1313300642323432,0x1153242330031142,0x3133005103202006,0x1320321300642323,0x64232032130064,0x2014132004112012,0x1321200431201200,0x3221054331021041,0x2103204322105114,0x321413200310432,0x4021122043121120,0x4122103214322005,0x220522412210521,336193]
def stop_t : bc := (stop_C.map (aX true stop_Z),[],[[]],[5,6,7,9,11,13,14,16,17,19,20,21,22,23,25,29,30,31,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,56,57,59],[0,1,2,3,4,8,10,12,18,24,26,28,32,33,34,35,36,54,55,60,61,62,63])
set_option maxRecDepth 100000 in
theorem stop_tp : aQ true stop_R stop_T stop_t := aF (aA stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,64,128,512,2048,8192,16384,65536,131072,524288,1048576,2097152,4194304,8388608,33554432,536870912,1073741824,2147483648,137438953472,274877906944,549755813888,1099511627776,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,72057594037927936,144115188075855872,576460752303423488]
def stop_QM : List Nat := [1,2,4,8,16,256,1024,4096,262144,16777216,67108864,268435456,4294967296,8589934592,17179869184,34359738368,68719476736,18014398509481984,36028797018963968,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := ae stop_t.cuts
def stop_K16 := ae (stop_t.kws.map aH)
theorem stop_cfg : aK true stop_R stop_T stop_E stop_t 872 872 8388607 37 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568,9007200328482944,549755879424,281475010265092]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,2047]) stop_PM stop_QM stop_C16 stop_K16 := az stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xffff0000ffff0000,0xffffff00ffffff00,0xf0f00000f0f00000,0xffccffccffccffcc,0xff000000ff0000,0xffff000000000000,0xf0f0f0f0f0f0,0xffffff0000000000,0xffffaaaaaaaaaaaa,4291624908,0xf0f0f0f000000000],[0xffccffcc00000000,0x3333000033330000,0xf0f00000f0f0,0xffffffaaaaaaaaaa,0xf0f00000f0f0000,4042322160,0xffff00000f0f0000,0xf0fffff00000000,0xf0c0f0c0f0c0f0c0,0xf0f0000000000000,0x3030303030303030,0xf0f0f0f0f0,0xc0c0f0f0c0c0f0f0,0xf000f000f000f0,0xffeeffeeaaaaaaaa,0xfff0ff00fff0ff00],[4294967040,0xf0f0f000f0f0f000,0xffffccccffffcccc,0xffcc0000ffcc0000,0x3333330033333300,4294901760,0xff00fff0ff00fff0,0xf000f0f0f000f0f0,0xffffff00ff00ff00,0xf0000000f00000,0xf0f0f000f0f0f00,0xffff0f0f00000000,0xfffff0f0f0f0f0f0,0xf0f0f0f00000000,0xfffff0f0fffff0f0,0xfafaaaaaaaaaaaaa],[0xfff0fff0fff0fff0,0xf0f0c0c0f0f0c0c0,0xffcc0000ffcc,0xf0f00000ffff0000,0xf0cffcc0f0cffcc,0xffff00000000,0xffccffccffcc,0xf0c00000f0c00000,0xf0c0f0c0f0c0f0c,0xc0c0c0f0c0c0c0f0,0xf0f0f0f00000f0f0,0xffffff000f0f0f00,0xf0f00000f0f0f0f0,0xf3f00000f3f0000,0xf0f0000ffff0000,0xffffffffcccccccc],[0xfffffffff0f00000,4042260480,0xffffcccccccccccc,0xccffccccccffcccc,0xffff0000f0f00000,0xf0fff000f0fff00,0xffff000000330000,0xf0c0f0f0f0c0f0f0,0xffffffffffff0000,0xf0f0f00000000000,0xf0c00000ffccffcc,0xff33ff00ff33ff00,0xfcfcfcfcfcfcfcfc,0xff0fff0f00000000,0xffffafafaaaaaaaa,0xaafaaaaaaafaaaaa],[0xf0f0f0f0c0c0c0c0,0xffcc0f0c0f0c0f0c,0xf0c0f0c000000000,0x33000000330000,0xfffffffff0f0f0f0,0xccccffff00000000,0xffcc000000000000,0xffffff00ff0fff00,0xfcfcccccfcfccccc,0xf0f0c0c0c0c0c0c0,0xf0f0f0f000300030,0xf0c0ffccf0c0ffcc,0xf0ff0f00f0ff0f0,0xf0f0ffff00000000,0xff0f0000ff0f0000,0x3030000030300000],[0xffffffffff00ff00,0xff00ff00000000,0x30f0f0f0f0f0f0,0xfffffff0f0f0f0f0,0xafafafafaaaaaaaa,0x3333333300000000,0xff00fff0fff0fff0,0x3333303033333030,0xff00ffff00000000,0xf0f0f00ffffff00,0xffffffff00ff0000,0xf0c0f0c0ffccffcc,0xf0ffffff0f00000,0xf0c0f0cffccffcc,52983525027888,0xf0f00000c0c00000],[0xfff0ff00ff00ff00,0xfcfc0000fcfc0000,0xff0fff00ff0fff00,0xffffeeeeaaaaaaaa,0xff00cc00ff00cc,0xf0000000f0,0xf0fff0f0f0fff0f0,0xffffffff0000,0xffffcccc00000000,0xffafffafaaaaaaaa,0xf0f00030f0f00030,0xff00ff00fff0fff0,0xc0c0c0c0f0f0f0f0,0xffff0000cccc0000,0xff000000000000,0xf0f0f0c0f0f0],[0xf0cffccffccffcc,0xffff303030303030,0xf0f0003000300030,0xfafafaaaaaaaaaaa,0xf0f0f000ffffff00,0xf0f0fffff0f0,0xaabbaaaaaabbaaaa,0xfcfcfcfcfcfc,0xf0f0f0f0000000f0,0xf0f0f0f0f0f00000,0x3f3f0f0f00000000,0xffc0fff0ffc0fff0,0xfff00000fff00000,0xff0fffff00000000,0xaaffaaaaaaaaaaaa,0xff00aa00aa00aa],[0xffffff000f0fff00,0xfff0fff0fff0,0xf0c0f0c0f0c0,0xffccffcc0f0c0f0c,0xffff0000aaaa0000,0xffffff0f00000000,0xff0fffffff00ff00,0xf0fffff0c0ccccc,0xf0f30000f0f30000,0xffccffff00000000,0xf0f0f0f0f000f000,0xffffffff00f000f0,0xf000f000f0,0xf000f0f0f0f0f0f0,0xff0000000f0000,0x30003000300030],[0xccccfcfcccccfcfc,0xccccffffcccccccc,0xff00ffffff00ff00,0xf3f0000ffff0000,0xf0f00000fffcffcc,0xffcfffcf00000000,0xf0f0c0c000000000,0xfff0ffc0fff0ffc0,0xffff0000fffff0f0,0xc0c0f0f0f0f0f0f0,0xfff0ff0000000000,0xff00ff00ffffff00,0xccccfcfcfcfcfcfc,0xf0f0a0a0a0a0a0a0,0xf0f0fffff0f0f0f0,0xfff0fff0ff00ff00],[0xf3f3f0f0f3f3f0f0,0xf3fff000f3fff00,0xffff0f0c0f0c0f0c,0xf0c00000ffcc0000,0xfffff0c0fffff0c0,0xf0f0000000300000,0xffeeffeeeeeeeeee,0xf0f3000000330000,0xfafaaaaaeaeaaaaa,0xf0f0f0fff0f0,0xf3f0f3f00000000,0xf0f0f0f0fffcfffc,4039176384,0xffff003300000000,0xffffff00fff0ff00,0xfff0ff00ffffff00],[0x3f3f0f0f33330000,0xf0f0c0c0ffffcccc,0xf0f3f3f00000000,0xffffffff33330000,0x3f3f00000f0f0000,0xff30ff00ff30ff00,0xfffaffaaaaaaaaaa,0xf00000f0f0f0f0,0xff00f000ff00f0,0xf000f000f0f0f0f0,0xf0f0fff00000000,0xc0f0c0c0c0f0c0c0,0xfff0ff00fff0fff0,0xf0f0a0a0a0a0a0a,0xc0c0f0f0c0c0c0c0,0xfffff0f000000000],[0xfff0fff000000000,0xccfcccfcccfcccfc,0xffff00f0ffff00f0,0xf000f000000000,16711680,0xffffffff0000f0f0,0xcfcfcfcfcccccccc,0xf0000000f0000,0xf3f0f000f3f0f00,0xf3f0f00ffffff00,0xfcfcfcfcfc,0xf0c00000ffff0000,0xffff00000f3f0000,0xf0cffcc0000ffcc,0xf0fffcf0000ffcc,0xf0c0f0f0f0f0],[0xffcf00000f0f0000,0xf0c0f0f00000f0f0,0xffffffafaaaaaaaa,0xffffffeeeeeeeeee,0xf0f0f0a0a0a0a0a,0xcfcf0000cfcf0000,0xefefefefaaaaaaaa,0xffcc0f0cffcc0f0c,0xf0f0f0ff00000000,0x300030f0f0f0f0,0x330000ffff0000,4294954188,0xf0f0c0c0f0f0c0c,0x3030000033330000,0xc0c0f0f000000000,0xffffffffc0c0f0f0],[0xbbbbaaaaaaaaaaaa,0x3333000003030000,0xffcfffcfcccccccc,0xffff00f000f000f0,0x3330330033303300,4293984000,0xf0fffff0f0f0000,0xfff00000f0f0000,0xffffcccccfcfcccc,0xfffff0f00000f0f0,0xffffff00f0f0f000,0xf0000000ff0000,4042321920,0xfcfcfcfc00000000,0xcfcfcfcf00000000,0x33003300000000],[0xffffffccffffffcc,0x3333000000000000,0xff00ff00ff0000,0xfcfcfcfccccccccc,0xfffff0f0ffff0000,0xffff0000ff000000,0xfaeafaeaaaaaaaaa,0xffccffcc0f0cffcc,0xf0f00000ffffff00,0xf0c0ffccffcc,0x33f0f0f0f3f0f0,0xf0e0f0e0a0a0a0a,0xf0f0fffcfffcfffc,0xf0c0f0c0f0c,0xbfbfafafaaaaaaaa,0x3f3f3f000f0f0f00],[0xfefeeeeeaaaaaaaa,0xffffff000f0f0000,0xffff0f000f0f0f00,0xf0f05050f0f0,1431655680,0x3333332222222222,0xf0f0f0a0a0a0a0a0,1431633920,0xff00ffff00ff0000,0xffcf0000ffcf0000,0xf0c00000f0c0,0xfffffffff0c0f0c0,0xf0f3f0f300000000,0xfffcffccfffcffcc,0xffccffcc0000ffcc,0xf0c0ffcc0000ffcc],[0xffccf0c0ffcc,0xffcc0000ffccffcc,0xffffffccffccffcc,0xf0f0f0f000003030,0xfffffffff0f0c0c0,4042309824,0xf0f0f0f030300000,3233870064,0xc0c0f0f0fffff0f0,0x33330000f3f3f0f0,0xf0f00000f0f03030,0xc0c00000f0f00000,0xffefffefaaaaaaaa,0xfcfccccc00000000,0xcfcfffff00000000,0xffff0000000f0000],[0xf0ff0f0fffff0f0,0xff00ff00fff0ff00,0xffffffff0f0ff0f0,0xff000000ff00f0,0xff0000f0fff0f0,0xffffffff00330000,0xf0f0f0f0f000f0f0,0xf0f0f000f000f000,0xf0f0f0f0fffffff0,0xfffffffff0f0f000,0xfffffffafafafafa,344944824400,0xeafaeaeaeafaeaea,0xf0f3f0f0f0f3f0f0,0x3033303030333030,0xafffafafaaaaaaaa],[0xff00f000f000f0,0xf0f00005f5f0000,0xcfcfcececececece,0xfc00fc00fc00fc,0xfcfc0000fcfc,0xff30ff30ff30ff30,52982716575792,0x3030303000000000,0xfff00000fff0,0xf000c000f000c0,0xf0f0c0cffffcccc,0xc000f000c000f0,0xf3f3f0f033330000,0xff00ff00cc00cc,0xffff0000cccc,0xff33ff33ff00ff00],[0xcccc0000ffff0000,0x3330333033303330,15728880,0xf00000ffff0000,0xf0000000f000f0,0xccccccccfcfcfcfc,0x3333333333003300,0xf0f00000f0000000,0xf0fffff0f00ff00,0xccffccffcccccccc,0xff000000ffff0000,0x3333333333330000,0xccccccccffffcccc,0xf0f0fffff0f00000,0xf0f000000000,0xcfcfcccccfcfcccc],[0xfcfc0000cccc0000,0xff000000f00000,0xffff0000f0f0,0xff0fff0fff00ff00,0xffff0f0fffff0000,0xfff0f0f00000000,0xf0c000000f0cffcc,0xf0c00000ffccff00,0xf0f00f3c0f3c0f3c,0xf3f0000ffffffcc,0xf3ff0c00f3ff0c0,0xf3f0f3ff0c0f0c0,0xf3f0030fffff0f0,0xffff0f3f0f0c0f0c,0xf0cffccfffcffcc,0xf0cffccfffcfffc],[0xfaeaffeeaaaaaaaa,0xf0fffccffcfffcc,0xf0f00030fffcfffc,0xf0f00030fffc0030,0xffe0ffe0ffa0ffa0,0xffeeff00ffaaff00,0xf0f3f3ff0f0c0c0,0x3f3f0f0fc0c0f0f0,0x3f3fff000f0fff00,0xffffffffaafaaafa,0xff0ffffffff0ff00,0xfafaafafaaaaaaaa,0xf0f30303f3f3030,0xf0f00f00fff00f0,0xf0f0ffff0f0f000,0xffff0000fafa0000],[0xffffff00fafafa00,0xffff0000afaf0000,0xffffff00afafaf00,0xf0f0f0e0e0e0e0e0,0xf0f0f0e0e0e0e0e,0xcfcfcfcecececece,0xfafafaeaeaeaeaea,0xf00000f000f0f0,0xfefeaaaaaaaaaaaa,0xffff003000300030,0xffffff3030303030,0xffff0000fffff0c0,0xf3f00300f3f0030,0xfffff0c0f0c0f0c0,0xf0c0f0c0f0c00000,0xf3f0f3f0f3f0000],[0xf0c0f0c0fffff0c0,0xf0c0f0c00000f0c0,0xf0c0fffff0c0f0c0,0xf0c00000f0c0f0c0,0xfffcffcc00000000,0xaabaaaaaaabaaaaa,0xffcfffff00000000,0xffffffff0f0cffcc,0xf0f3003300000000,0xf0f30033f0f00000,0xf0c00000f0f00000,0xf0c0ffcc00000000,0xf3f00330f0f0000,0xffcc0000f0c00000,0xffff0033f0f00030,0xffcc0f0cffcc],[0xffcc00000f0c0000,0xffccf0f0fffc,0xf0c00000ffcc,0xf3f000000330000,0xf0f0f0c0ffffffcc,0xf3f0f0f00330000,0xffeeaaaaaaaaaaaa,0xf0f0f0f00030f0f0,0xf0c0f0f000000000,0xf3f0f0f00000000,0xf0f30000ffff0000,0xf0e0f0e0a0a0a0a0,0xffee0000aaaa0000,0xffee0000aaaa,0xfffc0000f0f00000,0xf0f0f0c0f0f00000],[0xf0f00000fffc0000,0xf3f00000f0f0000,0xffccfffcfffcfffc,0xf0cffcc0f0c0f0c,0xf000c0ffffcccc,0xaafaaaeaaafaaaea,0xfafaeaeaaaaaaaaa,0xf0f0f3f3f0f0,0xff00ff00ffc0fff0,0xff3fff0f33330000,0xffffcfcfffffcccc,0xffffff0033330000,0xf0f0f000c0c0c000,0xf0f0fff0c0c0ccc,0xf0f0f000f0c0f000,0xf0c0f000f0f0f000],[0xbabaaaaaaaaaaaaa,0xfffaaaaaaaaaaaaa,0xfff0aaa0aaa0aaa0,0xccfcccfcccfc,0xff0f00f0ff0f00f0,0xff0fffff000000f0,0xffffff0f00f00000,0xff0fff0f00f000f0,0xffffaaaaaafaaaaa,0xffffff0ff0f00000,0xff0fffff0000f0f0,0xf000a000a000a0,0xff0faa0aaa0aaa0a,0xcfcfff00cfcfff00,0xaafaaaaaaaaaaaaa,0xfffff0f00f0ff0f0],[0xf0ff0f000000000,252702960,0xf0f00f0f00000000,0xffffff00f0f00000,0xf0fffff000f0000,0xc0f00000c0c00000,0xc0fccff0c0ccccc,0xff0fffff0f0f0000,0xff30ff00ff33ff00,0x3330330033333300,0x3f3f3f0f33333300,0xc0f0c0c0ccffcccc,0xafafafaaaaaaaaaa,0xf0f0f0c0c0c0c0c0,0x5050505055555550,0xeeffeeeeaaaaaaaa],[0xf00ff0f0f00ff0f0,0xff0fffff000f0000,0xf000f0f0f0fff0f0,0xf000f0f0fffff0f0,0xf0f0f000f0f0,0xfff0ffa0ffa0ffa0,0xff0fff0aff0aff0a,0xf0f00000f5f50000,0xfafaeaeaeaeaeaea,0xff00ff30ff30ff30,0x3300333033303330,0xf0f0f0f00000,0xf0f0fffffffff0f0,0xf0f0f0f0000,0xf0f000000000f0f0,0xfc000000fc0000],[0xfffcff00fffcff00,0xfcfc000000000000,4244373504,0xff00fffcff00fffc,0xfffcfffcff00ff00,0x3030000ffff0000,0xfcfcfc00fcfcfc00,0xfc00fcfcfc00fcfc,0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfc0000,0xfcfcfcfc0000fcfc,0xfcfc0000fcfcfcfc,0xff003000ff0030,0xffcfff00ffcfff00,0xcfcf0000ffff0000,0xffcfffcfff00ff00],[0x30300000ffff0000,0x30000000300000,0xffccf0c0ffccf0c0,0xffccffccf0c0f0c0,0x30f0f00030f0f0,0xf0c00000f0c0000,4291559424,0xf0f0f0c0f0f0f0c0,0xffffffcc00000000,0xf0c0f0c00000000,0xfffcfffcf0f0f0f0,0xffffffccffff0000,0xf0c0f0c0f0f0f0f0,0xffcc0000ffff0000,0xffccffccffcc0000,0xfff0ccc0fff0ccc0],[0xff0fcc0cff0fcc0c,0xf0f0f3f300000000,0xffffccccf0f0c0c0,0xffffcccc0f0f0c0c,0xffffccccff00cc00,52986758885616,0xffffffccff00ff00,0xf0f0c0c0f0f0f0f0,0xf3f3f0f000000000,0x30300000f0f0f0f0,0xffccffffff00ff00,0xccc0fff0ccc0fff0,0x33f300f033f300f0,0xccccffffc0c0f0f0,0xccccffffcc00ff00,0xfff0fff0ccc0ccc0],[0xf000f000c000c0,0xff0fff0fcc0ccc0c,0xfffff0f0ccccc0c0,0xffff0f0fcccc0c0c,0xf0f0ffffc0c0cccc,0xfff0fff0ffc0ffc0,0xf0f00000c0c0,0xf0f00003f3f0000,0xffffff00cccccc00,0xff000000cc0000,0xff00ffffcc00cccc,0xf0f03030f0f0,0xf0f00000c0c0000,0xffffff00ffccff00,0xff00ffffff00ffcc,0xffc0ffc0fff0fff0],[0xf0f03030f0f00000,0xff003300ff0000,0x3030f0f00000f0f0,0xffccff00ffffff00,0x3030000000000000,0xf3f33333f0f00000,0x303333300000000,0xfff0000000000000,4293918720,0xf0000ffff0000,0xfff0fff0fff00000,0xfff0fff00000fff0,0xfff00000fff0fff0,0xccfc0000ccfc0000,0xffffffff00300030,0xffffffff00f00000],[0xffffffff000000f0,0xff0f0000ffff0000,0xffff000000f00000,0xf000f000f00000,0xff0fff0fff0f0000,0xf000f0ffff00f0,0xf000f0000000f0,0xf0ffff00f000f0,0xfc00cc00fc00cc,0xf00ff00000000,0xccfcccccccfccccc,0xf0000000000000,0xfcfccccccccccccc,0x3333333330300000,0xff00ff00f00000,0xccccccccfcfccccc],[0xcfcfffffcccccccc,0xf0ff00fff0f00000,0xf0000000f0f00000,0xfffff0f0ff00f000,0xfffffff0ff00ff00,0xccccfcfc00000000,0xff00fff0ff00ff00,0xffffff0fff00ff00,0xfff0f000fff0f0,0xffff0f0fff000f00,0xfff0ffffff00ff00,0xf0f0fffff000ff00,0xfcfc0000cccc,0xfff00000ff000000,0xf000000ff0000,0xff00f000ff0000],[0xff0fff00ffffff00,0xf0fff0f000ff0000,0xff00fffff000f0f0,0xffffccccfcfccccc,0x3333000030300000,0xff00ffffff00fff0,0xff0f0000ff000000,0xff000f00ff0000,0xfcfcccccffffcccc,0xfff0f0f00ff0000,0xccccccff00000000,0xfcfcfcccfcfcfccc,0x3030300030303000,0xf0f0f0000000000,0xffffffcccccccccc,0xf0f0f000f0f0f0f0],[0xccffcccc00000000,0xf0fff0f000000000,0xfff0ffff00000000,0xfffffffff000f0f0,0xf0f0f0f000f00000,0xf0f00000fff0000,0xf0f000f0f0f0,0xf0f00000f0f000f0,0xc0f0c0f0c0c0c0c0,0xccff0000cccc0000,0xf0f000f0f0f00000,0xf0f0f00000f0f0,0xff00cc00cc00cc,0x3333303030303030,0xfff0fff0fff0ff00,0xfff0fff0ff00fff0],[0xfcfcccccfcfcfcfc,0x3030000030303030,0xf000f0f0f000f000,0xffff3030ffff3030,56294136348672,0xffff3333ffff0000,0x3333333330303030,0xff00ff00f000f0,0xff00000000,0xffff0000ff00,0xffff00ffffff0000]]
def stop_P_5 : List (List Nat) := []
def stop_d_5 : List (List Nat) := aC stop_W 31 [0x86d59646110d31a6,0x66110d035961eb03,0x3295964803f8d29,0x66f90363d5966f9,0xa20fb29696d55a21,0x91d655a80d210655,0x70386d59655a20fb,0xa0c36521d1e0361,0x7a66110d03c96468,0x4680c3e966110d03,0x68702a64870c3cc6,0x2d661e1e037a6a9,0x483ba1b296a95810,0x810296610391d596,0x1d655a81009d665a,0x80d10359665a8109,0x1e03646801d32966,0xa6a974d21706452f,0x2c2702a6a9270cc2,169]
theorem stop_l_5 : af true stop_T 5 stop_d_5 := aj (nl := 0) (nx := []) (aD stop_P_5 0 []) stop_cfg (ak true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := ae stop_d_5
theorem stop_n_5 : 31 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[1,3,6,12,0,7,90,38,2,874,122,884,898,13,876,880],[889,891,892,893,31,897]]
def stop_d_6_0 : List (List Nat) := aC stop_W 250 [0x1a73d7a9521019d6,0x746810a31a745213,0x31ae97452110d31a,0x74683d1981374681,0xd2131a7468131a29,0x7449581084d74580,0xb0386d7461eb03bb,0x96461eb03597481e,0x110d0359761eb035,0x5971921034c59752,0x1034c5975210302e,0x597421034cdb7dc2,0x810309d752103a5d,0x59765190d0359745,0x8103f8d752129d03,0x59746dc1f9037419,0xdf9035976191f903,0x76dc1f9035976511,0xf90329746810394d,0x597461f903db7468,0x903295975210394d,0x97521a6d0359752f,0xd2103752f90363d5,0x374210312e64580,0xdbdf9074b6d39d21,0xe75210322e645b52,0x6d81037452f90332,0x1d746803fb297469,0x2e52103745203fb9,0x375195a210fb744,0x203fb29796d57921,0x755ad0d210fb7579,0xfb91d757980d2103,0x5293d03fb7579203,0x81037456a86b1074,0x456a110d0374d96a,0xb0359748170386d7,0xb745210352e7617e,0x203bb2974526b10b,0xbb74521c03bb745,0x5a79210bb7455a21,0x62e75210373d5975,0x4495210bb7452103,0x87032974686b1707,0x2d77c5210373d746,0x6810373d75821033,0x359746810a3ba74,0x76810a037a76810a,0xd2103e974681c703,0x3752110d038c75eb,0x1710d037474d8170,0x3c97468110d03746,0x65110d03752110d0,0xd03ca746110d0364,0x5a4d2103e9752110,0x3bae9768103e9c97,0xa768103e95974681,0x2c81703768103e97,0x870c364649817074,0x3cc748173bacc746,0x8791703cc7398170,0x1703597465a81707,0x3765a8791707679,0x681c6d0374681b5d,0x3597681b5d035974,0x4a9681707681c6d0,0x17037a74687032a7,0x2a7a963981707398,0x1fbd037a76398703,0x17757921b5d03768,0xdda10375d6d5a792,0x64d98da103745a4,0x5a79da106455ada1,0x3c972b5a4d210375,0x21030cdc9762b810,0x21d0742c81039975,0xa792121d07455a21,0x745272e121d0755,0x1d0329744952121d,0xd6d5a7921b974522,0xd103745210382e75,0x42e6d1039b7468e6,0x342d746aa10342d7,0x55a21042d6657910,0x690c3755a82105c7,0x745813ba02d74658,0x903597395810302d,0x7655a8169076aa16,0xd981037a96581690,0x372c39581037639,0x10349d59742c5aa1,0xc375210359d59752,0x9813ba1b74619810,0x329746813ba29741,0x468031b2974688a0,0x8101b74a958101b7,0x3958031b2a7a9395,0x10359646810391d7,0x6aa111d035976d0d,0xa0d29746810369d7,0x366195a810646103,0x8791032976dc7910,0x190d07679103db66,0x765a8d0d106655a8,0x391d7587910309d,0x746810363d768791,0x363d597681032959,0x6dcd0d1035976810,0x8132974649810297,0x746198101d37469c,0xd1037468132952d,0x3768103297a74688,0x58100d07468193d0,0x107a9658102a7a96,0x8a3d107a9639b4d8,0x75210391d5976395,0xd0359752192e0359,0x5210369d59752193,0x31cd7521a2e03597,0x655a821029745210,0x8210a5d755a210db,0xd655a821091d755a,0x9d21065d6d79212c,0x655ab2e7910655a7,0x2e7910655a2189d0,0x7580d210359755ac,0x201d37449580d210,0x49c580d213743b58,0xd1037458201d3297,0x80d21352d74fa580,0xd74523cd0394d745,0x3d2e645293d034c,0x5cd652103e2e6521,0x620a03a37526903a,0xa3cc746203a3e974,0x7462ab03a3742703,0x309297452b3d03a3,0x95210892a7420d10,0x62d07462f6d1707a,0x217036cd7462f6d1,0xda106421703f2e74,0x99dc4d521074503d,0x1074627cd170703e,0x6b100999745da26b,0x29746a1030929742,0x26b1032d64626b70,0xb17074526b031d65,0x7626b1707a763926,0x332d74e0d270329,0x3e210332d7572d21,0xc37a962170a0751,0x4d210332d74620a0,0x8c774d392170375d,0x61ac03e97a962170,0x31d646200c3e974,0xa96216970745223e,0x7032a742c1703097,0x7a962170c9742c2,0x49270297463b4927,0xc3cc7a952702a646,0xa9392170cc742700,0x62707392703cc2a7,0x4a962702a74a1da9,0xa93921707a7]
theorem stop_l_6_0 : af true stop_T 6 stop_d_6_0 := aj (nl := 31) (nx := stop_x_5) (aD stop_P_6 286 [0x963f863f863f4101,0x2809963f4494092,0x3f0d63f24592b63f,0x3f449594400f59b6,0x63ff63f2e63f08d6,0x73f69173f69f63fe,0x1010273f4273f211,0x73f373f292373f14,0xf6a2f5a2f573f093,0xf673f573f0925863,0xf49673f09773f573,0x242873f773f29873,0x2f3034a73f797909,0x301010240313145e,0x501c0f5054546e2f,0xf8921c0f2892943,0x9010199999902972,0xe2f4a9247e2f204a,0xe73f2b920720f428,0xf04850720f5020b9,0xf73f2409e2f02e73,0x83f2b9020ae2f1,0x83ff73f500fb902,0x2f04d63fc959c9a9,0x2fc93939839024be,0xfa941017901892ce,0xfe2fee2fde2f0b00,0xf2f0e73ff63f6914,0x83f173f691353500,0x301010103030300,0x383f49394c90e20f,0x9719b00f8150383f,0xf7773f483f3483f2,0x873f519351762610,0x2728583f583f483f,7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := aC stop_W 80 [0xd7073927032a7a7,0xda96392707a96210,0x2a7a9621702a7a1,0xa962702a6a963927,0x32a76392a3d1707,0x921009c3d72c3927,0x9750d5da21690744,0xda103750d5da210c,0x21690099974e0dd9,0x50d2100999c9750d,0xb92a6a98cd52106,0x74520333e297a952,0xc35c74520343e29,0x645200c302d74520,0x9bc2107a9521002d,0x4e0d10309297a963,0x2107a9e0d5d92107,0xa96d92106a9639d9,0x52106a92c3952107,0x97452ab00c37a92c,0xd0ba74203ba1b2,0xa95210ba2a7a9521,0x29752a3d18a07a7,0x9218a07a7464928a,0x71928a03297a7491,0xa02a649cd28a0329,0x975210353e6a9528,0x201b2a74649201b2,0xa9395201b2a74a95,0xc03297a95201b2a6,0x746491009297461a,0xd03297649210297a,0xa952102a7a746201,0x102a74a96210acd7,0x92c52102a7a96d92,0xcd7a96b4d2102a7a,0x63e2107a952102ab,0x973e3952107a9639,0x107a963983e2107a,0x210acd7a993e3952,0x9da952102a7a9639,0x6a9d395210b9d7a,0x520b3e6a93952a3e,0xa95210ccd2a7a939,0xd02a6a95d92102a7,0x9520b9d2a6a952dc,0xcd7a95b4d2102a7a,0x521c3e6a952102ae,0x973952d3e106a939,0x3092974210d3d092,0x2ec030963d742ec0,0x929742103091cd74,0x100907d7421060d0,0x4fa1030907d74492,0x92975fcd2103e3e7,0x30929712d492100,1236897]
theorem stop_l_6_1 : af true stop_T 6 stop_d_6_1 := aj (nl := 31) (nx := stop_x_5) (aD stop_P_6 96 [0x683f626219727192,0xf85319583f7a2f79,0x5037893735301683,0x5101699019605120,0xf121320233903163,0x615f0f3030236683,72394109388648801,0x31f2f315138a2f06,4461818720]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : af true stop_T 6 stop_d_6 := (ag stop_l_6_0 stop_l_6_1)
def stop_x_6 := ae stop_d_6
theorem stop_n_6 : 330 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[1,0,3,2,7,6,12,13,31,17,11,4,20,22,28,38],[8,5,19,35,39,10,21,90,46,32,42,34,122,144,15,41],[77,332,330,225,892,906,40,1022,1025,193,902,904,93,944,60,429],[874,142,967,975,1009,1076,1166,396,69,881,883,884,885,934,938,942],[943,945,449,1051,1092,70,876,878,896,899,920,924,607,161,439,956],[961,448,970,972,78,986,999,1004,1005,1008,1014,1027,1029,1038,1039,45],[483,1068,530,1077,1079,1081,1091,302,1102,1104,1106,1110,1113,1114,532,1121],[1122,1144,1148,1149,1165,1168,1169]]
def stop_d_7_0 : List (List Nat) := aC stop_W 250 [0xd107452f3e82d107,0x92103e3d84495282,0x9d7462103e3d7461,0x95230d1074521031,0xd8395210319d7a93,0x9e3d7419210309e3,0x495210e3d7421030,0x1703740dd2170374,0x7404e5210375c5d2,0x1d9d07449521c9d0,0x74521d9d00974652,0x10a31a8452131abb,0x74582131ae984582,0x1731a5974681731a,0x1a8465816931a852,0x98131a745aa21693,0x8483d51982138461,0x31adb84582131a29,0x452131adb7451921,0xae9845210a3891a8,0x1921389845213891,0x5213891a298483d5,0x31a8452131ae4d74,0xa031a09846210a0,0x984621031ae98421,0x921038421031ae90,0x621031a2984683d1,0x1a714e395210374,0x192103098a939521,0x421031a09298483d,0x70d3644983d52107,0xc4521f934c8457b8,0x170d376c46817376,0x57b8f990d0384658,0x79107457b5a81074,0x95197b810857b5a8,0x84d844957b810744,0x810384d745198103,0x5984521f903bb845,0xeb03bb8521f9eb03,0x374681eb0374521,0x21eb0359857921eb,0x34c7521eb0359745,0x421034c9b74aa210,0x34c59857921034c7,0x8521034c59745210,0xd03598419821034c,0x82103a5d8521f990,0x5974658190d03845,0x2129d03852190d03,0x985210317d597458,0x103f8d75217f9035,0x974651f903598458,0x981f9038651f9035,0x745213df9037461,0x7921f907455a21f9,0x3845211df903755a,0xf90359845dc21f90,0x52122d0359751921,0x35975227df903597,0x1f9035985211df90,0x8458210394d85dc2,0x903db84582f90329,0x4b6d21eb0374521f,0x337d8421eb034c7,0x1034c1dd74b6d521,0x974521034c37d842,0xec034c742f9034c9,0xc9974217034c7452,0x521034cc98421034,0x4ccb741921034c74,0x452dbd1f90742103,0xd0374521f903a5d8,0xf990d0382dd52190,0x424e21f903745b52,0x90374539d21f9038,0x317d37d7439d21f,0x74521f929d038521,0x90334e7456a1f903,0x3745da1f9037452f,0x21f90384523d1f90,0x37449521f90745d9,0x210394d7444e5210,0x9037452f90329745,0x452154e0374fa51f,0x74e03745210364e7,0x37452184e0374521,0x2194e0374521cf90,0x10374521a4e03745,0xaa2f4d1037468f4d,0x103742f4d1039b74,0xf4d1035975792f4d,0xfb846583dd103852,0xd2103fb846198103,0x845213d03fb745d0,0x10fb7447d52103fb,0x19792103fb8455a2,0x3fb855a79210fb75,0x5821038579d0d210,0x8458203fb298496d,0x1eb037452103fbdb,0x8456a810a038456a,0x1038c87c456a8103,0x456a8103e98456a8,0x3c98456a8169038,0x46817eb038456a81,0xa0385217eb03598,0xb4e217037454dd21,0xec037452170c4e75,0xb85d4e2170374527,0x21703bb84681703b,0xb8521703bb598579,0x3bb8c845210a03b,0xbb8468103bb74521,0x92103bb745792103,0x597452103bb59857,0x452103bb852103bb,0x8452f4e103bb8e4e,0x3bbc9845216903bb,0x45192103bb845210,0xb1708452103bbca8,0x8458270329845826,0x10a038452170373d,0x8468170a0387c582,0x373d7458210373d,0x37465810a0384521,0x210a0359846810a0,0x70387c4681703858,0x5ebd21703845821c,0xe98c84d982170384,0x46817038c8582103,0x3e984521710d038,0x4582110d03846817,0x3e9c98452110d037,0x74658103e9858210,0x103e9598468103e9,0x38582103e9ca8582,0x4d21703846816970,0xcc84681703c9845a,0x61703a0d74581703,0x3ca846198170384,0xc8468173ba746817,0x81703cc74681703c,0x1703746879170384,0x9746817035986879,0x6398170386817035,0x7037a86398170374,0x3d76817037a74681,0x5d217037452170d,0x3598455a8217085,0x5a87921708579217,0x921707455a217075,0x845821b5d03855a7,0xd0359845821c6d03,0x21c6d035985821b5,0xe03745205e103758,0x4495821708452115,0x2170384521703db8,0x745b55a2107455dd,0x1690385b55a79210,0x458da103c98458da,0xda10364579da1037,0x845e9d2169038579,0x3c9845e9d2103c9,0x7462b810372b5821,0x69039984521030cd,0x45a4d21039984681,5332236515736]
theorem stop_l_7_0 : af true stop_T 7 stop_d_7_0 := aj (nl := 330) (nx := stop_x_6) (aD stop_P_7 1696 [85589297317478914,0x2020863f25a9202,0x313f2f0863f20126,0x4379199020202301,0x9092012071412991,0x901074705a97020a,0x3f01d9031c914918,0x7dc3b63f1c937b96,0xfa1f897dc7b3171,0x908917b31310fa1f,0xec7b1972f0d63f1b,0x1c9d63f014f2f010,0x9015f2f0ec3f63f0,0xaf1f031c93108b18,0x7b32308916f2f089,0x1710602ec0d63fdc,0x2020202a9202a92,0x17f2f13900f31302,0x313131319a2f0313,0xb00b0891190131,0x4a04a808291904a,0xf8012f0808291908,0x2f02080a72f19073,0x1891aa2f073f801,0x149012389aa2f891,0xc7127101b72f717,0x15273f0c1717d52f,0x5012452126022c1c,0x72f153c01c505120,0x791b72f12919019b,0x412714712172c17,0x5034140647471416,0x3f17773f01673f50,0x171779137190787,0x9031907673f973f2,0x31190a73f6431318,0x195070ba2b73f15,0x401ba3a73f158903,0x3f153070d73f5761,0x171971c9701713d7,0xa1c31f73f7e73f17,0x83f1183fba73fc1b,0x51b93172c1717192,0x583f483fe73f100d,0x2920792791299fc,0x2920202802052462,0x9020802024620520,0x1427212131902328,0x58913190f73f3234,0xc01783f3673f11b7,0x31930370712b307f,0x3f13890303707170,0x3f11b75891319018,0x1c9283f01983f387,0x2483f311b200dca0,0x973f18b12323783f,0x9712b83f1212583f,0x12b83f724c83f129,0x1411904217247916,0x7910621272997347,0xe52f2e52f4041404,0x6202920210124792,0x99390312d83f0204,0xf3103d9d83fe83f3,0x2122913189210f83,0x28929932142c83f4,72636503858399295,0x1c93c91d91217391,0x2122931202121219,0x2046202920214591,0x2992010720902080,0x92ba2f9920212021,0x9ca2f42991212121,0x404348901212721,0x213420689263043,0x7124279199121209,0x941391c915314713,0x6048f2f171c91c97,0x1931413141530f4,0x93fb912353189019,0x3fd902ca3193f150,0x2393f31d9149129,0x4a800b50b046400b,0x493f2593f3493f0,0x54a04a0693f7119,0x3793f0804a04a464,0x93f71793f190210d,0x93f2ca10093fc909,0x3253693f193f2135,0xb93f401218b1a93f,0xf71220d525207119,0x1220d15132352d93,0x3f7917f93f0ce93f,0x12602320a3f190f9,0x79219971413b4494,0x3f3200c171419914,0x3f0a3f2a3f180f1a,0x202717150c1023a,0x60630d1180f4a3f2,0x9f2f5a3f30d14021,0xc0505250130d130d,0x2491af2f11901954,0xf020497a3f020490,0x9062a3f49180f8a3,0x1a3f020b93f3a3f4,0xf5c2a3f211a29a3f,0xfba3f25ba3f31732,0x35c7140d9a3f3ca3,0x5090094c5da3f125,0xda2f214c53135212,0x43711905963fbf2f,0x37b50d5062f5062f,0xd53da3f5da56c50d,83617379522466896,0x238c3a3f257c4c15,0xf321020d12b3f010,0xf8c53b3f22b3fca3,0xf3b3f5d93f1314b3,0x56b3f155b3f715b3,0x1b63fcf2f5d12f3c,0xf7b3f513c5414510,0xbb3f2ab3f9b3f8b3,0x478b3f0a160d7b3f,0x5340f9b3f6b3f515,0xf002f3dc002fea2f,0xb3f54002f60d5db3,0xeb3f3c15291fb3fe,0xb3f0102353ab3f63,0x13960d0c3f15131b,0x57140d70d141417,0xf12c3f7178c55c75,0xc3f80d7db3f6c3c3,0x13d9134c3f480d13,0x713140d6c3f35c3f,0x517178c3f832f9b5,0xc90d9c3f39b5c3f7,0xa0dbc3f9beb3f7c1,0xc3f732cf93f1719b,0xabec3f75717140dd,0xf51717df2f0d3f71,0x5340f1ab1d3f74c3,0x14b2d3fabfb3f4b3,0x602171413b1317ab,0x54a3f0201971412,0xf1a23d3f31a26c3f,0xf0205199b50510e0,0x41a01921a8c3f5a3,0xf241a2162f2421a5,0x42460202520194d3,0x3215154b50f2162f,0x151511903d3f9c3f,0x3c1293d3f3290d15,0x15012911902bc3f5,0x19912120902a0d4c,0x1a270d8a3f020814,0x206b0d2606050349,0x29626b0d5684a646,0x2f3606568464a0a9,0x6d3f5d3f791320ef,0x1912102f217d3f62,0x2012121102f18d3f,0x9d3f3532ca107910,0xf5c72f1bd3f2c0d0,0xd5da5151ff2fc72,0xfa2f12021090091c,0x3f351bd3f51003f,0xf19d3fca015d3f31,52496083]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := aC stop_W 198 [0x1099746810399c98,0x55a79210997455a2,0x21d038592d103596,0x792121d037457921,0xb03852121d035975,0x1d25e038452121de,0x5192121d03845212,0x3b98465841d10384,0x210d3db974619810,0x3b97452ec03b9745,0x5a8210b98505d210,0x9755a879210b9845,0x79210b97455a210b,0xb9845210335e755a,0x203b929844958210,0x38452103b9db8458,0x10342d84582e6d10,0x45aa210342d84658,0x42d745210342d9b8,0x52e6d10375792103,0xd037458216dd0384,0x46581035c845216d,0x93ba8587921035c8,0x658100d038465816,0x9038465810302d84,0x8169039b8468aa16,0x5986587916903846,0x5816903865816903,0x98658169037a8639,0x39b5985aa2169035,0x45269ec037521690,0xaa103855a8216907,0x465bc81038b0d465,0x5e2103746bc81037,0x37455e521037454,0xd5bc810385bc7921,0x3745210365e7457,0xd5d9810384575e21,0x37465d9810384e0,0xd921037dd846d981,0x10374521037dd745,0x462c5810385d9792,0xa103c9842c581037,0x763958103c98465a,0x810b1d745210385e,0xb745aa210b1d7465,0x1a6d03845210b1d9,0x45aa2122d0384582,0xd037452122d039b8,0x22da6d0385792122,0xe84521a6d0374521,0x3a5e7452122d0395,0x2122d90d03745210,0xab038465122d0375,0x8210349d84567d81,0xb03845210349d745,0x84681ab03746581a,0xb03598587921ab03,0xaa21034b5985821a,0x359d84521b5e0375,0x1034b9b598458210,0xc5e745210359d752,0x452ec034b7452103,0x13ba1b7465810c37,0x384619813ba7458,0x8f9d10384619818a,0xb8461981031b8465,0x81031b7439581031,0x597468d0d1037395,0x6aa10359646aa103,0x13d03746aa103ca7,0xd74647d810374681,0x55a81074619103a0,0x1037657910359746,0x655a879107619879,0x103765879190d038,0x58111d0386879d0d,0x359746dc8103746,0x58111d0359861981,0x981086dc81035976,0x8464958107464951,0x9198107465810329,0x38469c198137464,0x98103298463b1981,0x3db8468103297461,0x468103db74619810,0x11c03861981037a7,0x3646813c0374658,0xa963958108468dd1,0x1032a84a96581074,0x739581037a74658,0x8100d038a9639581,0x8639581032a86395,0xd037a846581f3d03,0x58210391d86581f3,0x21075d0d21035974,0x5a79aa2107455aaa,0x3745aa2111d0385,0x27d1035984dcaa21,0xaa2111d035985aa2,0x2107dcaa21035975,0xa210391d845d5eaa,0x745aa21e5e03845a,0x21032984495aa210,0x745aa211c03845aa,0xd035985792113d03,0x2113d03597452113,0x3597458210369d85,0x55a2109b747d5210,0x39b855a792109b74,0xc21039b7452111d0,0xb59852103db5974d,0x39b5985227d1039,0xc21039b59752111d,0x5e037452eceb037d,0x52ec0306e7452ecf,0xd29845192ec0374,0x195a82107452103a,0x10375792111d0375,0x87921032985dc792,0x90d075792103db75,0x5a8d0d210755a821,0x3858792103a5d85,0x10391d85879216e1,0x74579d2103758792,0x104d037452189d03,0x16579211c0375792,0x2100ad65d6d5a792,0x755a792126e0755a,0x1ad655a792102cd,0x5a36e79210755a21,0x3755a7921046e75,0xd7921037556e7921,1401]
theorem stop_l_7_1 : af true stop_T 7 stop_d_7_1 := aj (nl := 330) (nx := stop_x_6) (aD stop_P_7 1687 [0xf82c0d0cd3f131da,0xf8268242520607d3,0x91896826520258d3,0x112f2023d9dd3f18,0x971379120271ed3f,0x3f23179179329701,0x2c91d90e3f23d9fd,0x5b91525311e3f320,0x119047479129415b,0x1929017141603914,0x192905b45dd3f040,0x45b0190bed3f0450,0x519a92045b424540,0x203f2e3f46045404,0x891310904b70f44a,0x69450e3f04082901,0x18b1303e3f31e3f4,0xe3f15151c9119050,0x3f134e3f135e3f44,0x3f8914121d0d896e,0x13030505e3f1356e,0x404d0d53038e3f04,0x1343489430094090,0xe3f6130145636363,0x190be3f16cae3f39,0xdbe3f89151323571,0x715f0d6e3f1571e0,0xcba3895d0d71ee3f,0x1571fe3f29f0d317,0x2931529314b32e0d,0x502954020531f0d,0xb024a9e3f58e3f,0x70201390604ee3f,0x9020202012120707,0x1413213903904904,0xda50b90b90470470,0x12029021201d0b90,0xb90bb10b9070242,0x2f3f7cd3f0c3fb9,0xbb01d15a02f3f1bb,0x70b9047070559020,0x40c940f40f0f40f0,0x712b476010490490,0x7507176043170c91,0xb70c914070714050,0x40414f40f39e12f2,0x707370940717647,0x5051b2f470b2f414,0x75747372b2f57507,0x213f3f674107c904,0x1373b2f434763149,0xf2b0153761407574,0x292b130a119073f3,0xf674161070603607,0x60a119034f3f14f3,0x4037094076314921,0x2e1f201902047041,0x3f1710b20f702040,0x20f75f3f1ae3f72c,0x5f3f011d1717171b,0x17f3f6cd72f0b95a,0x358f3f351b91011d,0x239f3f11d50b912,0x30f7193c9119af3f,0x71717bf3f19bb713,0x5151303f0501cf3f,0x2f19010ea510df3f,0x1ea0170f0d1c1f1,0xc1f12f19ea1ff3f7,0x5171932f13901402,72144804712038145,0xf0a90b91fa413904,0x802980ee3f4a86c3,0x1b9021d1019204f0,0x4f0ea10319bba0b9,0x1404f5150503f520,0x4f190603f0131d5,0x704f804a88c3f06,0x5d0d71604f190298,0xf704f0502ba804f1,0xa31d0904f5151703,0x262fb93190db931e,0x4f90df73f0b91b9,0xf010121d0291413a,0x4f7cfc1b91b9803,0xf3a0d1bab931ea5b,0x2f021d1b9ff3f183,0xfa0d283f1b91b926,0xb9029ead04f13c04,0xf870d0a90b950194,0xa5c8901780298a72,0x50b9041d50b90b9f,0x1014f51d50505050,0x1d1b9da51b915105,0x14f9c59c51da32f4,0xca32f10214f00d51,0xf483f37f3f9c3ec9,0xfa9c59f3f8f3f193,0x5314fdab04f404f,0xdee0f15ee0f1903f,0xf01a03f015414f00,0x3f0510131d01583,0x913314f4b1b91b9b,0x1b32f128c315b902,0x1991f1515131b32f,0x9aa9b9015051362f,0x3f8dc3f0a9b90195,0x9061d02980fe3faf,0x1702ec3f1010171,0xa0131abb91b91901,0x4f80d3f9aa99aa99,0x61d49abf3f614f51,0x14fe72f1908714f0,0x1d172e0d571514f8,0x2cf3f1d3f614fbb0,0x8914bb9321315b93,0xfdf3f293f2ca1201,0x51c03f0195010914,0x4b2f0ea791914f3,0x4054040294048208,0x4029404820804b2f,0x40213125b2f0405,0x2f01910129134139,0xf293155b2f72b16b,0xf1f72fd03f010ff3,0x482039012913f72,0x2413924103908294,0x3908294042092039,0x2126021241392410,0x14f0505202f24901,0x91202f2919019aca,0xc14f2004fca1201c,0x20c14f351e03f010,0x6024aa906056024a,0xf010890231060605,0x3f1ac31b0101c32,0x317b2f019d14f31f,0x2f08901010013fac,0x714791991113fc3,0x402e1f201902024,0xf40122e1f2019202,0xfa232097a0713e14,0x14f5493f02085029,0x24f5050204f850f,0x2923120329229508,0x1323201290291940,0xf10d120129021d79,0x2503404f693f2f14,0x910213f024f01023,0x8e3f050313f531d7,0x4f04a024a124f505,0xf58050413f060460,0x704f805793f02224,0x24f6130805024f05,0x64376140164a73f1,0x3f2224f10d120129,0x242120914f904f99,0x4f071d0602294060,0x513f02e3f64d3f32,0x4a24a2424f05071d,0x60520524ff90290,0x206324f065602906,0x429046405624f060,0x40540724ff924a20,0x60656024a229060,0x24212424f020606]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := aC stop_W 250 [0x9d0375792166e037,0x58210363d8579218,0x959845dc2103db84,0x2103db5985821032,0x8582176e03598519,0x359858210363d59,0x103db5985dcd0d21,0x845210386e75dc2,0x821029843b495821,0xb74fa49581074495,0x9c5821384495210d,0x3849c5821329843b,0x103db8451982101d,0x51980d2103843b52,0x32984fa581032984,0x103db29849dd5210,0x84582132952d8452,0x3298458d1d10329,0xd21032984596e21,0x3745880d21038458,0x2193d0384580d210,0x8452103db94d8458,0xb4cd84523cd103db,0x193d03db8452103d,0x6e7452193d037452,0x1698b3898452103a,0x9749a521377d7452,0xbd5d038452187d38,0xa2d57b2107457b28,0x104a7452103b6e74,0xa2103e90984a2d52,0x7452103e9b2d849,0xd103b2d84a2d5217,0x4a2d5210b9745241,0x8b075210397d2ad7,0x2add8b0374a2d521,0x845e5d21d5d03845,0xc6e745e5d216903,0x52d6e18b0745218b,0x37bdd521d5d0374,0x397dcdd74d9218b,0x2974495218b07521,0x521c8b0374528b03,0x2984a2d52103ad74,0x7d34ad749ad92103,0x9a21030929845218,0xd2984a2d52100974,0xa4952108452103b2,0x49a49521029843b9,0x14d745210389e6e8,0xddd03a37a7d52103,0x4524d210314d8452,0x4b84524d26903a38,0x1690384524d203a3,0xd52105ad374524d2,0x376ad526903a376a,0x2103a3745f6e103a,0x5210314dedd74f5d,0x314d7452103a5cd7,0x621703a38526903a,0x3a37421703a30984,0x520a03a37452f0d7,0x3a3745203a3e974,0x3742703a30974627,0x3a35c745241d03a,0x3846526903a38452,0x2103a3745d92103a,0x4b8452ab03a374d9,0x28a03a37465203a3,0xa3746192103a3845,0x2103a37a73952103,0xa374192103a30985,0x952103a745215d03,0xa3845204d03a3744,0x10fdd3745210fdd3,0xa374521c03a37452,0xd210a0384523c03,0x74520d2103e98452,0x1d1038420d170309,0xd2103b984520d24,0x4520d21035c84192,0x30974520d21ab038,0xd210329841920d10,0x974521707ad74520,0x6d3b7d8452107adb,0x4527006d37452100,0xd038452006d3b97,0x4507e2103746217c,0xe9c9846210a03898,0x210389e985210389,0xcc845217030ed846,0x1921089842170389,0x9210389c3d845b49,0x982b5210389c9841,0x3892984d92103899,0x7e521377d74d9210,0x8984621ab0389841,0x3892984521b3d03,0x7452103892a84621,0x21089727e3952103,0xd3952103898a9395,0x983952103892a8a1,0x2108984210389092,0x952108929843b495,0x9843b9c521389844,0x8ad29849c5213892,0x13892952d8452103,0x38452f6d1707452,0x6d162d074621762d,0x97462162d037452f,0x3e4d09842162d030,0x7462103e4d742170,0x70d03742103e4d09,0x7452137e0372b521,0x347e73952170d03,0x74211ed030974521,0x703b7d7452157e03,0x3842103b7d997421,0x33d309846217033d,0x74521036cd742170,0x17077e7452167e03,0x74621702ed38452,0x4d21074587e34d21,0x449521084d744953,0x3a7e7449597e2107,0x453ed2104a745210,0xd753edc5d2104a7,0x7e210364540d2106,0x103745c7e210374b,0x503d2100b74d7e52,0x60d74521ea060d74,0x6a1ea0374544d210,0xb74d921030b745,0x540dda1037449521,0x4a725dc4d5210374,0xd52104a7499d5210,0x503d210c2d799dc4,0x70374d92103c2d74,0x9551d210746a51d1,0x104a75e7e2103644,0x903d2104a74f7e52,0x9974503d2170751,0x59ad217374503d21,0x21037408e5210374,0x5d940d210374518e,0x2104a74526b104a7,0x5d9210335d8450d5,0x35d7449aad521074,0xa495104a74495210,0x107449521028e74f,0xd10a038449538e2,0x2f0d103e9098462f,0x170384527cd17074,0xc7d210a0384624ed,0x9745c7d2103e9845,0x75ed0384c7d17030,0x46210a0361d84621,0xe03746210361de98,0x170361dcc8421748,0xe9845da210a03842,0xa2703c9845da2103,0x997450d52170745d,0xa03099984526b10,0x742103e909998421,0x2703997427035c99,0x7427030999c984d9,0x2700c374526b7099,0x9845210a03bad845,0x7ea037452103bade,0x8456a26b1708456a,0xb10a08456a270329,0x456a26b107456a26,0x3298456a20a03298,0xa10a03097456a210,0x7c516d2103746]
theorem stop_l_7_2 : af true stop_T 7 stop_d_7_2 := aj (nl := 330) (nx := stop_x_6) (aD stop_P_7 1272 [0x201c96012624f040,0xf01032a04f32ca0,0x3f824f1b01292188,90215960304481144,0x4f1b0129273f3f2b,0x32f01c04f3983f82,0x1d04f0151613f0c,0x202917141090082f,0x2080296920920809,0xb97a241d092924f0,0x2092085b94582080,0x1a24f2050713f050,0x1d21c9b24f012925,0x24f1290813f051d8,0x8b31323014f081da,0x1db24f1ad1f924f1,0x4f17131302fd24f9,0x323231201da520d2,87852942701368082,0x1f172017114fe24f,0x1e24f91d32327aad,0x24f10d214f20c935,0x302ff63f91dad1f8,0x410302f021291d2,0xa93f2151518b2f51,0x2f24f01013ac414f,0x2f0880f323f24f1b,0x2034f38b1215109b,0x1299518b2fac034f,0x109009ab2f212413,0x4c90c9149202149,0x3390508020b41f01,0x8267153390208210,0xa9392342a22a1a40,0x796049624545b408,0x190120396039039,0x34f2303903903901,0x904134f239028901,0x3999591212603903,0x3901289039039592,0x4a93904c92605390,0x93959301010840a9,0x40a40a3089390200,0x202020711900a089,0x8901890230234f20,0x34f2404620234f21,0x913c931992334f03,0x2f40cb402199121c,0xa10a10a14a1d2bb,0x41391c9a1dcb634f,0x12562f279402462f,0xcb2f8904892892cb,0x834f2b1d0b1d40c9,0x602cb89312791990,0x437910212791210,0x9020189040409204,0x1421219940890608,0x34010134050d1190,90092887584354673,0x779c1d4139040134,0x5b121413b3c1d010,0x1389121412199141,0xd34cb31043410a03,0x3b0d4634f37894a1,0xb1d490c93029300a,0xafa8931834f30a34,0x1323210a06040290,0xf404a99a04a92e90,0x10a1330f23040a34,0x90c1d3a34f01330f,0x927a0292b0d02920,0x9129c93931298913,0x699f1f992089393c,0x2131d9b34fb34f42,0xc34f4699f1f00999,0x31417931913fc34f,0x9912121232313491,0x2123232312092090,0x8913199313109021,0x79d34f1212899912,0x991d34fb91b93101,0x39e34f121413b121,0x980939409009809,0x3f09509052024090,0x2306f90509852507,0x9020520802805280,0x212631d91229211,0x9932d90192121902,0x8299320212192121,0x32121f34f62d9620,0x44f282086908212,0x3f34fd92190252f9,0x469393993203252,0x302320208231d946,0x92432352d9205382,0x231d9632523f34fd,0x3293012621432d91,0x9082696209030240,0x9082690269052436,0x2960825252642520,0x40312ff902396690,0x1905d9144f144f42,0x3913401013401071,0x1a1d5cb353134131,0xf634f71c980d180d,0x7913632136319244,0x6242a2091a698259,0xd1d3d1d64269244f,0x94199323261531d9,0x2120a19946097917,0x3291711903253121,0x94148a4024923231,0x2028ab93f5401935,0x1204040090092020,0x3bc4db2f43bc2354,274996]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := aC stop_W 250 [0x17038456a21c7038,0x5d96a210384d96a2,0xe90974d96a210374,0xa170309c9846a103,0x9746ad2d70309746,0x309cad846a7ea030,0xd7d6a2170846a170,0x707456a27032a845,0x4527032a745d7d21,0x170846ed6a217038,0xa10309c9844956a2,0x84196a103097456,0x210745d7d6a16d21,0x6a21032a845d7d6a,0x10846ed6a2103745,0x56a21074495196a2,0xd74527ea060d7449,0xa060d7451d217060,0x4521060de9745210,0x58e7451d27ea037,0x7452745d03745217,0xb100b7544d21038c,0x84526b702974526,0x1705c74572d26b17,0x87c526b10a07426b,0x26b7074626b170a0,0x746526b170845b5,0x26b1700974626b17,0x2974572d27032984,0x2703e9297427035c,0x32987c520a032975,0x62170329846270a0,0x3298421703092984,0x9270329745d1d270,0x32977c527032974d,0x8427030929746270,0x30977c572d210a03,0x1703e95c7472d170,0x332d752170332d72,0x75210332d65210a0,0xa0331d74527037ed,0x86392170a0384520,0x26b10762170a037a,0xba84526b10097465,0x10a0309745210a03,0x7a746210a03ba846,0xaea030986210a03,0x977c4520331d7421,0x1c703e975211c03e,0x30974621c703752,0x48ed1703097421c7,0x103e9742170355d7,0x9746d92170385d92,0xd9217038d921703e,0x974e0d2170374e0d,0x3e98c85210332de,0x468e5270375d4d21,0x170384520331d8c7,0x674d217038474d52,0x38c8474d2170374,0x213c703098639217,0x931d746d4d170374,0x703e909c9845203e,0x9c9862103e9c9721,0x3e909c9752103e90,0x97452103bae98210,0x103bae9846103e90,0xe9862103e97a7462,0xc03e90984521ac03,0x421ea03e9098421a,0x8e79ed45270331d8,0x20331d74520331d7,0x520331d88e79ed45,0x3845298e0331d74,0xd170309763921697,0x38421703aed7423,0x170309c9842c5217,0x7037462c21703846,0x63921703c9842c21,0x309c98421703bed7,0x41703cc097427ea0,0x19217084617ac037,0x384649217074649,0x92703298463b1927,0x7073921703ca7461,0xa9395217074a9521,0x27037a8e39521037,0x39527032a7a1d395,0x3bacc8462700c37,0x83921703cc74217,0x96217074a9639217,0xa84a1d639270384a,0x927032a846217032,0x37a74627032a7463,0xa963921707392170,0x70376392100d7038,0x9217032a8a1d6392,0x37a763927032a763,0x5217054d7621fbd0,0x309744921700974,0x42103dad0974fa17,0x3d097426d1703097,0x427ec0309742170d,0x3097ced21703097,0x217054d09705d217,0xe09742745d030974,0xded70309742103b8,0x3742170309e7d842,0x2103d8e745210c8e,0x2707421703ead745,0x449527029743b495,0x64d84fa49521708,0xa3b5270384495217,0x974fa527032984f,0x921e1d7419213e1d,0x8449521e1d644951,0xc3d845b491921009,0x309c3d7419210309,0x49519210f7d84210,0xc3d74495210f7d74,0x2b5da21084495210,0x8450d5da2107450d,0x16903845da210329,0x5da2103c982b5da2,0x384d9da21039982b,0xda2103745d9da210,0x845da108d0374d9,0xda2107449519da21,0xd2b210099984495,0x9750d52169099745,0x999750d521099c,0x1030929998450d21,0x82b2169030999842,0x972b21030999c9,0x2b2103c97450d521,0xc972b5210309c986,0x103099982b210309,0xfadd921039984d92,0x984d921038ad9984,0x5d9984e0dd921039,0xc21039974d921035,0x7449192100999842,0xead9974492100999,0x40bd495210742103,0x210841992d103097,0x92d210744951992d,0x45241d103ba84495,0x3b9745241d1ac038,0x92103bab9845200c,0x98464919210b9841,0x210b974619203b92,0x3745203b92a74a95,0x5210b978cd395210,0x7395203b92a7a939,0xd03b974521054db9,0x745e8e2103745245,0x210b98449520b929,0x5210b964d84fa495,0x74fa5203b9298449,0x3b9298452037ed29,0x3b92952d845236d0,0x5d1d203b92984520,0xc845203b92935d84,0x6900c38452103ba5,0x452100d03ba84652,0x3ba8452103ba02d8,0x26900c3739521690,0x37a74652a3d10745,0x5210302d752100d0,0x907465169ac03839,0x6bc103097a965216,3941641290612]
theorem stop_l_7_3 : af true stop_T 7 stop_d_7_3 := aj (nl := 330) (nx := stop_x_6) (aD stop_P_7 1416 [0xda13f3034492341,0x20f1449449432032,0x20f414179449749c,0x924594148a40249c,0x49942348a4241a01,0x1511a42a40249459,0xf19013bc4eb2f404,0x1380280640202312,0x905040131b13f302,0x9802020202aa81,0x9141219920805809,0x912991921a691419,0x2f2469121afb2f26,0x27171413b792140c,0x948a2d9620229437,0x8a4544f99209420,0x4f499299690948a4,0xf64669d9544f9964,0x68a9a3f1a4669744,0x9944f844f409569,0x9454f9d1d48a4094,0x4994492992323235,0x3536493662f544f3,0x9499a44f409435bc,0x36b5c662f0951344,0xc2f5943435945495,0x9299299431b44f41,0x1d644f99e1d44924,0x3c44f2e1d3b44f2e,0x3493393ca3f2e1d4,0x9744f63439609449,0xd44fcc844f431390,0x359e70f944f5359,0x92054009209268a,0x32323040d1d40402,0x4f1d365963971190,0x434344936354b66c,0x38c6346891a39643,0x1a40131434364631,0x921a259493449239,0x91a213134a44f044,0x459f44f493f44f29,0x4389182f09341343,0x302d143145949343,0x2d3495934b3fc13f,0x314913154f02d650,0x953494313c916495,0x94935349449360d4,0xf4954912d4323132,0x3495493db3f43354,0x112d12d31716fb3f,0x313c916309309493,0x389d32f343494494,0x49349389282f4959,0xc91c909454f64943,0x94931313554f6314,0x4934922d151322d5,0xc3fd13f36a22d59,0xa156a754f3493593,0x14139791793854f6,0xd32d505112d39139,0x696a9aa70d1ad942,0xd3595d932d2a4095,0x32354732f5662f42,0xaa22a1a521a69192,0x2a602025401921a4,0x5a2602cc4aab54f2,0x54f452d242124724,0x4f2c3f71717126bb,0xf4c54f3354ff1dc5,0x4f2c2f49302d73c3,0xf5e54f3134c3f1d5,0xdc3f62dd9064ff54,0x154f5d44f669a9aa,0xfcc2a4854f554f69,0x4f373513595d9f54,0x754f35172d552d06,0x49536bec3f52d597,0x13f62d1354935945,0xaa0d3f72d3793abe,0xad54f154f5d44fa9,0x4f564f464f364f62,0xcc2a62d4e9764f66,0x464f3595364f864f,0x154959344957f13f,0x4f6a5596a3564f6a,0xd3f764f664f52d96,0x2d459e54f54956b1,0xb634932d3f535597,0x942a409409471413,0x741417043141431f,0x9170431734147104,0x1341475417045413,0x9023709209099313,0x4202432d20927310,0x28c0f47a2f42d409,0x945234320922a450,0x907913382f0105,0xa64f039690090609,0xc2f31313c2fa64f3,0xa909669820869013,0xf680092026690809,0x7a27a05a986a9a64,0x64fb64fa9202a919,0x4f3593206068a98c,0x2359c64f793679b6,0x2036d3f022f35931,0xa986a9831193d64f,0x68a98a9202a91905,0x62669b64f2d95060,0x927a69c64f2e64f,0x609f948f64f3a092,0xe64fa934f64fe64f,0xa052a40a9092f64f,0xc0d55935314c2f02,0x5315c2f795907959,0x13d64f8901355953,0xd3f023f359359132,0x609f948d987a6a3c,0x434316c2f6692123,0x5028b1f46981313,0x6206984692069809,0x5b90a12132326960,0x24545b4692023569,0x4f404326a6694694,0x92025a6a42146007,0x4246045074f4019e,0x3f2362c0f174f4e9,0x90414160174f412,0x94223f4546464794,0x945060450505840,0x13543374f274f639,0x4f2f1dae3f474f36,0x1251711902323057,0x23231be3f574f30a,0x6268a0474f202010,0x9151960636054069,0x674f635321360352,0x25fe3f139653e0d,0x62554f674f656502,0x5a2602745a764569]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := aC stop_W 236 [0x952108639bc21037,0xd39521037b0da963,0x37457dbc1030971b,0x21032984523d1ea0,0x5d921006d384fad5,0x3845d972d210384,0x210a0384e0d5210a,0x45d9d1d2103846d9,0xd2984e0d52103298,0x9210329845210355,0x84d921030929846d,0x309745d921eed03,0x95d9210384e0dd91,0x38395d921037e0d3,0x18a03845d92145d0,0x846d910309745d92,0x18a03746d9218a03,0x38639d9210374d92,0xea0309845d921ea0,0x84d921ea0374d921,0x10309742c5218a03,0x382c3952103742c5,0x1032a842c52100d0,0x96395210c9842c52,0x9c98a965210c97a,0x10b1d097544d2103,0xa76395210b1d7465,0x21ab03865210b1d7,0x621ab034ad845f8e,0x974521ab0309e84,0xb032bd7467d1ab03,0x74521ab03ba8461a,0x21ab037461ab0309,0x37621ab037a7639,0xb3d037a739521b3d,0x7521b3d00d037521,0xc34b745210319e,0xc374521029e37452,0x5200c31b74528a00,0xc3746192100c384,0x52100c37a7395210,0xa1b8452f9d103ba8,0x103ba2984192103b,0xa7452103ba2a8462,0xd03ba8a9395210b,0x52103ba2a8395210,0x2984524d100c3739,0xa3d18a08452103ba,0x218a00d037a84652,0x8a085210318d7a75,0x1928a03846491921,0x846218a03298463b,0x3297461928a0329,0x19218a037a74628a,0xa032a74a95218a07,0x7a9395218a074528,0x32a7a1d39528a03,0x52f3d8a03739528a,0x7a752fed8a037a74,0x3d18a0752f3d8a03,0xfd52100d037452a,0x8a075210318d3bd7,0x4528a03297449521,0x2101b84521c8a037,0x192031b298464919,0x1b8462031b29746,0x952101b74a939521,0xa743952031b2a84a,0x952101b7452031b2,0x373952031b2a7a93,0x9191009746191ac0,0x8463b19103098464,0x929746191030929,0x463b495210846103,0x1029746495210298,0x649192107a746492,0x1d038469c2103298,0x2103297a84619210,0x8462136d03298619,0x32984621032952d,0x2103297a7469cd21,0x52108395211c0376,0x9652102a84a1da96,0x107a93952107a74a,0x1032a7a84a96b4d2,0x746d921032a83952,0x1f3d037521032a7a,0x8a9652100d073952,0x2a8a1da96395210,0x652102a7a9639521,0x81fda963952108a9,0x2107a963952102fd,0x5210bcd7a9639b4d,0x863952a3d107a939,0x32a8639d921032a,0x9521039e72c39521,0x10745d921032a863,0x210ccd7a9da93952,0x7a952102a6a9395,0x952107a939521dcd,0x3952102fd71fda93,0x7a9395210b9d7a9,0x10ecd7a9395b4d21,0x952149e037a93952,0x7a7395d921032a83,0x13fd00976521059e,0x98452169e0097452,0xd028d7421ac03092,0xe5d1028d3745213f,0x974521ac0329845,0xfd03097419210d3d,0x1921ec0309841924,0x309742eceb030974,0x309a0d2984192ec0,0x45f1d21060d74210,0xe03641921060d097,0x84589e2103745279,0x54d742103090b29,0x52199e037452d2d1,0x984192135fd0974,0x907d8449192d2d10,0x30907d741921030,0xfa19d2d103098421,0xa0374521ea054d74,0x52106fd0974fa51e,0x984491921ea00984,0xa03098421ea03092,0x21ea06fd74fa191e,0xe037449521ea0745,0x75fcd210364521a9,0x929812d491921009,0x10309712d1921030,0x10309e7d812dfa19,0x3b4952100984538d,0x974495210092984,0x146d00984fa49510,0x9521048d09844952,0x974fa51030929844,0x309298449210092,0x4fa1030929749c21,0x298421030929b9e8,0x309298421030955d,0x3092952d842136d0,0x438d13c030974210,0x46d0744952101d07,0x9521064d843b4952,0x844952107fd743b4,0x21074495d1d21029,0x5d92102984495d1d,0x74495246d0297449,0x4d29844952048d29,0x9521029744952106,0x7449192108fd7fc4,0x64d7449519219fd,0x95210e2d64fa4951,0x8fd74495c9e21074,0x495219fd64495210,0x9e074495d9e21074,0xb5201d037449521e,0xd0745201d0329743,0x103e2d7452f9e101,0xfa5d1d1032983b52,0x329852103e2d2974,0x31ae298450ae210,0x52103e2d2ae74521,0x4ae7523ae103e2d7,0xae03e2d752103e2d,0x45256d058d375215,4751240826167]
theorem stop_l_7_4 : af true stop_T 7 stop_d_7_4 := aj (nl := 330) (nx := stop_x_6) (aD stop_P_7 1600 [0x774f05a7323f774f,0x74495a2602023a06,0x4319034893989102,0x313135493290f035,0x325343282d32a44f,0x5a82d45a392382d5,0x9406045a4974f5a4,0x593435a259202142,0x5935a45a5945a039,0xb74fa74f02329932,0x5a402505a01d762f,0x3f5a025973299323,0x2d07595a75922d42,0x12125abb122fa2d9,0x93271c90f05a596a,0xd60a74f66a2754f5,0x2d3a0b74f3a05092,0x3a0693a23a854f0a,0x53545764904103a0,0x523f4b1d70140730,0x33964623e74fc934,0x9396e74fc9316449,0x5763493753765764,0x3707516763657354,0x20e74f7170700a0,0x20a7919939039037,0x1d5f3f5b910a1271,0x20a127912106020f,0x4f11d0b923237970,0x3c9f74f7f3ffa3f7,0xa0209aa92e9a9071,0x19184f084f09aa99,0x71084f19026a2171,0x127921184f017171,0x4f26698a30713c92,0x649359019284f728,0x3593484f384f0537,0x4f3584f5482f384f,0x6b536b8f3f482f68,0x623f484f06061359,0x24aa2584f3129129,0x2e32f2a282025260,0x60202524aa249931,0x276a21922a784f28,0x4784f2e32f259121,0x1329367631202992,0x84f29968a248a992,0x209009aa229884f8,0x2996b5949931238,0xf984f569984f5016,0xf3f7c2f3593637c2,0x20205593f74f5939,0x6906920209a84f69,0x69af3f5690696062,0xf32fa84f2692a696,0xfe9202f32f326a36,0x65a2d92de92e98b1,0xfe96e98b1fbf3f60,0x26a16192ac84fb84,0xfc84fb84ff32f26a,0x3910390598c2fcf3,0xfdb596db40391b2d,0x3fab2d5957935582,0x9232d59559582f,0xd020906692020906,0x1d50f97a5db09242,0x80fdb5984f384f64,0x84ff84f606f84f55,0x4f60c2d51d360694,0x82ff84f30c2d5301,0x35114fc2d3584f56,0x9314f353682f684f,0x92f54f6322965935,0x603a69269056056,0xd2d3a5a84f2064f5,0xd2d69662d0652e90,0xa06560294f601906,0x3572d512fd2d3526,0x12f3512f35932559,0x6322965935291295,0x53a084f625514f21,0x645e962364f674f6,0xa696774f5e92464f,0xf92d60a74f62e923,0x4f3ad2d5b84f2664,0x2d494f3a02b74f39,0xf184f3a2eb614f6a,0xe9784f3a2764f564,0x4f3aeb3a56c84f3a,0xb06794f0694ffb59,0x7a0f994f60894ff,0xf9714f0fb0a94f6,0x6062a594fb94ff9,0x60694f60196502e9,0x6864f02025814f19,0x5394f2305456e962,0x5766a2964f494f32,0x94f71d06a9b94354,0xa9e9e94f02d94f0c,0x9c2f071d5f0ff94f,0x2600a4f606a92e90,0x192291a4f3a02eb5,0xf2a34f3a2eb2fbe9,0x3ab54f2eb0a4fc94,0xe92e92a4f2174fe9,0x5a4f3a4a4feb3a4f,0x62a4f2619256f92,0xfb7a0f6040f90e9,0x20207a0f24602fb,0xc6f909a266a4f062,0x4f6e96d94fb9256c,0xa4ff92e92020623a,0x23f402e9060602a4,0x19267a4f205a4f67,0x1a4f2321212823f2,0x3907029707306a34,0x70902b2d00a4700a,0xb2d3031710390390,0x98a4f41390401790,0xa4f4357917913047,72472390188734217,0x4f3ba4f79aa4f404,0xa5c1d9a4f3280f8a,0xca4f4040169120f,0x4f31791914341191,0x97119353bc280fca,0x10791196910a9712,0x4f039697913782f0,0x3ea4fac2fda4f3da,0xea4f51393ac2f379,0x79a9074701412119,0x9260a92a92a92602,0x91fa4f341197976a,0xb4f0b4f0400b4f5a,0x9231011b4f47941,0x5db427a02a0a9842,0x2561df98461df920,0x60094a9f90824a9,0xa959434135042a39,0x280f5f90b4f5dbf9,0xf51b4fda57933935,0x515793982d345bc2,0x6203900920390390,0x8095269082092092,0x8580685825202025,0xf6f9620209420920,0x56092909923f24e1,0xa4a23f209606f97a,0x90f9240697a57a47,0x46429f9062060900,0x9a9292a080296806,0x6693905f98080202,0x3b08609009062540,0xa24f892094646802,0x981d991212991239,0x90090239039c2d23,0x4132936134633903,0x3912960635923493,0x7123012467a41310,0x47a4310642914604,0x4493189293296343,0x412916363438960,317901150171473]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : af true stop_T 7 stop_d_7 := (ag (ag (ag (ag stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := ae stop_d_7
theorem stop_n_7 : 1184 = stop_d_7.length := by decide +kernel
set_option maxRecDepth 16384 in
def stop_P_8 : List (List Nat) := [[0,2,1,3,6,7,13,8,5,12,10,17,4,11,22,20],[15,14,19,9,18,28,23,21,34,40,42,44,32,24,25,39],[41,53,29,51,27,45,60,52,113,79,35,68,36,239,77,66],[67,61,46,81,145,83,43,31,62,82,73,91,78,30,131,98],[129,124,87,38,116,277,158,136,200,130,176,293,178,330,69,162],[157,1078,1229,1552,139,133,278,943,123,1265,125,206,16,135,1636,138],[143,1814,201,269,382,335,142,392,180,1547,1554,1555,1556,429,70,1638],[1646,1660,241,1683,388,1764,889,104,900,905,906,957,304,1056,1057,1095],[413,425,1231,1258,1288,1406,1445,247,501,1508,295,147,1668,126,387,1710],[225,1818,1822,1841,1850,1856,1865,1869,1921,1922,1923,1924,449,527,296,339],[132,891,893,895,918,929,930,931,932,933,548,942,475,380,965,1009],[1028,1050,1058,1060,1062,1074,1076,1079,1080,362,1119,1122,1133,64,1156,203],[1223,1251,1296,411,1341,238,1356,357,1403,1404,1405,1408,1409,1429,1431,1436],[204,445,1469,1474,1475,227,1507,436,1509,1515,1516,1529,1531,95,1549,1553],[1561,464,1585,1586,332,1613,1616,1617,1621,1622,207,1625,137,439,1635,1637],[1639,1641,1643,1644,1647,1648,512,628,448,1690,1695,1719,1721,1751,1781,1809],[1816,1819,1832,1838,154,229,242,243,1896,172,1920,75,208,150]]
def stop_d_8_0 : List (List Nat) := aC stop_W 56 [0x3afd84521036ae7,0x457ae21037451921,0xae845282d8ae1038,0x2d103745282d1039,0x84282d1030974628,0x3ca84519282d103,0x5aae2103745282d1,0x10374210309bfd74,0x452103cae745bae2,0x309846524bd1038,0x52dae10374524bd1,0x384619230d10384,0x30d10374395230d1,0x75230d1037a73952,0xd103098452eae103,0x452fae1037419230,0x107449519230d108,0x2103e3d84495230d,0x37452103e3d74519,0x21be10374520be10,0x10384522be103745,0xdd210374519cfd2,0x365d85c5d2103645,0x21690365d8452170,0xd84519210365d845,0x361d84521690361,0x4521033be7451921,0x103745216903dfd8,0x1921c9d038454be2,0xefd845215be03745,0x4521d9d064521703,0x37be7456be21037,0x8465215bd0384521,0x731a845215bd0309,0x458216931a845821,0xa2131a74658131a7,0x31a852131a59645a,0x2173891a84519821,69]
theorem stop_l_8_0 : af true stop_T 8 stop_d_8_0 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 727 [0x20104a4972076c49,0x2032924239270201,0x90b940baa9ba4930,0x202329863f32903,0x20e9023229243203,0x20e904a740ba6bba,0x9963f3290404a04a,0x4501250393229032,0xa0274a7495028252,0x2a9012102e907405,0x1240204041212b91,0x2020e92041242720,0x882f20240babcba,0x202b63fa63f04101,0x2c63f30403ff0f20,0xaad63fff0f079204,0xe9082e63f0407a0,0x982f2020274a727,0x270073ff63f24101,0x3232173f32423201,0x963f229239323292,0x73f32329203292f9,0x7f63fa63f3203291,0x9029202292b29302,0x72073fb63f7292b2,0x903b204120839023,0x3b403b1c3b20202,0x23924020280042f2,0x290249249a82f020,0x25273f010fa02020,0x24924910da902405,0xfb9a910da92049b9,0x893099b9a98a0373,0x3d9273f08903fa30,0x312603170399373f,0x3201192421509234,0x239040473f303210,0x8230203193249324,0x90323524282cc343,0x932e50f324239283,0x194972019495231,0x3092092428234382,0x5080390b94701949,0x2001f5001f573f52,0x508039520408058,0x808099b908080808,0x4193903803998890,0x4019239773f673f,0x673f2192b92192a9,0x240620470620249,0x620249773f242642,0x92e9019019019265,0x873f05970b23f02e,0xd0190190a73fd2d8,81383175669150085,0x73f95d21210d2d12,0x51f0790db0a51f1e,0xdb06295d1985d0a,0xb51f04b0b51fa5d,0xd0201900b2e73f01,0xc73f1fa1f039a9e2,0xf219083f04039010,0x183f8d2d0120142,0xe2d2383f283fa5d7,0x190190190190202,0x2d80222f1019222f,419791871]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := aC stop_W 63 [0x91a84521693891a8,0x521731a845192138,0xa84543d2131a76c4,0x1731a84540d21031,0x5210a031a8452f0d,0x31a84521031ae984,0x217031a098462170,0x31a942b521031a84,0x9031a09946521690,0x45d921031a845216,0x31a845218a031a8,0x39521031a8461921,0x1a7a739521031a74,0x1921031a09852103,0x2d8483d519210384,0x92101a8451921035,0x844952101a744951,0x1a29849c5192131a,0x5213c031a8452103,0x1f9376c457b81374,0x76c458217386c452,0x46581374582170d3,0x1038457b8f90376c,0x7b8791037457b879,0x3ffd757b81035975,0x45197b8103845810,0xb03845821f9eb039,0x45821034c845821e,0x3845821f990d039,0x210317d84582190d,0x39458217f9039458,0x1f90384582169f90,0x845aa21f90384658,0x1f90384521f9039b,0x857921f903745792,0x9035974521f90359,0x4519821f9039521f,0xeb0374521f9eb038,0x4b6d521f90384521,0x34c84521f9031dd8,0x4521034c74521f90,0x90384521f990d038,0xf90337d82dd4521f,17697]
theorem stop_l_8_1 : af true stop_T 8 stop_d_8_1 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1260 [0xf2d2392128219219,0x2019683f03928980,0xaf1f2e2d20520f01,0x19310202783f8f2d,0x883f31302b71f23,0x1020202130390301,0x2421010812e2d010,0x919120f012803291,0x8b29010593190199,0x9232980931381803,0x3d3103f2dd2d8032,0x2803322f038013d0,0x93138181a319010,0x3f583fa73f3322f8,0x9689060608c83fb8,0x185d60606101901,0x67190190b83f03d1,0x1606051060606060,0x8080329c83f13d70,0x308032923293030,0x2395d14119219241,0x310231923103003d,0x28282392013d1610,0x9229239239212828,0x6bc09930bc019309,0x204d83f06a203060,0x3d2aba5d010b82f,0x40193032020e83f,0xa0aa032e0f240792,0x4f83f0aa02e0f03a,0x30aa0aa0093f2e0f,0xf069202739203920,0x2d0d010c82f24193,0x393f32370293f13d,0x320683f3083f5e1f,0x20308320193fd83f,0x230242f20803238,0x232509242393f323,0xf923923232923239,0x93293239239573f2,0x3923612f24040322,0x8103193099032b30,0x83f3998c93138329,0x99293fe83f8783f1,0x3030308099308080,0x390493f1a91c51f0,0x3f031f60f2f21f10,0x3f0260d260d10159,0x15a01b5d010170c2,0x91010493f1a9160d,0xf1b5d0d51f1793fa,0x1901949790790793,0x49993f2062893f02,0x3908286e1f20108,0x6e1f08aa93f49082,0x90806e1f080a98a0,0xa1f0190390a98084,0x3fbf1f0190190191,0xf039080808c93fb9,0x2070d0202e93fd93,0xa3f360600b70f93f,0xc5d7070d070d0fa0,0xd5d00b037042467c,0x9608c06df5d0e5d3,0x8c42406196015701,0xa3f57a3f6a3f0606,0x92ba3faa3f9a3f08,0x21216d120216d104,0x24942ca3f32893f4,0x84da3f04804216d1,0xd242092526d28a23,0xb3f0419416194e0,0xb3f2420925262624,0xf93f032060190191,0x38032619212b3f36,0x6d5d06060781f491,0x1901906226d3b3f,0x936d6b3f5b3f4b3f,0x36d036d204924924,72356249866352336,0x90103a90526a3f56,0xfa3019049202301,0x402f3207b3f3019,0x92097a3f0670d23f,0x21a91b0f8b3f2700,0x3503124323930b1f,0x3203230123234324,0xb1fa99b3f1b0f32,0xe5d343243a90b1f2,0x960323a98a8a3f60,0xf11914321921203a,0xd821a912bb3f0ab3,0x6e0d2ca3f9a3f0f5,0xcb3f4b3f101b3f1,0xdca3f123d62a912,0xa90c3f0fb3feb3fe,0x924914924924946d,0x946da946d146d204,0x98aa3f6006d0a3fa,0x4925b3fa9102b3fa,0xf01c3f6412019039,0x36b3f202c3f19ba3,0x930399cb3f33c3f0,0x37370d0363a9231,0xfa6030356d534c3f,0x8c56d520d70d770d,0xd35020d43232343,0x6060a901902c1f52,0x6c3f6098c64c3f0,0x7b3f3fa399023606,0x3f037039930a9019,0xc3236a96068c737c,0x56d56d41f593f68,0xc3f08c3f657c3f03,0xac3f6150d41f8c39,0x2545fa56d57025a9,0xc3f560d41f8c4525,0x7050dc3f65cc3f0b,0xa0d3f99fc3fec3f5,0xf038193231a9399f,0x3f350932316d31d3,0x38233d3fd82f342d,0x323231432d3f2636,0xf02a9219ab3f1432,0x3f386d3f5d3f24d3,0x317d3f328c3f6c]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := aC stop_W 65 [0x90384521f90317d8,0x45b52f903745217f,0x39974521f903998,0x452169f9038452f9,0xf90384521f903c98,0xc4521f9038451921,0x3cb84521f903ca8f,0x82f4d10384521f90,0xfb845823dd103845,0xaa2103fb84658103,0xfb8452103fb9b845,0x92103fb745792103,0x3fb952103fb59757,0x6a81703845198210,0xeb039456a8103745,0x45217eb038458217,0x38be8454dd217038,0x5821703bb9452170,0x3bb84521703bb84,0x39452103bb745821,0x210a0384582170a0,0xc97c458217039458,0x1703e99458217038,0x394582103e984582,0x1703c99458216970,0x374658170384582,0x845aa21703846817,0x2170394521703a0d,0x8587921703845879,0x9217037457921703,0x5984582170359957,0x5217035975821703,0x1703945217036bd8,0x5821703ca9451982,0x21038459be210374,0x5b5792103745b579,0x8210385b52103597,0x37458da1037468d5,0xb582103845e9d210,0x9945821690399942,0x103997458210399c,0x9745792103998468,1469190201]
theorem stop_l_8_2 : af true stop_T 8 stop_d_8_2 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1420 [0x38d3f0621931e923,0x509323cc2f63502f,0x93fa399367d3f343,0x303bc3f538931908,0x6319031a9239d3f0,0xfad3f0190a90e41f,0xfa30a930990613d3,0x1939930a9bd3f03,0x9049031973cc3f03,0x9c3f7522f02a1f0a,0x5093192143139903,0xa9323103a9181431,0xdd3f02a9cd3f1432,0x31b932dc3fc93192,0xa938a1fed3f38a1f,0xffd3f34323393193,0x303ec3f5389340e3,0x22e3f30201e3f319,0x32082302862f0a93,0x20104e3f163e3f0,0x11916e3f325e3f62,0x2302715058237e3f,0x308e3f30190a9049,0xe23f309230309e3f,0x7e1f273fc3f53703,0xfa05701019019019,0xfae3f042417c0590,0x3f10de3f5ce3fbe3,0x4124201211920ee,0x491420925fe3f21,0x1901ae3f0606db6,0x1901060649fe3f26,0x4b00b03c1f0f3f0,0xbe3f50b0fa00b00b,0x190100b00b3c1f52,0x2922907c590266d0,0x93f3f202f3f5910,0x92ce3f590590092,0x8a50141218205949,0x12188a0f4f3f2412,0x5f3f2066d101210,0x48a28aa98aa98a0f,0xf3f8a0fde3f8a08a,0x9108a28aa91a98a6,0x91a949121207f3fa,0x82049149ee3f8013,0x9248f3f132390101,0xd0f3f209f3f10804,0x622f15f3faf3f66,0x67bf3f03030d030d,0xff3fef3fdf3fcf3f,0xd4905a019060193,0x4f029d3f030d03,0xd706597030d104f6,0xd0399304f3204fc5,0x3f20d30bc3f51370,0x2924924920d535bf,0x76d597c5905901a0,0x990d910504f30592,0xf0704f3fa329604f,0x57099804f3d9273,0xa04f904fc5d70376,0x591059091d7cb04f,0xf5933d05991d7c31,0x5d077c33dd04fc04,0x91d091d7c4240fac,0x4fe04f059f93f70,0xd7c214f114f014ff,0x15933d8959159091,0x2592314f45919590,0x3d873f91d7c4414f,0xf33d614f514f5903,0x902c914f814f0714,0x3f1b14f037086d21,0x4c14fc04f76d34cf,0xb1f241b1fd93d14f,0x4040a4d2d8b04041,0x3841f14fe14f4042,0xd4509553d43d4831,0x4f59232df3f3d996,0x6d401313324f42c1,0xef3fb6d524f0170a,0x3824f724fd04f232,0x4ff3f924f0321901,0x3a24f724f4593593,0x4020194048e1fd9,0xe1f4190c24fb24f4,0x4f4131381a73f9c8,0x5095f24fe24f43d2,0x4241134f4d9034f4,0x103704514f23004f,0xd334f01704013c6d,0x24f614f232104fb6,0x6b01a0f13d6d19d,0x43d930f0534f606b,0x1980d01960e24f2,0xa85d6b1a0ff6de6d,0xd204f0b5d934f6b5,0x4fa34fe04f904fd5,0x24f53dd14f930fb3,0x196f24fa24f824f3,0xd06bd6d6c6d1960,0x34fe34fd34fc34f8,0x44f244f144f044ff,0xfa5706905492693,0x4f1a50190501050b,0x190fa3019029044,0x690544f5d90704f3,0x4f80d05057069492,0x34240a1d0102c64,0x63d01c34f424f04f,0x70a1d0a1d0844f2c,94470382216557604,0x63dd34f0608a038a,0x35a32c944f32c0d9,0x4543232343203a1d,0xf2c507d353432323,0x3707a1d07da1da44,0x8a0307d8a4323234,0x44fb44f1507d8a50,0xf96d114ff5d2013c,0xd44f1063de34f034,0xf00e0f2c063de44f,0xb04f06d304f70181,0x4f080102b3f8214f,0xc73f181f0e0fd9f3,0x30291a0342f10107,0x302c30054f30f44f,0x902c154f60503092,0x1942124714f03201,0x93254f03e6d7086d,0x4f0170a6d194192d,0xf6d134f814f25235,0x4019019019711f15,0x3901ac0f454f0901,0x4020204091081020,0x4b010554fac0f020,0x908020408a08aa90,0x9190101a90398204,79096203925797890,0xe1f09e1f49014147,0x754f6654fbd3f709,0x461f954f854f0190,0xba54f010fa0962f0,0x249b1f02040b54f0,0x1034040dc0dc9b1f,0x4d54f0c54f40a24,0x654f4209a10e54f4,0x310370cc14a54f23,0xf01701020a1317d1,0x4f232754f164f064,0x5a01327d13c54fb5,0xae1f3a1fd54f0190,0x27d617d0190ae1f0,0x2040202854f03090,0x2f30621f364f0940,0x4f02c0621f030360,0x64f621f04020a995,9484099399428]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := aC stop_W 61 [0x2d10375210399597,0x74582121d0384589,0x41d1038452121d03,0x984658103b984582,0x3b9a0d845aa2103b,0x58792103b9945210,0x3b9858792103b984,0x792103b974579210,0x9597582103b95985,0x2103b96bd852103b,0x37451982103b9945,0x210342d84566d810,0x5c845210342d7458,0x6581690384582103,0x38458aa21690394,0x5216903845aa2169,0x4582169039b947bd,0x3a0d8452169039b8,0x7921690384521690,0x385821690359858,0x5aa21038b0d46581,0xb0d4521039b8b0d4,0x21037b0d57921037,0x745bc82103845abe,0x4d2103745823d103,0xc9845d982103845a,0xaa2103c984658103,0xc974521039bc9845,0x58210b1d75792103,0xd0374582122d0384,0x45821ab038452122,0x1034b946581034b8,0x5aa21034b8458aa2,0x9b947bd521034b84,0x34b9b845821034b,0x4521034ba0d84521,0x4b598587921034b8,0x8465813ba7582103,0x81031b8465818a03,0x1037468aa1037465,0x4681039b7465aa]
theorem stop_l_8_3 : af true stop_T 8 stop_d_8_3 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1237 [0xf0d81f0d90d81f9a,0xf101901949010a62,0x19160199a0f0564,0x64f1764f664f0624,0xa964f191199a0f08,0x194614a64f8c60f,0x91194c1f0b64f101,0x51c64f3104141411,0xdb6049261414509,0x160c64f265a65a06,0x50492537d0190106,0x6905fa5015704b0,0x50190500b069505,0x290e64fda02908c5,0x92074f515f64f610,0x39056057047d0504,0x74f424664f014240,0x24704b60f0d01e91,0x74ff0d0764f608a4,0x541218f0d0106062,0xd374f5f0d48a214,0x9608af0d5158181f,0xc8a548a28a2108a3,0x1f23f06474ff0d2,0x49218a015010108a,0xf0864f6012103910,0x91a901e51f106e51,0x8e51fd91a9564f13,0xa5629da290574f50,81127499899114008,0xe9674f42421b64f,0x74f0537d10774f19,0x801908084985898,0x2121974f01401212,0x4fc74fb74fa74f21,0x9e74f101829121d7,0x12108492182b1f83,0x702f14084ff74f10,0x84f50951184f8181,0xd73d0106802f1b92,0x26d79384f73d3195,0xf04053d43d4a74f0,0xd68584f10157d184,0x4f5684f626117dc6,0xf4984f884f573d78,0x510423a0b84fa84,0xf5209684f219b74f,0x2e73f6c1f5c1fc84,0xb13151505054520,0x240925442f195195,0x2409209212309121,0x74f20923a0534141,0x94032d84f09784fc,0x921923134091010,0x33f0959092023a0,0x4f32124212292392,0x5252542f242152e8,0x42133f04b1f84f2,0x8284f04d74f21242,0x12092512884f8234,0x6d1e0d2120123924,0xd84fc84f984f2109,0x219094f62602db26,0x20b26020294f194f,0x4f2dc2f2520b024b,0x92025020394f2509,0x2592494f59202025,0x920594f28a259259,0x219239a920394f21,0xf3294f194f20694f,0x259252794f592394,0x390cd3f20239594f,0x4f334f1242792390,0x39a920894f28a206,0xd80a0412dd3f8392,0x94f20994f2164fb6,0xfc94f2894f5b94fa,0x9239e94f2c925d94,0xfa94f202130f2027,0x26a0a4ff94f20b94,0xa4f262127dd6d26a,0x2a920252a4f26a1,0x132e82f250894f52,0x91a4f2e82f20b213,0x32c902092023a4fc,0x2e94f39024259231,0x4a4f219219213131,0x219239b96a4f5a4f,0xf26192607a4f1916,0x1f23daa4f9a4f8a4,0xa4f1911911911913,0xea4f6da4f06ca4fb,0x621943923d2fa4f4,0xbe1f424722f20b4f,0x4f57b01b4f219119,0xb4f0905009ca4f7a,0x4b4f7b194043b4f2,0xf1b96b4f50955b4f,0x64964a4f264d97b4,0xb4f600b4f606db60,0x616ec2f130f5b4f4,0x13a0492646196562,0x962198a4f057a4f0,0x55a4fcd1f8b4f520,0x4f50505152024b50,0x920b23230bcd1fca,0xb624909256521951,0x9269b4f0921092d,0x4925310ab4f4124,0xbb4f0969a4f0093a,0x320929090cb4f090,0x9a91f6a4f0921959,0x920920267d3a0900,0x2392292db4f52625,0x2524215eb4f61229,0x2425625247d25249,0xaa4f62424b24249,0x925126262626b4f,0x3d62139249212412,0x4f8b4f26397b4f02,0xf049079fb4f049bb,0x4f062384f0c4f934,0xd1965a6060bc491c,0x492c4f0bc0606257,0x93c4f265a060db60,0x4f019060610c4f64,0x1f49816c4f5c4f4c,0x2684fd5d07c1f07c,0x71f9c4f8c4f77d06,0x1a4f094f507c1fd,0x9cc4fbc4fac4f0a9,0x2784f0712f0712f4,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := aC stop_W 52 [0x791038465103a0d7,0x5986587910374658,0x6581035974658103,0x9810374651981038,0xcb74658103ca8461,0x4639581038468103,0x81037a8639581037,0x10386581037a7465,0x79aa21038458d0d2,0x3598579aa2103745,0xaa210359745aa210,0xbbe745aa21eb0385,0xaa2103cbe8452103,0xe845aad0d2103845,0xa2103845aa2103db,0x45aa2103ca84519a,0x5210364521ebe037,0x384582113d038fbe,0x21039b8447d58210,0x9857921039b74579,0x39b5974521039b5,0x3d6452113d037521,0x64521ec03745210d,0x505d21036452ec03,0x210745192103a0d8,0x85792103597455a8,0x7921075198792103,0x58792190d03855a8,0x1038587921030ce8,0x455a21065879d0d2,0x31ad74521030ad7,0xa7fc579210374521,0x5a7921065792103c,5]
theorem stop_l_8_4 : af true stop_T 8 stop_d_8_4 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1135 [0x52580d0ea1f49190,0x9083d49ec4f290d0,0xc34f6226d83d207,0xd23977d0262884f8,0xd1d4f4900d4f2093,0x4f0622d4f083d083,0x83d3d4f93d08ad3,0xf02024d4f62101f2,0xf4b3f079206a25d4,0x98c4f062984f1e34,0x1f206d4f2093d23,0x98d4f93d07d4f621,0x8f34f5b3f0cf1f4,0xd4f990f0cf1f9c4f,0x43d790ab0abad4f9,0xd0837d0e6dbd4f6,0xcd4f990f02020399,0x1c4fdd4fab4a5dab,0xf53d40f3f6b3f079,0x2c4f0e4ffd4fed4,0xf1e4f077d4244c4f,0xd4f0d4f90d2ab2e4,0x4e4f62087d24c406,0xf6d206a24c024c02,0xf5e4f0239ac4f010,0xf2991f902f04c6e4,0x240790902f202991,0xa0aa8e4f7e4f4904,0xe4f657d0044faa0a,0x2a4f6a84f5c4f09,0xa3d20204c404c0aa,0x144f0aa0aabe4f49,0xaa6c4f0de4f6ce4f,0xe4f620792a3d04c0,0x79206a4924c020e,0x2039062b84f1244f,0x620b1d49a3d2087d,0xb1d49a3d87d0fe4f,0xf71f20b1d08344f0,0xf4f1402822f0822f,0x2ec0477d766d030,0xb201f2f4f2001d24,0x905252503204b204,0x4f201f0202402403,0x258ae5d704b04b3f,0x24f4f0b202404b05,0x922f25f4f0204020,0x908b4f2c84f1f5d0,0x6f4f2001d28c4f03,0x922f8f4f01d07f4f,0x922f020490249249,0x2699c4f0390106d0,0x6a3f51570690549,0x20fa0811f5070d05,0x504925030811f40,0x690be3f5fa5704b,0x5f71f501900b0695,0x504b5069f71f9f4f,0x822f70503af4f0b,0x5a920bf4f0b20502,0x39010506925f4f54,0xab1fcf4f5ab1f020,0xdf4f0b50304b5069,0xb25039520470390,0x69254502a920ef4f,0x2502ac4f03901050,0x8924924932492293,0x9389a94324389a92,0xa9b989249249289a,0x67d3b0f89a9b989,0x7c0590fa037067d,0x3f0597b3f0370424,0x5f0ff4f3bc4f2f,0x2021940233f2105f,0xc4f0205f143f3f03,0x20305f24ec4047c,0xf405f24020402031,0x9209209ce1f20b61,0xff4f08a049020200,0xe1f0505fb61f0402,0x9202ec020092090c,0xf102705f020605f5,0x2a22f305f2020005,0xf202b3d0bb4fd84f,0x4902b05f0a05f905,0xa22fa91f105f010,0x23438970767d3b0f,0x2f89389059034323,0x64f0444fa9398964,0x2932e1fa939a939e,0x9204924924932492,0x3a9432438c60fa3a,0x2e84f3f64f60704f,0x2e1fa9023a9eb4f3,0xc05fa92049249249,0xa9e05f2d05fac3f0,0x9249b62fa902f05f,0xf0544fb9a9204924,0x290292392b9a9074,0x4239540390f05f30,0x97d65d0d06924952,0xf993f239590d7050,0x74feb644f4f3f8b3,0x5f2f4fec4ff84f21,0x28a279115f39b940,0xa91f2315f390215f,0x1063d1e0d282a939,0x494115f2001d93d2,0xf3f03204b42333f2,0x390d4f70415f645,0x3f2081f20515f404,0x4f6f3f9b3f615fa9,0x2391d4f2274f1b84,0x2494505f3f4f715f,0x2042433f04b4615f,0x348a815f04d74f24,0x20925e0d2d4f28a2,0xaa4f2424b2424924,0x2512626262915f04,0x533f715f2494209,0xf3f03a15f64024b4,0x401d515f243d4f77,0x454f944f39a7d390,0x9a7d39b9374f364f,0xa9b15f2024239b93,0x4c15f212b9213132,0xad15f02025052a92,0x2394e15f28a20208,0x81fb9081f202105,0x25f025fb9a7df15f,0x4f554fa44f225f21,0x25fb92ca7d474f46,353783522803]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := aC stop_W 62 [0x30ad751ce7921037,0xce57921037579210,0xd03857921031ad72,0x5dc8210384582111,0x3598519821035984,0x11d0359858227d10,0x75dc821035985821,0xce2103745213ce03,0x744951982108454,0xc519821384495821,0x9943b51982103949,0x1032984519821032,0x74fa519810384582,0x519210384fa58103,0x451982103db949dd,0x103db84582103db8,0x38452103db745192,0xce210374582104d0,0x37458211c038455,0x55dd2103745826d1,0x21037458213c0384,0x845218b3897458dd,0x894b849a52169389,0x57b28b03749a5213,0x21038456ce210374,0xd57b2103849a578d,0x3745210300e74f2,0x540d21038457ce21,0xa745218b034a849a,0x169034a94528b034,0xf2d521034a849a52,0x3e9849a5210a0384,0x52169703949a5210,0x849a521703c9949a,0x3b2d849a2170309,0x4f2d521703845217,0xb2d849a5241d1038,0x92103b98452103b9,0x4f2d52103b9849a1,0x97d849a521d5d038,0x1698b03949a52103,0xf2d5218b03849a52,0x45218b032ad84]
theorem stop_l_8_5 : af true stop_T 8 stop_d_8_5 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1125 [0x202420625f28ab92,0x8a38a3b9025f725f,0x28a202028a825f02,0x202505325f24925f,0x10c44f1241201239,0xf4f4d4f21ab3f210,0x98c1f39215f605f4,0xfc44f80bb3f83903,0xb25f0455d4f70a25,0x15f39705f5f4f0ec,0x9039f82f20420203,0xc25f96d80cb3f83,0x3dd25f001d46d4f7,0x623923949128a21b,0x60e25f123d21eb3f,0x9215f21905f6f4f2,0xe44f1e0d2120123,0x7f4f7d4f21fb3f21,0x8c1f2020315fa05f,0xe44f800c3f839039,0x1d035f8d4f70f25f,0xb05f8f4fb3d135f0,0x932492293c62fa92,0x3a9b9a9204924914,0x3a9b9235f60054f,0x54f0911fb9a9b91,0xb93f39239b90b901,0x42435f335f429232,0x424cd4f9d4f2535f,0x492439420925635f,0x29ed3fc93f239424,0xfad4f2674feb154f,0xb22f4239b92f9cf4,0x935f835f735f4320,0x5f40392404dd4f70,0x41303919735fe933,0x313a35f640ed4f16,0x5f1b35f0320390a1,0x42932b835fbb1f43,0x5fb7d3fd4f0ac35f,0x90f35f2bbb1f9ae3,0x3f1c3f30a0045f41,0x45f245f230145f0e,0x2bbb1f02020445f3,0x11e3f2c3f381183f,0x34774f86d9f3f293,0xc9df4f0e4fbd4f0a,0xac25f1b93415f97d,0xdde1f535f4de1f39,0x40c35f6434c1d0c1,0xc1d49404c0204390,0x1d0424192e3f0790,0xd640c1d24942040c,0x439240ec042103b7,0x41e4f20d1d0ec203,0xc3f19c7d20d25f40,0x2d1d204d1d545f1,0x5f22e4faf3f3c3f7,0x50243134ec0b3d51,0xec635f42439d25f4,0xe35fa35f4283fd1d,0xe3f645fd1dec402,0x45f945f845f1745f,0x3d2039b25f02c7da,0xc7d383fd1dec439b,0xc7d424874f0254f,0x1013e3f012023902,0x3e3f202d15f39020,0x120123902a920201,0xd17e3f210416e3f2,0x5f209ef4f4e4f2a6,0x6e3f2039020239e1,0xc02a9204210354f1,0xc01c1a0992492491,0x5f0599e3f0370101,0xe4f04010370424b4,0x2f0051f0d910b935,0xe4f0424019e3f0d6,0x9a9bb219a9039046,0x192d7d89a9592698,0x192d7d09219589a9,0xf09052bb219d45f2,0x20b41f3919395e45,0x20290190592f45f0,0x301902024019020,0x8229055f2840804,0x4020a92903902424,0xb092101a9e903049,74626676023168299,0x30a9990124155f09,0xa9bb0301930a9099,0x21232030a9020990,0x2424202131032009,0x92090343229255f,0x69098202c96909bb,0x9c00969096909131,0x3091909038092059,0x455f091355f59509,0x69591902093d9094,0x921969069009c910,0x9706906901907195,0x9071a015010355f6,0x9249310e7d710101,0x8960455f26970694,0x39c1f555f39c1f0,0x5893894323823452,0x9202195190957310,0x7084655f09180840,0x70492651067da290,0x80906906655f269,0x9869e62f69269269,0x2080928697698936,0x5f5da54525482515,0x1018585852952975,0x91092692bb092085,0x280929c009269230,0x4092592092091909,0x28030921d7d855f2,0x4324692692bb955f,0x4321928923230432,0x82692892a55f8192,2018898521]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := aC stop_W 71 [0x103745e5d218b038,0x218b0300e845e5d2,0x3845218bd5d03845,0x3cdd8bdd45218b0,0x218b0397d845218b,0xc984521698b03845,0x18b0309845218b03,0x871d45218b038452,0x8b03845218b0381d,0x5218b03ca8451921,0xad849a528ce10384,0x1035c84f2d521033,0x9a5210310e849a52,0x309945210310e74,0x6903b2d849a52169,0x749a5bc210384521,0xd92103849ce52103,0x3749ad92103749a5,0x5210b1d74ace5210,0x3849a521ab03849a,0x87d03749a52187d0,0x9a521034b0994521,0x984521034bb2d84,0x210309849a192103,0x5192103b2d84f2d5,0x3749a52115d0384,0x4951921084bce521,0x3949a495210749a,0x10329943b9a51921,0xa5210329849a5192,0x10749a5211c03849,0xa2d521064a2d9a52,0x21037452103cce74,0x9a521add0384dce5,0xd0384521ece0374,0x6d70389845276d1c,0x5276d69038984527,0x899452fce1038984,0x3a384519276d103,0x1c0d03a38a7d4521,0x9452105ad3898452,0x898452103a314d89,0x3a389945210314d,0x452703a389845217,0x389945203a389b98,0x3a389845216903a,0x5203a3894b845269,0x3845192103a38994,0xd210374524d2103a,0x452103a320e84524,0xa5ad3845210320e7,4530435]
theorem stop_l_8_6 : af true stop_T 8 stop_d_8_6 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1042 [0x92b55f020a90ee1f,0xa90a9490230a905,0xd55f99024062c55f,0x99030a909930a9bb,0x3692026999bbe55f,0x45f4f55f3692b55f,0x43f55f259232093f,0x92a55f3432592592,0x65f382692065f691,0x32193a939923c921,0x9259309309235920,0x959359165f345935,0x3813c55f284d7d39,0x2893231938032024,0x232065f692892343,0x190dd1f3192b938,0xa90dd1f320719073,0x2020690690425e7d,0x3202020280459043,0xf265f3cb1f302020,0x8981934320269cb1,0x9365f31930433969,0x1923027369890206,0x2892465f81928b32,0x2192020b92598289,0x6928409282409219,0x229565f248246921,0x98b0908098921280,0x2409209690918690,0x8410182912821269,0x1f098018633f1092,0x213212421040696c,0x3909626690692191,0x9092392192392192,0x86923921269c969c,0xc969239065f2665f,0x939219239282469,0x919090219690519,0x9219096909690919,0x92092192192e45f6,0x1909219229092290,0x20690092e45f765f,0x6909219409240919,0xdd1f2733f1907092,0x19620621690693a0,0x66906247d6249262,0x5f69269207809262,0x2420780269269086,0x5452405249965f24,0x2392d0d202021020,0x90a65f6692496924,0x403039020289206,0x65f6939404020808,0xb0922926909c65fb,0x9265f2f92390939b,0x9869833fb65f3922,0x65f390390190139c,0x92bed1f869ed1fc,0x929c982665fc9202,0x8c92bc93ed1f0203,0x929c91365fc93c9,0x313a65fc91865fc9,0x65f2309828b09239,0x565f955ff9239284,0x555f255f055f2392,0x9965ff9239755ff9,0x28c932392c92423,0xf282409239a90404,0x989a9301f3928a55,0x2828289a9b989a9b,0xa03a243a523a2848,0x905011d190193a03,0x2cc192823a503a01,0x2458219252521925,0x23a8352192192428,0xd65f851903900f0f,0x92423e65f23a8282,0xa19f65f83a281921,0x1934323a21324323,0x523a821523a523a2,0x650f23a28190523a,0x2819525252dc2192,0x52bb2524e65f5238,0x19019252dc25219,0x19231f506919019,0x53a06903a050195,0xa05019661f501905,0x9252cc5219380153,0x525252cc25250521,0x2521925219219219,0x50f23a0190119219,0x5190505198190396,0x92099a93a0249249,0xa90a9075f23a020a,0x4902303275f175f0,0xa9062375f0a90a9,0x30a909930a999024,0x9030494020a94930,0xa4475f33a33a2329,51]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := aC stop_W 66 [0xedd86ad452103a38,0x3a314d8452103a3,0x8452103a34a84521,0x2703a374521703a3,0x3a3845203a3b9745,0x526903a374521690,0x34b7452103a3c984,0x4652103a3845203a,0x3a38452103a3098,0x103a381d871d4521,0x3845192103a38452,0x3a3ca8fc452103a,0x8452103a3cb84521,0x103b984520d21703,0x20d21690384520d2,0x974520d21034b845,0xd210384520d1030,0x37452107ad645192,0x17038bd84521006d,0x84521038bdb98452,0x38984521ddd0389,0xc0d03898a7d51921,0x74521030de751921,0x1c0d038451de2103,0x521c0d034a8457b2,0xd03845217c0d0384,0xc0d0399845b521c0,0x4521c0d03b984521,0x309846521c0d038,0x1c0d03ca74521c0d,0x3898452102de3752,0x21033de74578d210,0xa94540d210389845,0x7389845216903894,0x210a03898452f0d1,0xc9945210389e9845,0x1703898452170389,0x9842170389098462,0x10389845b1921038,0x2b52103898468d52,0x9945216903899994,0x38984521038999c,0x210389b9845241d1,0x84210389b9cb8419,0xe103745230e10389,0x452103895c845230,77318379813017]
theorem stop_l_8_7 : af true stop_T 8 stop_d_8_7 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1283 [0x75f832432475f382,0x5f34323232193a95,0x9775f3aa9675f2f6,0xffe1f33a875f3821,0x31932193a932975,0x32075f3fe1f38032,0x75f352875f343509,0x3030a909930a999a,0x319a93191031999,0x8df7d31931903192,0x1d50193a11d231f0,0xd519702318d11d31,0x70338d28d0f75fc3,0x5f1911d192190195,0x19585193a661f28,0x23375f2843995705,0x9323192803203438,0xf239a93331f19831,0xf3575f2531923175,0x85fc3d52382cca75,0x2a932525485f2193,0x585f2775f02cc343,0x19219832b938685f,0x81fcc785f19219a9,0xf219323192275f32,0x93a0209209525885,0x9020d0303aa90209,0x328df7d04241901,0x85f485f19019985f,0x85f20b85f3a85f08,0x207190ac1f70720c,0x2403a03a02492493,0x82d85f0538d08d04,0x219e85f8043a043,0x5202020219320202,0x33b1ff85f33b1f2,0xa933930339319382,0x32025319c3d32193,0x3823027d85fa85f,0x9095f80190190e1d,0x219295f195f20201,0x302528232395f819,0x495f31938190992,0x5303393a3020923,0x6b70292492496b02,0x6703695f248d6707,0x60492601308958d0,0x960895f2606707db,0x73d2995f01506702,0x26a95f048d203012,0xdb62492623156231,0x26b95f0620106206,0xea1f49a90231526,0xb812f268d052558d,0x7d95f648d202ab0a,0x23927402068d995f,0xf95f0e95fa939020,0x5f08a96f0f39a939,0xf801a5f3a9b9390a,0xe95f1a0b9a9b92a5,0x1a5f31938190290,0x8395030503092303,0x290f95fda5009250,0x582580502a5f8010,0x52392392f65f3284,0x53a0395242393a12,0x239503a03a039252,0x2024250203a06905,0x402010428383219,0x2024082020482a9,0x830f1f0403242042,0x5f53520351032343,0x43a82039009573a,0x8200920405030202,0x81f1f03030943203,0x10181f1f52020482,0x9a920214257535,0x2404080303a5f204,0x4050214242780420,0x9020290505239242,0x1920190240a9201,0x9e90190192428458,0x4a5f5031210e910a,0xd010d2bb52421510,0x3131052315252010,0x20f18d301970933f,0x9501959690259251,0x3d3529588b091a55,0xf1f252f1f5148d5c,0x2022b69f2d8b0692,0xcc22f054585d3d85,0x53b5091a52020209,0xc22f51695f5f75f3,0xf6a5f58535583f9c,0x3195050518a5f7a5,0xba0f62f196a5f392,0x180d28df7d0ba06b,0xd9a5f06b06b03a5f,0x1907190197a5fd3,0x8d08d04a54a0092f,0x303c5050690558d3,0x808aa5fd22f01010,0x19093c02ba5f0839,0x5828251904584580,0x950310095b019019,0xf1f253f1f459a581,0xca5f52b250dc0dc3,0xcc31310525202190,0xf219da5f03a052b8,0x285f35195bc1fca5,0xbc1f515895f45805,0xaf1f539520219519,0x85995f369da52508,0x58758698585fc2f5,0x1030da208aa0f539,0x83a82825243a1280,0x101191823a252129,0x839505a02f081950,0xf5385f85809da520,0x4108698a02f51a95,0x50d3d442f5485f1,600]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := aC stop_W 58 [0x10389845214de037,0x74521030ed745bc2,0x1038984f5d210389,0x84d9210389745d92,0x377d745210377d89,0x45210b1d89745210,0x894b94521ab03898,0x218a038984652103,0x8984619210389845,0x5210389743952103,0x909852103897a739,0x215de03741921038,0x98452115d0389845,0x2108974495192108,0x49c5192138984495,0x29943b5192103899,0x3892984519210389,0x52104d0389845210,0x389845211c038984,0x7b270d03745213c0,0x7de7456de2103745,0x458de21037452103,0x2d03845270d034a7,0x452162d037452176,0x3e4d74521703e4d8,0x452170d703845210,0x7030986c46217038,0x452170340e86c421,0xd0374543d217038,0x49de52103745b527,0x5210376c2b521037,0x452170d039984ade,0xe103745270d03997,0x543d2103b98452bd,0x2d03845cde210374,0xd03dde8452170d6,0x8452103ede745217,0xd030984652170d03,0xc45218a038452170,4828568814454]
theorem stop_l_8_8 : af true stop_T 8 stop_d_8_8 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 872 [0x9239219219392192,0xa5f2392428219691,0x5f12039775f283a8,0xf852b05239239258,0x85239239685f2da5,0x5219d45f2192ea5f,0x93a229521923a192,0x1920503a2fa5f192,0xd45f19e81f245245,0x1f2192392192523a,0x5f5785f19519694f,0x691905194f1f51b9,0x3a050b5f19520219,0x190b5f023a078d2,0x25a33f5885f11b5f,0xba020d30ba0192f0,0xb2bbbc0310985f30,0x85f1205250bc039b,0x42f2420407990d0a,0x802b5fd3dab0ab7,0x792040795031202,0xb5f195aa0aa78d24,0xb85f07a078d05253,0xa0aa5b5f78d44b5f,0xf08207b5f6b5f50a,0x5f12020704039c85,0x69252457968d0d8,0x82020404278b5f5,0x32920390e85f3084,0x5f53923923942392,0x5bb252aa5fab5f9b,0x239239f85f229252,0xf5242520f0325f95,0x6950cb5fbb5f5b02,0xf9b5f31310850392,0x82b503919bb5fb33,0xf39a39a320190393,0x93852bcb5f88dab5,0x90eb5f2b88d098d1,0x8d0202ea5f082026,0x1397dd95f1313c98,0x5c93c9783f2b88d3,0xe1d5828b5f2b5f58,0x328250390095f308,0x2392392395f32819,0x3b0991a025805239,0x1c0310495f303b08,0x525801c039bb2bb,0x1493fa91060d1058,0x49101a9102029080,0x1010a9e9104910a9,0x5f9910101010a910,0x1010310103dc0ffb,0x391c5fdc0f0c5f53,72934527702129679,0x10303c8dd9b8da8d,0xc5f59310103c8dd9,0x8dd9101d909cc8d4,0x5c5f01031883f9cc,0x1310d91399d96c5f,0xb5d01c33f0e91313,0xc5f159a8d0c5f101,0x10101d33f0e90105,73964098982481173,0x2313134923010107,0x3051031d90303e3d,0x2908010a90160d08,0xb9031301011913c0,0xb907c5f30dce33f0,0xad90dc5b02903130,0x5f313d9310999a09,0x9a060d01010997c,0x431f010109a09901,0xe3d210d91019119,74549112507208593,0x60d9939991018498,0x3d93991313101399,0xda1310997c5f31d9,0x8da0518d91398291,0x1793f0e22f210910,72340771415632080,0x1717107209c5f101,0x1b8d0100d2f2149,0xf313030360d23102,0x1f01010ac5f308c5,0x39079079a8d0abf8,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := aC stop_W 56 [0x5210376c39521037,0x374521030ee74fde,0xd2103097451ee210,0x38421030950e7443,0x32ee74543d2162d0,0x43d21033ee845210,0xd03744ee52103745,0x455ee2103745211e,0x3b7d7456ee21037,0x4521033d34a84521,0xd399845217033d38,0x521033d384521033,0x384521033d309846,0x17ee0374560e2170,0xee74521038ee7452,0x5aee210374521039,0xbee845217070e384,0x2cee170384521703,0xd384521703dee845,0x1703c1d84521702e,0x8421703c1d098462,0x380e845218a03c1d,0xdeee210384519210,0x534d2103fee84534,0xca8451934d210384,0x1030fe74534d2103,0x8578d2103ca7452,0x7b21074495197b21,0x4519210384d84495,0x39bd745210384d7,0x7451fe21037457b1,0xb23c037452fe2103,0x37453fe21037457,0x21788d03845214fe,0xa745192188d03845,0x21034a85fe521034,0x5c5d21034a745c5d,0x4a74540d210365d8,1159792141]
theorem stop_l_8_9 : af true stop_T 8 stop_d_8_9 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 854 [0xaf33f0490b902130,0x130b907a09c5f30a,0xa018c5f0aa202902,0x981f4979710490a,0x797072707213079,0x1b8d0d0daa1f079,0x10cc1f074bc5f079,0x303e3d3e3d39323,0xd902905b0305031,0xe3d210109a09909a,0x3d95d93a9103930,0x1cc5f0a9c1d49103,0x591a2931c7989407,0x71cd98910992329,0x9bc5f891891d9891,0xa9397977970749d,0x5f150390390390a9,0x5f5707397025a90a,0xa9993908ec5f0dc,0x893899303010993,0x3103dc5f53893101,0x30990d5ffc5f3190,0x3099b93390380a9,0x6a06a06a0803ec5f,0x41030fc5f6a1d5f0,0x70707206ab93040,0xc1f0249249320719,0x40400d5f1042470d,0x7071702924924980,0x8898023398050108,0x9039703978039080,84828436898527491,0x269050539b947039,0x8080195010396909,0xf3393293d5f99305,0x39303050993801a5,0x5905359030359359,0x92303393291a5593,0xf510103995595030,0x92f04d5f58703dc5,0x60fc5f104d5f5902,0x92f01071410106b0,0x50e7d0500d5f1503,0x39303930492f0450,0x8029030309230303,0x9020229280292040,0x5010290295d5f52,0x12052952918592f1,0x290296d5f5290185,0x18692f503951290,0x2912150185120545,0x72f18b910918b918,0x93f1018092184180,0x3294012f2422934b,0x95092957d5f4294,0x4eb4292439294292,0x3929cac93f229429,0xa29ca2eb2012f229,0xf29f96d5f29ca29c,0x2293929b942928d5,0x9029143032924229,0x4804d93f297d5f42,0x10a2980829401429,0x29800ae93f029029,0x29080849791010a,0xf10418a11f010802,0x903b0403b4040c61,0x903b403b04140202,0xa906c06c20e9202,0x2f305a303e901024,0xe93203103015a1f2,0x20109d5f3040312,74345697348588691,0x901312149ad5f242,0xd0bd5f490420a94,0x492421083203a901,0x5f492020490110d0,807522509]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := aC stop_W 62 [0x1034a8456a1034a7,0x98d21030b74544d2,0x30b8451d21030b74,0xd21030b825d45210,0x64521060d0b74540,0x1ea030b84521060d,0xb7452ea030b7452,0x4521030b8456a103,0x84544d21030b86fe,0x30bc98452169030b,0x451921030b845210,0x170374521030bca8,0x745da1034a7498d2,0x1034a87fe521034a,0x4d521034a74c4d52,0x2d8451d2103c2d7c,0x3c2d825d452103c,0xc4d5210364540d21,0xdc9845216903c2d8,0x1d217038452103c2,0x997451d217037455,0x51d21038451d2103,0x74566d1034a74519,0x2103725d52103a8d,0x4521703a8d8458fe,0x4a825d51921034a8,0xd1034a7459fe2103,0x540d210390e74523,0x134a74503d2104a7,0x21034aa0e8459ad2,0x651940d21034a845,0x59ad21364503d210,0x39984540d2170384,0xd2103c974540d210,0xca7452103a0e7540,0xa17034a8540d2103,0xa845210a034a8456,0x34ac98452103e94,0x842b521034a84527,0x92103845d921034a,0x4aad5210374aad51,0x35d74519210335d8,0x95192104a8452103,68]
theorem stop_l_8_10 : af true stop_T 8 stop_d_8_10 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 850 [0x3490ba04905a05a0,0xf010134930101010,0xe920149190101dd5,0xd5fe9031ed5f3103,0xe5fe910fd5f503c,0xe5f02949036c1049,0x21d390302e5f4921,0xe5f493921d39f3d0,0x30309931d8d0f1d1,0x49019d8d074904a0,0x94303043f4902030,0x103143f2e5f49034,0x3103293393034930,0x1b9315139943134,0x2304d51015a10399,0x29039399b9313293,0xd3e8d34339313903,0x1b9015ea03e8df8,0x32f0902010792f1,89667462925459472,0x5f04a030f0491ba1,0x4910104904a0496e,0x407e5f1401034910,0x4049013498e5f32,0x307a09e5f4947e5f,0xe5f313491dd5f010,0x6e5f0309031fd5f7,0x49ae5f0943ed5f1,0x43fb9e91f03f22f1,0x4db98914db907a02,0x943134310309891,0x10139901b9310913,0x199b931399309dc9,89672938815492329,0x50101011901919d1,0x5e9549de5f5343f,0x503910101010515,0xee5fe90108491191,0x1099b91009201010,0x312031099101010,0x312010131340303,0xe9fe5f3231010101,0x1010491019101013,0x5fe923910e90ee5f,0xf1e9232321ae5f0e,0xe901010e910e90f5,0x131010101010e910,0x10f5f3443f030439,0x2f5f1f5fe9391040,0x2e939b93924d39b9,0xb9a9103f5fa920e9,0x3193f5f3291f5fe9,0x315a14315a4f5f31,0x5f5f36e5f130951,0x19103292f5f09431,0x39e96f5f110d1013,0x5e925209e92323e9,0x7b70915a51909019,0x9016909e969009b9,0x24110d1b97b1051b,0x5a01010109139121,0x32903593139919d0,0x5f994d913131032a,0x313103143103297f,0x1310329231313131,0x31310103995a1313,0x249a101032913199,0x123929013298f5f3,0xdc9104d51029d105,0x2303296f5f139109,0xe93e9af5f3543f31,0xe903930130131213,0x2920101391011910,0x939d3892f4390103,0x493043892f34934,0xf343010498940104,0x309235093439daf5,0x292cacf5f4343439,14110637747]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := aC stop_W 75 [0x34a29844952104a7,0xfa5191034a845210,0x3afe74fa51034a74,0x745bfe2103745210,0x103dfe7452103cfe,0xe7452103efe7452,0x213c034a8452103b,0x61d84523c034a745,0xd10a038452f0d173,0x52f0d103e98452f0,0x70384521703ffe84,0x2f0d170384524ed1,0x3842f0d170309846,0xd1038452f0d1690,0x2703a361d845192f,0x3845c7d21703845,0xa0361d8452175ed,0x45210361de984521,0x1d098462170361d8,0x21775d0384217036,0x703845da21703845,0x5210a0399842b521,0x3998452103e99984,0x270399c984526970,0x9984217030999845,0x5270399845270a03,0x98452703998c87c4,0x309997452703e99,0xb84521703bad8427,0x170a039456a17030,0x456a210a038456a2,0x38c97c456a21038,0x6a21038c8456a217,0x39456a2103e9845,0x1703c99456a21697,0x456a1703098456a2,0x21703946a1703097,0x16d217038456a16d,0x8456a21703cad945,0x170394521703000f,0xa21703ca945196a2,0x98456a2169038456,0xa103097456a2103c,0x8456a16d21038456,0x21038456a2103cad,0x56a2103ca845196a,0xd745217060d0b84,0x17100f0384521706,0x384527ea030b8452,0x527ea03745217ea0,0xf8451d217030b84,0xd217038452170320,17732]
theorem stop_l_8_11 : af true stop_T 8 stop_d_8_11 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1339 [0xebf8d32923932393,0x2df5fde5febf93f9,0x9232323424ef5fac,0xfcaac2329329322,0x32940a232329249,0x99b919a131313291,0xf3992f4340403131,0x143992f349349cf5,90358501252022336,0x1010e91049101049,0x910e910b91019e90,76157692518400260,0x494104049010e91,0x3b1099304109901,0xc03130990408901,0x19991918d319030,0x93536f1f23230595,0x5f369176d3692023,0x319303360f2369ff,0x91593593592029c8,0xa0006f59d9345935,0x9703492303236c71,0x106f31a309236036,0x2823431d2f329329,0x7206f51053432520,0x59060596b643f0e9,0x9019071206f0ff5f,0x10006f6906906906,0x8032132432320150,0x80403032360f3282,0x319018d319993020,0x930d05011d303099,0xf6730d0702924924,0x6f06703406f2306,0xc83ec1f013190895,0xf353234520351039,0xd381930399575606,0x929943d951306fc3,0x52031930399e50f9,0x5203132f395706f3,0xf51406ff75f3091a,0x60a92f05806f3132,0x606f1906f28df7d0,0xf706fa06f06b06b0,0x9019519019019806,0xf038d08d69b92f01,0x30505069055a506,0x3011d0190349d23,0x2d4a70fc1f030319,0xd4a104a703c06f10,0x3293135a01308959,0x39a312910329e06f,0x9573105893fc3294,0x29f06f09102d3132,0xf30913ba0d093103,0x101030943d931c06,0x9d93169d0959309,0xc350912d50570503,0x922d53c97030399f,0x32dc9331d3c959d1,0xd61f074a510d61f1,0x32d4a5069d1a0d70,0x931d516f0929d93,0x53593150912d5703,0xd570399fc3570559,0x3093b35c9599122,0x61f075a050953097,0x1905a0291a0570d,0x10190890616f3019,0x30d024924930d03,0x35a360816f2716f6,0x5a039919d519079d,0x31b16f89da16f595,0xfc16f1d1f12a5591,0x6d32acf3f0606d16,0x12af16fe16f716f7,0x2a026f52a5131359,0xf1492592ba0f3131,0x101623231df3f743,0x59126f1591015a15,0xf226f2a15901015a,0x160189d155913326,0x3f89d526f426f12a,0x6c02f15123231ef,0x2f2a59cb1cb0593a,0x5816f593cbff3fc0,0x145914626f59cb59,0x35913012a59d9159,0x326f02a012a01510,0x5a01726f3135913,0x590570e01f5a79d3,0xf65a55a50e01f55a,0x1f55a089926f826,0x6f026f55a060669e,0xfa26f05726f65662,0x26f5912a3460fb26,0x6f32d1f012a1015c,0x4126f312a32d1fd2,0xa1512a35e26f3193,0x1a26f59101f26f2,0x595035930323291a,0x1592a23460f036f0,0x91d9589105b16f59,0x9152a01226f592a5,0xf016912f14915155,0x2a1012a123231004,0x2a101601172f1510,0x29229526f426f101,0x123231104f172f12,0x5a0495ad8d099d13,0x36f49a9d099d5950,0x7a0536f2a30436f3,0x6f01040104901010,0x36f3d1f010104963,0xf16f12a2030836f7,0x103904040104a9d0,90089654110326800,0x1b91010272f12009,0x36f0936f32329990,0x50f60521d030993a,0x1a050f09923050fd,0x521d030303930393,0xc36f31ab36f3f3d,0x303521d3f3d50f3d,0x30306c30306c3492,0xf1d936f996036970,0x993d36f79d03193,0x8d734a7079905703,0xd7197f1d734a731d,0xf3e9a36f99754a79,0x10109931919d0d36,0xf36f32329e36f99,0xcb3a12f360509931,0x5cb35046f345cb1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := aC stop_W 74 [0x30b845210a030b8,0x521030b8c87c4521,0xa08452103e90b84,0x4526b17074526b17,0x3298452300f17038,0x52170329845270a0,0x70a0394527032974,0x72d2170384572d21,0x5c842170a035c845,0x4217035c74521703,0xa03852170a03e98,0x7c5210a0377c5217,0xa03945b5270a038,0x462170a038465217,0x6b10642170a03098,0x384572d21037452,0x46210a037465210a,0x309745210a03098,0x521703400f84210a,0x70387c45b5270384,0x2104d70387c52169,0x30987c4621703845,0x1703500f87c42170,0x387c519217038452,0x1c703845217600f0,0x384521c70374521,0xd9217038458ed217,0xe98c84d921703745,0x52103e98c7521703,0x38c945b527038c8,0x46217038c8465217,0xf038421703098c8,0x5213c70384521770,0x3845d4d21703e994,0x2703e9845d4d2170,0x852169703e9845b5,0x703e98521703e9c9,0x8421703e90984621,0x3e9ca851921703e9,0x745d4d2103752170,0x2103e9852103e9c9,0x9098462103e97465,0x2103e9097452103e,0x331d752103e9ca74,0x384520331d645270,0xd217038452abd170,0x394bbd2170374566,0x1697038465216970,0x42169703098462]
theorem stop_l_8_12 : af true stop_T 8 stop_d_8_12 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1524 [0x52a312a329b36f99,0x39949146f9943d9,0x313ba0f3232a152a,0x399015a31513134,0x1389d993204d55a1,0x3c36f1a3231046f3,0x5103c92f5593850f,0x6f329246f3269cb3,0xc16f99446f5b9d34,0x5646f99534546f54,0x4fd50f3233932339,0xf06f516f369b9d91,0x6fa16f232923740f,0x1a4329b9d146f3d1,0x6f3746f293299943,0x1a51a991a9932951,0xb9d946f846f51a29,0xb3232f2351aa46f5,0x936901930d930308,0x246f995343290306,0x46f542db46f34e1f,0xf4e46f54e16fc9dc,0x3291032923295f46,0x93b939a31f16f329,0x99e9dd9d32932932,0x342d256f34303293,0x86d3fc3356f50329,0x32942db16f36942d,0xf9dc954c9d456f34,0xf1f346f5732f0ad5,0x756f12a313b46f1d,0x12a02a0df1f12a54,0x2a5856f010103414,0xd446f991451952a1,0x312ad31c46f3991a,0xd51d911912981ad4,0x19112d51b951691a,0xd9992ad112d81ad1,0x5932ad5c9d3d9399,0xf31456f323995593,0x91a3559459359a56,0x14f3091f546f9939,0x756f39ae46f3691c,0x1591c56fd9b56f31,0x96929746f09d9559,0x56f295d56f091012,0x591c9252d846f35e,0x946f646f3add9509,0xf706fff5f4ad0606,0xf9dd9df46f12ad14,0x145915912a095910,0x154515a066ff56f5,0x941da46f541d52a5,0xd5856f2a0ade9d6,0x5f2923945026f2aa,0xf439f06f29740f7f,0x40404939266f166,0x3ad166f094040402,0x3d3d094ad43d4604,0x10912a4140a5ad09,0xd3d909451d541313,0xd403d14ad43ad43a,0x4140a46ad094ad53,0x41d62d51d410912a,0x266f424531312a69,0xd15a94040a6941d,0x512a6941d451d54a,0x441d441d51d47ad1,0x8081a040a413d169,0x380802d2f2303080,0x915866f598515590,0x913134313d939955,0xf843f1e913151039,0x4591591590161324,0x2515151515159151,0x3492510101010145,0x2359359359231310,0x5d95595456f345d9,0x90803083d2f23030,0x3d9399038030301,0x1a313119318ad313,0x91091a092991a309,0x6d3393393943fd90,0xd91226f303d9691a,0x9ad091030131a66f,0x1011a49249d9aad5,0x891d66f010101010,0x426f5296929172d0,0xfc529bad5d929d92,0x2951cad51022d529,0x922d3691b6d32323,0xd9104d526f326f32,0xf1356f29176fd929,0x6f3d972d5376f276,0x91a176f5a66f34a5,0x6f476fd955935939,0x6f3991a3bad8adc5,0x991a993991a35157,0x591691724f355951,0x6f129169d92f5591,0x15776f151515c967,0x5c9591876fcad094,0xf9ad12a1601372f1,0x1824f372fa76f976,0xd55a1b76f51591c9,0x66faad1469e92f72,0x23030515151515ad,0x3039c8309c04d2f,0x9031010399030303,0x3182d89359031895,0x2f4959576f431591,72973769803346097,0x1800951305d76f01,0x99909e76f5950910,0x9313593d9343993d,0x176f5343d9352ad5,0xf59359135939931a,0x6fcb59606151ff76,0xf59dad151f2a59d7,0x591cb09cba24f806,0x9515455955915914,0xd51082d1560592d5,0xcb69d5ead006f592,0x35d2ff76f545626f,0x3435935951937339,0x3d95595c9d35d934,0x96959511aa66f354,0x4010404955955910,0xadd94d9b92934040,0x93991a3b91b91a3b,0x24f31a59991991a9,0x6f5913b6a5f5931d,0x93a009286f186f08,0xd90941ba409a9405,0x7a5f09dad4e24f09,0x409434d54386f593,0xd151f47b4894d909,0x9dadf24f4b83f1da,0x34d086f4594586f0,0x786f592d4051686f,0x54013a0449245313,0xead355f592d54a54,0x5434d5186f469d15,0xf15ead886f592d42,0xead92d45c34d4986,0x9b9d95286f4c83f1,0x1a09b91b91a48add,0x91091a11a109809,0xd5091591691134f8,0x6f531d7071901931,0x1901901931d559a8,0x6fe56f5197075190,0xd57050e76f776f86,0x86f31d7071901931,0x190e86fd86fc86fb,0x60f238907070190,0x1031e1d30d931303,0x704301a029249249,0x3b10819980101014,0x509103102a410141,0x142a1c6d016332f1,0xf51012a145910940,0x1515151515151f86,1396218070341]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := aC stop_W 68 [0x1703845217c0e038,0x4f5d2170374523d2,0x3c9846521703c99,0x52170309c9946217,0x3ba842170309c984,0x4521703cc8452170,0x9217038461703097,0x384621703ca8461,0x3952170374395217,0x1703ba85217037a7,0xcc74621703cc8462,0x4639217038421703,0x17037a8639217037,0xc0386217037a7462,0x52170353d845217a,0x309845f1d2170384,0x4217030984192170,0xcb842170309ca8fc,0x7ac0309842170309,0x742170309a0d8421,0xa0309842d2d70309,0x8427ea030974217e,0x30984217030953d,0x70309b8d812d4217,0x84f1d21703098421,0xe0e0384521703d0e,0x84521e0e03745217,0x3f0e74521703f0e,0x8452115d70384521,0x1e03845cbd21703,0x52800f1703845217,0x3845217900f0384,0x11e170384521708d,0x744951921708452,0x9c52170384495217,0x329843b519270384,0x5192170394519270,0x1e84fa52170384fa,0x1703dad845217032,0xbd8452103dad7452,0x1731e03845217039,0x384526d217038452,0x1e170384521785d0,0x3845241e10374524,0x103e1d84595d2170,283026]
theorem stop_l_8_13 : af true stop_T 8 stop_d_8_13 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1468 [0x3080393a43f23030,0x1011a49249038030,0x891096f010101010,0x992991a303172d0,0x10103030303d9891,0x14c9d9196f893bd9,0xdc9591296f01cad0,0xa1891601572f13a2,0x72f596f496f18912,0x9086f1591c91d6d5,0x1704057696fa2d1c,0xd32d186f199d3150,0x842f72d01796f7a2,0x6f14515c82d16901,0x842fa2d896f15a09,0x286ff76f726f132d,0x301901906b0291a0,0x2496b0310890616f,0x386f25ad606b0249,0xade918918930e960,0xf89fad1534f0590f,0x1f1996f5189019a5,0x75a57580d0bd0e6,0x89060669e61f55a7,0xd658934d51d5996f,0xc96fb96f4d1f89a2,0xa0606eae6d06a06a,0x45925941795942ae,0xde96fd9dd96fba2a,0x42fd9189175ea1f9,0x899ad12a1ba16019,0x15159171f6d942f1,0x2d0a6f352d1bd189,0x3793431793431035,0xeae26f3193894379,0x30aa31a6f52d1bd5,0x6f3437a7073030aa,0xa6f37a89ea43792a,0x44dd91bd5ea4a6f3,0x54d891010780808,0x6b5a6f6ba6590606,0xf0934f60606180d0,0x160e96586f6ad6a6,0x89fad1a34f0606e9,0x7a6f1996f8916a6f,0x4f1a06f59fade989,0x9a6f8a6f52d189b3,0x2a76060606ea044f,0x4b76f594f56f1594,0xca6fba6faa6fba2a,0xea696ff86f7ada6f,0x6f52d064d1891ea5,0x606ea144f60606fa,0x94b76f594f56f707,0x6f1b6f0b6f67a6f8,0x4d89ea7a893b6f2b,0x12a17b59160144d6,0x6f17161244f44d89,0x9189686f15962d06,0x59160144d1064d18,0x4d89162d066f4b6f,0x54d344f6060644d6,0x90298954d0189107,0x1301905a30694926,0x786f2697015e7d0,0x902905b6f1a0bd06,0x309230f36f319311,0x35a3177f1f306050,0xf5ea515455a75354,0x5069fd1f6b6f5fd1,0xa5154579545a9dea,0x5ea2bd500ad5e9d4,0x55a18b6f51050501,0xbdaad1454a69f92f,0x672f15151515153,0x59b2501045082d15,0x701669600bd67570,0xa0ab6fa42f886f69,0x58dbb6f64a020d54,0x6080d67db6fcb6f5,0x7a81f717a81f5050,0xd74a174a15826f70,0x6f7ad761051567f1,0x7f1d74a7896f6598,0x6fb42f075926f75a,0xbdfb6f64a014a0eb,0x5751571745056452,0xa2f010c6f55a51,0x3bd1c6f14a1454a,0x1577f1f571545105,0x8081a072c6f1545,0x803949249803108,0x310312a039960801,0x54994294243032a5,0x41404030193041a0,0x59803291a294103,0xcb059081a599bd91,0x4042941a4cb59d91,0xa19b808d94894019,0x3994594081a09b41,0x5492513131310d9,0x23035051051d9069,0x14c6f303c6f31349,0x1310313592303130,0x91315c6f51039915,0x5c6f518910893139,72454539363816211,0x3393432736f31051,0xc6f3433932923292,0x6f574d8c6f57c6f6,0x393d80f529574db9,0x974d154f32339323,0x6f036f23f93d50f6,0xab2d32974df8d383,0x9293293431a43291,0x96ff95329329329f,0x39c6f1a74d6b6f5c,0x361d231a5291a51a,0x930d969030303930,0x296c6f3293036931,0xd96f5ac6f1431293,0x29329535fc35b43f,0x329343fc7c6f3fc3,0x2de96f542dbc6f34,0x47943c43f8c6f54,0x8915bc6fac6f4791,0xea01a02924924975,72919835097449232,0x8081a0ea189032bd,0x5805d43f25805080,0x1059803291a50580,0x9559510105905595,0x189801956d2f1a2,0x8d9891013b808d91,0x8918b6f89103b80,0x1249255a01010701,0x6909269080189510,0x2090108080801908,0xbd01010101011a09,0x270f23030d9054d3,0x3030393830339303,0x3103135930303030,0x9108891212985151,0x7070292492498918,0xa050891703424170,0x2920390802910135,8631910528]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := aC stop_W 63 [0x3e1d745213e1d097,0x13e1d81d771d4521,0xa74519213e1d7452,0x210309845213e1dc,0x68d5210309845b19,0x3745192103f7d84,0x951921084a00f521,0xd845b495210745b4,0x3c3d745192103c3,0x3740bd5210374521,0x175d0384b00f5210,0x21c00f0399842b52,0x3845216975d03845,0xa2103845192175d0,0x2b5da21038c8d45d,0x9945da2169039994,0x6903845da210399c,0x5da2103c9845da21,0x103845da10381d74,0xda2103ca84519da2,0x1e745d00f2103745,0x1690399842103095,0x45211c03998c8d52,0x998c8d4210309998,0x210997450d2b5210,0x45210329998450d5,0x9c982b5216903998,0x103099982b521039,0xc97450d5210642b2,0x462b210372b52103,0x309742b52103098,0x4e00f52103742b21,0x5c9974521035c998,0x4621690399842103,0x9984521690309999,0x2103998421690309,0x984d9210399745d9,0x999c9946210399c,0x1030999c98452103,0xa841921030999842,0xf997421030999c,76369948288618559,0x998452115d039984,0x1921038452108d03,0x4951921099840bd5,4]
theorem stop_l_8_14 : af true stop_T 8 stop_d_8_14 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1103 [0xf04a20e97204a720,0x802912012012cc6,0x202ec6fdc6f29208,0x28927272cc6f890,0x6f01070720128912,0x1cc6f0d0d0c12ffc,0x1707011d6f0d6f70,0x504010412141410,0x2941390410101029,0x18910103d6f2d6f,0x3c1b091084040101,0x2922939293aa5f09,0xf09aceb09509dc6f,0x29091b2d6f292fc6,0x39293c1b294d6f09,0x9f9293cec6f29229,0x3d6f292ebaceb1b2,0x2294293c29fbf9ac,0x4d6f091022930329,0x929ba5f09800929,0x8290909a0d6f0910,0x9298029891012980,0x1f09a711d6f8918,0x1b904849891898f,0x2f249d349d232303,0x39a343dc80dc037d,0x3030943203820090,0x803282cc28432320,0x3803019303249d32,0x710105d1f3023019,0xd6feb1f017171071,0xf4bd02d10306d6f5,93738900766783702,0x6f1302d10710714d,0xf70704bd1091038d,0xf1c99d6f1359dad6,0x31654f8d2f0165b1,0x2d101710171232,0x171016010e1f1091,0x1fcd6fbd6f101710,0x959d123231754f0e,0x497039dd6f0491c,0xfd6fed6ffb1f0201,0x789704bd02d1030,0xe1f0101039074071,0x7101e1f017070101,0x4074704074901710,0x9a309106d1f045c0,0x9343091313094313,0x101010131313091d,0x945d6f310432f014,0xe6f09353f9340920,0x92f929091b31beb0,0x2926d6fe06ff939f,0xb3435bf9950f095b,0x29f9293293095b31,0xe6f1e6f3293293f9,0x95b095b093e6ff92,0x329314bd3fc32910,0x329c2dc932939a10,0x31e6f0918d6f3030,0xa5e6f09329303017,0x9d6f3293c9732909,0xe6fc93292e6f3291,0xd010101050b0d06,0x2d1a0d03e6f0e6fb,0xf2923906e6f5e6fc,0x9b93929f9e06f8f5,0x9a0329397e6ff923,0x39b929b99ac91414,0x3ca5fc931c54f329,0xe6f9e6f8e6fc9129,0xe43ff61f4f61fb9a,0x8910a40404d54f01,0x710b0d894898e6f4,0xd7e6f4b0d49a5170,0x899e6f40a25050b0,0x747489710b0d0504,0x401f43fb0d4b0d4,0xd0404049ae6f40a4,0x8091580929129014,0x309129112d580910,0x9409401f91f112d,0xd9d2f01094091091,0x4101091091009117,0x14010951a0d71041,0x9171045e6f154a0d,0x9291ad2f016d02f0,0x299a1c9bd6f26923,0x52909da5fc930303,0xe6fc91010152922d,0x32922d32323299ab,0x299a109dcd6fad6f,0x9de6fce6f31164f3,0x19a0fe6f10ee6f12,0x101601c42fc90ac9,0x1c91c91c910f6fc9,0x91c9127dc42f8e6f,0xf1be6f01707050ac,75086550084540902,0x17101601d42f0171,0x2f1c9ae6f6e6f32d,0x7142010507d1f1d4,0x2f6f1f6f7d1f010,0x1d6f7170c2d1a0d,0x32f10151010032f,0x40405b19b01e910,0x99134310994049a4,0x6f1320b910991310,0x91313f6f01099dd,0x91891309f01f4f6f,0x3534f6f092ed6f30,0x29091b1f6f091beb,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := aC stop_W 63 [0x61e0384495210997,0x592d103097451921,0x3871d4592d10374,0xf21037451992d21,0x8465241d10384511,0x3ca745241d10309,0x52103bab985241d1,0x3b9846192103b984,0x952103b974395210,0x3b9852103b97a73,0x452ea03b974521ac,0x3b98452103b953d8,0x103b909845f1d210,0x42103b909cb84192,0x3b98452210f1037,0x519210b9845cbd21,0xb984495210b97449,0x203b929849c52103,0x9945203b92974519,0x3b984fa5192103b,0x4521c03b974fa521,0x3b98452185d03b98,0x1e1690384595d210,0x5216903310f84527,0x2103745271e10374,0x52103510f745410f,0x1037452103610f74,0x6521035c845710f2,0x3ba94521035c0984,0x16903ba846521690,0xd84652100d038452,0x10302d7465210302,0x846521698a039452,0x9030984521698a03,0x6395216903846516,0x3099652169037a8,0x169ac038452169ac,0x99452810f1037452,0xea038452169ea030,0xd465103098452169,0x1037465bc21038b0,0xd63952103846bc2,0x1038b0d39521037b,0x1bd521037461bd52,4]
theorem stop_l_8_15 : af true stop_T 8 stop_d_8_15 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1205 [0xf9d80ff9339f92f9,0xbf9fb095b292fd6f,0x93293095b31b3435,0xf93293293f929f92,0x92095b095b092f6f,0x9028039040292802,0xa04910930f010496,0xf29101918495bd04,0x15bd010107f6f6f6,0x101391404010171d,0x3c64f41094048490,0x51414101418f6f09,0x39f6f529da514094,0x541414121454141,0x180912841772f145,0x6049260101db6010,0x16da08f6f26060db,0xf6f06060510af6f6,0x91417916a01ef1fb,0x9137def1fcf6f418,0x218915df6f1bf6f8,0x27a4179515130109,0xc0fef6f5da547a79,0xf6f5151515190192,0x7aaa607a2c0f51f,0xf4007f7a897a541,0xa07a060506107f2c,0x18491da171d207f7,0x6016492608891889,0x60299f6f269706c,0xa7074a0690601506,0x290791075157174,0x407f610290307fda,0x7f5709210500925,0xda54571729da5415,0x95bd169fb2515169,0x8b6f515151541457,0x48109b2170da0451,0x104921048da0e941,0x6950108da0545014,0x25429392926f6f29,0x607f529694539509,0xb1fcf6f5ac707f53,0x2922952952952958,0x9d80f2927f6f2939,0x94293929b2d29da2,0xfda69ac674f6929b,0x5f9529f9295acbd2,0x529529ac807fdaac,0x1690398061d28529,0x80806902988b690,0x607f529454291098,0x3fdf6f51907f6929,0x7fb07f8a07f29505,0x29529e07fd07f1c0,0x6918774f129429fc,0x794047940515c951,0x15907f1153f707f4,0x9141010141049215,0x8da171d10106da02,0x28108253f10918d9,0x230398083980270f,0x10808080da029803,0x170291017070492,0x510143122923131,0x1031309143103091,0x8b08b2020293130,0x40b81f14908b0101,0x9184980849404020,73342927502377220,0x9416a01092139101,0x951f07f0981184f0,0x16909da542a51b90,0x1514a91016949215,0x384f35017f141015,0x7f217f6bd06ad092,0x12417f3212421231,0x7f05ad209273d23,0x600949517f09626f,0x412a0a6bd09357d4,0x1d094547a313092a,0x584f09014016a018,0x7f091091217f0981,0x391489018c91f171,0x302a4101418c91f8,0x3130314399130910,0x56009157bd310314,0xf09609509051d579,0x17f093a84f460917,0xf094040090094793,0x454131341f86f717,0x391b84f010941091,0x81d09062d0912392,0xbd70703509109101,0x1321242520690147,0x7bd6266906921912,0x31017a9187212982,0x143996507ad41415,0x214a151031431303,0x97959796353f6096,0xe9209209796084d5,0x79194f2292292592,0x7959232326260606,0xe928bd79597984d5,0x79294f6262e92592,0x7f84d79ba7962626,0x9465964e0fd17fc1,0x7994d6c920c17f5,0x23264e0fb94e0f03,0x9308bd797a079aa3,0x96262e920920979b,0x9294d79679067965,0x23262e922932592e,0x994d79ba21932193,1944]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := aC stop_W 59 [0xf2103745210381e7,0x45bc210309845910,0x991e74bc2103097,0x10f5bc2103842103,0x845bc2103b10f84a,0x21037457d5bc2103,0x5bc210381e8457d5,0x309745c10f210374,0x5210355d74523d10,0xaed74f5d21030974,0xad5d921038452103,0x3845d921038ad84f,0x210329845d9210a0,0x4e0d5d92103845d9,0x355d84e0d521037,0x465d92103845d921,0x210309846d921037,0x384d9210309745d9,0x2c521037462c5210,0xc98465218a03c994,0x10309c9845218a03,0x9763952103c98465,0x2103bed73952103c,0x9452103090bc9945,0x3c984521ea0309c9,0x65210b1d74521ea0,0x8d3745210b1d0974,0x521d8d309746521d,0x21037465a1e10374,0x4521032bd745d10f,0xe10f74b1e2103097,0xf10f1ab038452103,0x84521ab034ad8452,0x210374567d21ab03,0x521ab032bd84567d,0xab03746521ab0384,0x74521ab030984621,0x1b3d038421ab0309,0xb84521b3d0374652,0x34b098452103ba4,18001]
theorem stop_l_8_16 : af true stop_T 8 stop_d_8_16 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1118 [0x90497904a0290390,0x25794a727e92e927,0x9254925795316929,0x984d57905024a69e,0xe927984d616e9257,0x17f794a796962e92,0x9102e90207405a0f,0x1923923392352193,0x94f2292292492492,0x3795923230606796,0xbd795979f17f5790,0x3393798940ba0498,0x9790303492379329,0x79027f0497974a74,73350138954182729,0x7077972d049790b9,0x49790105c0ba1f0,0x39201196f0497971,0xe6f69127f0692392,0x2392227f1239212c,0x5292de6f598d0539,0xd51327f529692939,0xf51427f5294529ba,0xd627f16923929527,0x5f98d127f3299a29,0x9356f52945ea5f66,0x7f927f9bd727f152,0x2292292492499aa2,0x260679994f453f79,0xf727f1427f239239,0x7929db27fee6f276,0xdd27f79c27f57905,0x8940104376f049ab,0x795f27f169292579,0xf59bd06957924925,0xa94f290f79050fe6,0x92392c926a060679,0x1c9037f1cadc9423,0xfabd79c979a4d579,0x26a79b94f216a290,0x14527f12c926a26a,0x9337f237f10a927f,0xbd437fa4d79109dc,0x69bbd795537f169b,0xd579050be6f150a0,0xf104d6925bbd79a4,0x9bbda4d79737f637,0xaa27f1457969216,0x9f94fc90fc27f791,0x9496f2c926a06067,0x79c9797a837fc94c,0xd79c96c979937fc9,0x790a4f216ac90fb4,0x96f126a26a2c926a,0xb37f10f6fc9596f2,0xf797a791b9c37f14,0x37f0407989b4d937,0x39913c961837f012,0xf037f38914318931,0xf07031b931399337,0xa4dc979c95606532,0x532f7926937fc979,0x6cbdc97965c9a2d,0x796437fc97907946,0xd37fcbdb4dc979c9,0x6f2323792a4fe37f,0x9c979c913131c969,0xc9794aa79079cbd7,0xb939b9cbdb9abd79,0x1313131313232323,0x1f27971b97229779,0x157070779796f7ca,0x73f37f199d532f2,0x96f6131637f70402,0x27f1431b9313998,0x1399737f537f3717,0xe922909e92131b93,0x6a2092624d4a4f62,0x4c4dc4d24dba26a2,0x439247f2b9147f42,0xd4a1962195e92295,0x62e92e92424c4d24,0x90454c4d24d4a262,0xb94040ba020290e,0x20e97204a720e2d2,0x40ba0ba0490404a0,0x4a049101910e9040,0xe97010401049410,0x104a0490404a0414,0x9505190904010497,0x6909690911909021,0x5785f19519091a09,0x519632f5191347f,0x5447f19520219519,0x9197b1b4f0090609,0x655904057b1547f5,0x909b9091ba647f09,0xa50439040ba0494d,0xa2f540954a269291,0xf56157b150501691,0x7b4b4f0090609747,0x2847f59190b5f096,0x9d4d57b5904050a9,0xf096071f4d909b90,0xbba4167b5b4f6447,0x4d4d7bba414747f7,0x9dbd4b47f1b9a47f,0x169dbd57b54a14a6,0xd4d5614a5a925050,0xd4d64a14a69dbd51,0xb4a51669dbd454ba,0x6ba6091454647f7,0xc47f09609600917b,0x909009196251fe4d,0x7bba411b5f096061,0x7bba439e4d1e47f4,0xebd2621f47f60414,0xf6126847f062db62,0x6057526262312057,0xea1f650549c4d091,647815532633]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := aC stop_W 61 [0x4b7a8639521034b8,0x52103020f7652103,0xc384521ac034b84,0x521120f038465210,0x1b845218a03ba846,0x92103ba8452103ba,0xa743952103ba8461,0x103ba7a73952103b,0x3ba8452100c3752,0x218a00d039451921,0x465218a033bd9465,0x8a038465210318d8,0x395218a038461921,0x37a8395218a0374,0x5218a037a745218a,0xf8452220f18a038,0xd03845218a0332,0xd45218a03845218a,0xd845218a033bd80f,0x18a03845218a0318,0x45218a03ca845192,0x31b84652f9d1038,0x39521031b8461921,0x1b7a739521031b74,0x974651ac03752103,0x9519210846191030,0x1039464952107464,0x92103299463b5192,0x746521032984651,0xc192103846491921,0x98463b1921038469,0x2103297461921032,0xc03861921037a746,0x3952103ca7465211,0x395210846213c037,0x394a96521074a96,0x1032a94a1d639521,0x46521032a8463952,0x95210739521037a7,0x63952100d038a963,0x32a8a1d639521038,104419856]
theorem stop_l_8_17 : af true stop_T 8 stop_d_8_17 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1604 [0x406aa40449147f09,0xf094040a47f09047,0x47f0941454646c47,0x17101b1d6101492,0x16e4d09101b47f09,0xe971474a72729526,0x70f2624547174147,96816539164464677,0x2092626219652669,0x190370209960209,0xa6f06fb4f0424db6,0xf0017f357f257f65,0x20657f20557f3457,0x60602406246a706,0x10257f6ba01930ba,0x26bd0bc026249603,0xb6049260101db606,0x616060757f26060d,0x600c4f606101357f,0xd040457f12857f0,0xc4f0ab8d1f26a799,0x2857f957f6ad0ab1,0x24079206a7903120,0xa57f66bdaa0aaebd,0x7f07a0ebd062317f,0xaab57febdaa0aa55,0x120d57f6c57f0aa0,0x9922930b1d2657f0,0x2099299f22fa9229,0x43193a0193e57fa9,0xaf6f60616f3a9432,0x12023a9057f417f3,0xab8d1f20ab07903,0xbf6f0f57f65ad0ab,0x12ac9249067f0202,0xf0094167f309612a,0x60913c961837f237,0x4609ba41ba41ba40,0x367f4a1f267f0945,0xaea0ea2c4f06a06a,0xf467f2a042417942,0xea189767f667f567,0xf3590ffbd1891789,0x793431ea3590f967,0x3ba3043793793431,0xb67f590f89eaa67f,0x89ea73060aa30aa3,0x3890ea437994d343,0x10cd89ead67fc67f,0xe67f1ba1431ba130,0x160390390cd89189,0x267f1681d167f10,0x16010cd10fbd1891,0xf67f81d167f1e4d6,0x3960cdfbd89077f,0x389590154d760396,0x930301930bc30362,0xc309930257f61939,0x99960f177f99030b,0xf312a312aa67f323,0x31313623092a4277,0x439959131431277f,0x337f037f389e67f1,0x32a2f31377f31399,0x77f3431cb3635962,0x4a1f477f34a1f363,0xa303189179343203,0xf1f301ea10577f3b,0x7f1ba1431ba13018,0x710390398f1f8967,0x7f0933c4f4109101,0x9214514141014175,0x7f1891417916a010,0x57f8914c4fe42f77,0x918917977f877f18,0x1791314130109218,0x77fda0f47a7927a4,0x1901915c4fb77fa,0x89d77fc77f101016,0xd7aaa607ada0f891,0xda0f4b4d7a897a71,0x606071d6c4f6e77f,0xd89f77f7a07a71d0,0x1889189184912171,0xd020262490891889,0xf51f1cd0627bd0b,0x575797570790d1cd,0x69069069f4df51f7,0xd15d05d51d479040,0x9d4f897947948925,0x9232320926a26a24,0xf6fb96f687f587f0,0x9094f4d54293293c,0x26a3390940940924,0x2f96af9caad4f26a,0xff909209c96ff9ca,0xd2f9caf942429477,0xf92ca22cdf94f92c,0x31d96f4e9587f439,0x3203401791c905d1,0xf4c0d687f2907901,0xa4115d293df6fe96,0x927fc9104606c0d9,0xfc0d0207929c9179,0x932b5fc935d0abd4,0x93c91f9dd9df57fc,0xdc90a429c91577fc,0xa1c910a414c90a25,0x6a24cd4f26a26a39,0x7f09209787f42092,0x9422cdf4d4777f36,0xab2439887f42cd0,0xa87f987f404dd4f,0x4f41210942402401,0x405d467f14016aed,0x6ac0d141079410a1,0x87f4c0d4790146a0,0x35d987f4fd4fc0d7,0x4115d877f667f414,0xc87f35dc0d9ab87f,0x79e87fc910a4d87f,0xae83f135dc0d414,0x414957fc935d0e4f,0x977f1c9767f567f1,0x1f4f87f125d0a414,0x6a887f011f407901,0x893906a047987d01,0x9f87fb87f162d412,0x6a0109289791fbd8,0x1410141232314e4f,0x91677f0919ad0910,0x79f42f79097f0910,0x89097f797a79aa20,0x6ab939b920921092,0x1f79b91bd891b901,0x1b32f0590b32f17,0x14891041400c5e4f,0x94895c0414105904,0xb4232326a247e4f8,0x7f197f8a6f0940d1,0x37fd17fa77f09329,0x492f9409f945454d,0x6a26a09397f4f909,0xca2f939f9ca8e4f2,0x9b77f967f9a6ff9,0xaf94e37f2917f092,0xff9ca4497ff92f9c,0x9f939f92730f2730,0x94134aa6fe9197f4,0x7907941013c91407,0xf50d297f07907901,0x97fc914c77f34ca6,0x9697f010460650d5,0x50dc9679c37fc917,0xa6fa57fc930a9e4f,0xfc91a67fc93da6fb,0x10a4c90ac9464d77,0x20793c0f3797f1c9,0xf489897f797a79aa,0x16a3c0f39397f3c0,0x9126a0394079a3d0,0x97f597f181d464d8,0xf1b40d1b40d79897,0xf9440d1b4f9cabe4,0x40d1b09b57ff940d,0xf997f4fa6ff9ca1b,0x67ff9c97fb97fa97,0xae97fd97f09e77fb,0xff97ff9caf9caf9c,0x90a7ff9730f39397,0x460997f09491a7f0,0x940ac57f093ce4f,0x93460b6f717f090,0xfa97f81d094547a,0xac67f641b6f5967a,0xc910c17f59465917,0x460650d0307a94d6,0x7936437f2a7fc940,0xb97f50db4d3a7fc9,0x57fc930ade4fc97f,0xfc934643b6f2b6fd,0xac90af77fc97ad67,0x797fc9597f4c90]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := aC stop_W 59 [0x10663952103420f8,0x64521032a74a952,0xf39521037a939521,0xa7a1d39521037520,0x21f3d03839521032,0x8652fed1037a8465,0xf0376521f3d037a,0x21028d3098452162,0x84521720f0309845,0x28d3741921ac0309,0x451921ac03845210,0x309745210d3d097,0x521ec030984524fd,0x3097452ec030974,0x5d2103098ced521,0xd8505d210309745,0x60d097419210309a,0x544d210309845210,0x30b8452d2d030b74,0xd21030b812d45210,0x4192103090b845f1,0x97452d2d10353d8,0xf103098452135fd,0x92d2d10309845282,0x745920f210309841,0x3e8d8452ea03e8d,0x10309e8d845f1d21,0x4521ea0353d84192,0xe0984521ea03b8d8,0x1ea03098452103c1,0x20f4521ea0384192,0x384521ea03c1e8a,0x1ea03ca8451921ea,0x984521054d097452,0x103097452145d030,0x12d5210353d74fa5,0x145d0374521054d6,0x4521b20f03098452,0x309812d192103097,0x6d1030974521ded0,0x85f1d2103b8d7452,0x309745210309e7d,27204897]
theorem stop_l_8_18 : af true stop_T 8 stop_d_8_18 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1121 [0x406aa404494a7f09,0x646c47fa47f09047,0x6ff90a6fca391454,0x39b939ca39b939ef,0xa4193030319350d,0xdb97a4395a7f031,0x6f3133b5fc930a35,0xab97a14ff6f131e2,0xca093fd63f40d310,0x7f40db95b5ff940d,0x7ff91a6fca7a7f6a,0xaa7f9a7f8a7fb910,0xf939b9caca7fba7f,0xfb95f0fea7fda7f,0x7a0fa7f30aa0aa5f,0x5967a0fb97a0faa0,0x3a6f7a07aaa36b5f,0xd7ab907a465917a4,0x3aa350d7ab9308b,0xb7fc97930a4aa303,0x38a7fb950d7aabd0,0xa6f30a37b5fc930a,0x90a47a4207f7ac94,0x23231ee4f6a0109b,0x67f0910101410141,0x97a1897f091091e,0xf606b1d61b7f0949,0x90b47f0901791f67,0x97f091096101e4d0,0x2392391fe4f6a018,0x910181d09062d091,0x29303091091077f0,0x3b98904999234926,0x9890cb9060193019,0x70720890cb9890cb,0x6263207070a96c70,0x424706496492b7f,0xb7f2426420206906,0x2021cd0702056493,0x4b7f692690169269,0xf2999395b7f22937,0x431696c6b7fa9271,0x3a93603a96ca9432,0x401302570f69202,0x907b7f6692d0d039,0x70704969021cd706,0x25ab6f0052f49720,0x497204a0498b7f05,0x7070499b7f04a04a,0x20d060493207070,0xab7f0625bb6f0624,0xbb7f049720707049,0x97971049cb7f0525,0x27901cb6f0872f04,0x2405242424207070,0x9720707049040404,0xb7f2040db6f52404,0x7fab7f09b7f10fb8,0x242792457968dcb,0x7f50692520290d07,0x921e5f0f3d0497db,0x7f0525021d0eb7f4,0x4940401031049fb,0x704010f37f405724,0x91f4902074900c7f,0xa5010511c7f50101,0x3103a60feb7f4905,0x9d070fb7fe8d0349,0x55a501045795179a,0xc7f490ea2c7f5e8d,0x1f1049104c7f6293,0x7204a72010471098,0x175755c7f04a20e9,0x7174141412141714,0xc7fe02f71717e02f,0xc7f1415c7f7d0d76,0x10104909c7f8c7f7,0xc7f704040104914,0x491c7f510497490,0x9145795bd10fb201,94946132103459863,0x7f613f1dac7f4901,0x74c7f649030497bc,0x7567575174101049,0x7465106494cc7f24,0x7dc7f5a1f717171,0x7fec7f7ad7424717,0x2f371743731362fc,0x37373676230d7f15,0x735a1f1d7f35a1f7,0x17bc7f3730347471,0x7312d7f617ff1f30,0xf049101717ff1f71,0xeb6f04942ac7f3c7,0x607301049040424,0xb6f0624010493106,0x49404cbc7f0404f,0x93d7f704047942bd,0x9307f05b6fca3974,0x2349262930339ca3,0x1930193252f04999,0xab90dd2f1dd2f30,0x10f36f30ab979601,0x101725010ab9407f,0x757175a575157145,0xd7f1474d7f191f72,0x10710104906d7f75,0x21c6f0104104910,0x79013bd049790491,0xcd170374903d7f70,0x73cd0201707d7f73,0x747472c6f3137173,1195545076]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := aC stop_W 59 [0x103ca7452103e7d7,0x495192100985f1d2,0x309944952100974,0x1030929943b51921,0x4521030929845192,0x9cb74fa519103098,0x9192100971921030,0x9849c19210309844,0x30929843b1921030,0x4210309297419210,0x30984fa19103097,0x211c03098452104d,0xcb845213c0309845,0x309cb84256d10309,0x4213c030974213c0,0xd20f7452103c20f7,0x521e20f037452103,0xf03745210f20f374,0x52103ead74521030,0x30f74521130f0374,0x9c49521074521032,0x1029743b49521074,0x95192146d0844952,0x744951921048d844,0x21064d84fa495210,0xc495192107449519,0x48d744952146d07f,0x9521064d74495210,0x29843b9c52103844,0x2101d03849c52103,0x5192103330f84519,0x430f8452101d0374,0x3b52103845192103,0x8451921037fd84fa,0x6d038fc3b5192103,0x1d21032994519213,0x519d1d210384519d,0x9845d91921032994,0x21032984fa521032,0x52136d03298fc519,0x2984521032952d84,0x1d2103745d1d2103,1117]
theorem stop_l_8_19 : af true stop_T 8 stop_d_8_19 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 1366 [0x5a30c419371933cd,0x9131313733cdb917,0x1092b979779b90cb,0x9252ca5329697242,0xf9d7f8d7f6943950,0xd5caad7f41f6ffc6,0x95fb45fb25fb54f4,0x95291bf8d5396923,0xb24cd52f91d7f1b2,0x21b69269424553f1,0x7f52f6ff96b6f5ca,0xfbcaf9424cd7f2bd,0x8d7f313101245fb2,0x3140150a05d165e9,0xd9d7f39a19a35010,0x314115d0add7f500,0xd10a690600d09bd7,0xd020795a27f0c2,0xd314c93197d7b7f3,0xe9d8b5f865f45d00,0x5dc90a15c2d10ad5,0x455d454c030410a2,0x5dd7f64055dad7f,0xf0746b1f04089075,0xdc7f6c7f694046b1,0x94d7f49b252f4dca,0xb29bed7f42426926,0x906924074fb4fb49,0x5d40469069fd7f46,0x1694121fb4171010,0x6900d07140a14140,0x5d7f10a15d414690,0xd7f400ded7f400d4,0x1e7f10e7f41445df,0xf3e7f45d00d2e7f7,0xf45d00d4140a44e7,0xec7f12c7fdb7f4b7,0x3f145d00d4125d0a,0xf055d41414140a29,0x7f48944c4fc7f9c7,0x406906955d455d6d,0x5157145107200e7f,0x2309209150105a50,0x2149109171710103,0x51014169016653f1,0x73b01705c1091aad,0x24105a82d705c310,0xc101014894182d04,0x10105c10219b1045,0x7101705c405c104,0xa2f03a2f5c410897,0xe7f0c414013a2f03,0x18291da141404145,0x2905b018da05184,0x3030109a09909a04,0x8910992329591a29,0x10430301930193d9,0x1291890c1891d989,0x3c6f1191a9209912,0xf20213202901a910,0xf79079013c6f0981,0x9b96101960195111,0xf05c6f57906111f7,0x18912129127913f6,81082490990690585,0x3239239100910101,0xf3392296e7f2691b,0x299b5fb65f3c4335,0xf4b97e7f6c6f2932,0x2948e7f3c8d7f587,0x9293929ac2949e7f,0x3393b93c29fb3b9f,0x3be7fae7f4393232,0x9ce7ff932923439d,0x34435f3b9c40f293,0x93352f5bab5fc65f,0x7f293297c6f3432,0x9ee7f29329de7f36,0x7f9d7f787f687f4b,0xf3c81fb9fe7f5bed,0x40f0f7fb9295bc40,0x9b2d29b2d9b3b93c,0x7f7e7f343391f7f0,0x293b2d0929099bde,0x9429fb299b2f7f39,0xee7f092939429390,0x26a26a0929099b39,0x394242eb26a4535f,0xb707feb8c6fcf5f4,0xfad7f39d42949b29,0x94242f94eb29b3f7,0x924cd229324ca42,0xf7ffe7f8e7f42439,0xeb2394cd09492423,0x421b439f90f7fb94,0x394f7ff9b939b939,0x9b2d2df5f5f7f9b2,0x932329239296f7f0,0xbd7f092329392932,0x8f7f297f7f392939,0x429399f7f29f9292,0x9cd7f092392939b9,0xc6f24cd229df5f23,0x823293c32807f099,0x3830339bb5f735f3,0x202832031618af7f,0x3930361d23038393,0x2f3295b32b820203,0x7f369cb5f835f3ed,0xb7dfd7f987f429bf,0xe7f361d393231c93,0x38b202935f6961d6,0xfaf7f304339388b1,0x7369a87f02020bf7,0x9324392702032302,0x39cf7f61d3020324,0x438b88ba98ba961d,0x908029023a9803a9,0x2149302328029203,0x94014614ac6f6464,0x103291b940141017,0x3299e7f329439020,0x8753f12109b93010,0x2df7f59b91b91594,0x2302b802b036a1f,0xaef7f465dae7f13,0x65dbe7f465d29329,0x400a00a040a1430,0x2915ce7f29140439,0x40ef7f4606492493,0xd2f4295b40a17901,0xbc6f343b7d4c35ff,0xe7fdd7f4314907f,0x690390920930a10a,0xfc90f7fb95bc9102,0xff7fc9b914514853,0x203193032b36a1f,0xd2931145f36a1f32,0x93e7fc87fb07f398,0xac91008fbf7f3991,0x993202032b309939,0x87fc07feb5f3f35f,0x30a460665d4e7fd,0xa045f65d01627f01,0x256f41108f145f30,0x3139bd2910a3d07f,5630616393523273]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := aC stop_W 19 [0xd0374521032935d8,0x192103e2d74521ee,0xf2103752103e2d65,0x45630f2103745530,0x5d03845211c0a038,0x3c85d03845256d18,0x4521058d3cb84521,0x6d10384521058d37,0x5d213c0384595d25,0x452730f13c038459,0x3845213c03830f8,0x8d210374538d213c,0x745213c03b0e8453,296916029187]
theorem stop_l_8_20 : af true stop_T 8 stop_d_8_20 := aj (nl := 1184) (nx := stop_x_7) (aD stop_P_8 360 [0x39a39a310a343991,0xf9929d310a0399b9,0x94294243030a3e07,0x6019304452f04949,0x575d4103412a040,0x75d4790409509539,0x903903975d4f7fb9,0x7fdf7fb940403903,0x975d390740b989ff,0x408f308f208f3903,0x903975d07907508f,0x1849808498970703,0x309921f09390910,0x30131318ad319a3,0x3931608f30393823,0x270f230303030308,0x3b708f31c8301c03,0x3839309920303030,0x30209230708f608f,0x922999229303e1d0,0x1d8a92099299e1da,0x149023a9803a943e,0x4910470404017042,0x9470470407042492,0x1c303592340c048,0x3193990303030193,0x30301c309930708f,0x100c030552f59490,0x5e7f047059059140,0x401040c00c049013,0xc0309930439901,0x747994294270303,18247]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20)
theorem stop_l_8 : af true stop_T 8 stop_d_8 := (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag (ag stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20)
def stop_x_8 := ae stop_d_8
theorem stop_n_8 : 1272 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[0,10,9,2,1,14,4,18,6,3,15,8,16,25,5,17],[7,23,24,30,26,27,11,29,43,36,33,13,48,37,64,49],[12,50,20,63,57,22,51,47,58,72,65,71,21,76,62,108],[85,66,267,104,162,178,101,39,1117,59,134,1575,88,81,40,111],[151,28,160,127,116,121,68,73,391,86,164,249,410,403,1202,1203],[98,176,125,1577,1578,1579,1584,61,1650,1668,87,1702,357,141,52,1792],[1796,1872,1880,1917,461,1945,1982,55,74,278,2074,45,335,82,131,905],[906,907,94,908,909,911,915,934,1022,1032,1040,1063,1070,1079,1082,1105],[1108,107,389,120,1155,1157,257,145,1215,1329,1330,1351,1485,80,1490,1491],[1492,1495,1496,1497,1498,1508,1509,1517,1534,1556,1586,44,1634,1643,1644,1645],[1646,110,1716,1790,89,158,1840,115,430,2002,382,482]]
def stop_d_9_0 : List (List Nat) := aC stop_W 35 [0x2d1037452103afd7,0x37452103bfd74528,0x230d10384524bd10,0x845230d103098465,0x81d871d45230d103,0x30d103845230d103,0xc45230d103845192,0xcb845230d103ca8f,0xfd2103745230d103,0x1d745210365d745c,0x30f5210374521036,0xd037452103dfd74a,0x452103efd74521c9,0x2131a745215bd037,0x1a745213891a7458,0x21031a4a86c45213,0xa99845217031a845,0x2169031a84521031,0x1a84521031ac9845,0x21031a0984652103,0xd871d4521031a845,0x1031a84521031a81,0xfc4521031a845192,4750505520296]
theorem stop_l_9_0 : af true stop_T 9 stop_d_9_0 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 868 [0x9262725863f20b39,0x91a3904963f23923,0x63f2863fa63f0203,0xfd63f070c63f607b,0x9073ff63f0202e63,0x975652173f5398a3,0x950202273f5398a3,0x3f7572373f739ea3,0xf727673f573f447,0x3f05d63f0c90f91d,0x73f019573f250277,0x40b73f4a73f973f8,0x4c73f02863f09929,0xe63f09905a371f29,0x6d73f019673f273f,0x2734026e73f4059,0xff73f69403034019,0x8694a694a694a083,0x3f183f6978963f69,0x4046968695f63f28,0x4294294d73f873f0,73808288211886144,0x9669483f46163404,0x690404045073f45,0xa069583f00a500a,0x6800a00a606052d,0x12121240d9612124,0x92646904683f1612,0x72b96783f252fc26,0x240d941d90b2883f,0x21472d1062d2140b,0x621200d292d0482d,0x214a2d101a292d72,88124848486763309,0xf561750202e83f12,0xa761f756521a2761,0xf1001f5214c2d528,0x3f02020171612093,0x3f75262a21f05919,0x2590d2d272a21f29,0x91211f493f1211f7,0x693f1512593f1713,0x1f727893f793f412,0x631f21940392f963,0x4a93f10993f21214,0xd93fabc93fb93f21,0x9471f239210e93f4,0xab41212471f2510f,0xa3f10f93f2471f2,0x21ab262041a3f214,0x212302a3f3b71f39,0x41239200b3a3fab,0x13010101394a3f04,0x91501a3901010139,0x189d2d1511a62d14,0x93f993f125a3f139,0xe2d091290292a3ff,0x8a3f01017a3f0959,0xa059009290099a3f,0x3f05901012039208,0x13910101010139aa,0x72d5936ea3901010,0x1231391591c2da2d,0x590594590a3fa93f,0x9ca3fba3f4590e2d,0xa3f4045912424165,0x594141416594141d,72638277794136564,0xf0f90401f793f019,0xa3f8a3f0f92f9b93,0x3ffa3f02a4ba3f1e,72623515909177099,0x2999025ab11f201,0x3f01905a0b11f294,0xa3f05a05a0b11f89,0x643b3f02a4ca3f9,0x20459ab406410624,0x4040401024201010,0x669f90f40403406,0x109280882d683f08,0x1810925b3f04b3f,0xf8468193f0505b2d,0x4a6967b3f6b3ff90,0xb1a3f4a28b3fe93f,0x9b3f091e2d09404a,0x3ffa3f0404590091,0x406404042942943b,0x405920140641062,0x644a459241420616,0x4045946464594594]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := aC stop_W 34 [0x821374521031acb8,0x38457b810376c45,0x4521f903745821f9,0x2170384582103fb8,0x99845b5821038458,0x582103b984582103,0x2103845821690384,0x4582103c98b0d458,0x58103745821034b8,0x1037458aa2103846,0x847bd52103745aa2,0x21039b745821039b,0x1038452103a0d745,0x7587921037458792,0x5792103645792103,0x1035974582103598,0x36bd752103596582,0x8451982103845210,0x2103ca8fc4582103,0x8974582103cb8458,77222419]
theorem stop_l_9_1 : af true stop_T 9 stop_d_9_1 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 1191 [0x206904020101050,0x2d0604aab3f05901,0x459409fa08060605,0x61f40090fa0fa060,0x30db3fcb3fbb3f20,0x1949219fb3f2eb3f,0xc3fbb3f1491161f,0x92c3f1c3f01f91f9,0x5c3f4c3f103c3f5,0x46c26c26c450f059,0x3f2a07c3f6c3f16c,0xc3f2a4ac3f9c3f8c,0x3f10cc3f10c3f21b,0xd3ffc3fec3f214dc,0xd3f3d3f2d3f1d3f0,0xb3f6c450f045d3f4,0xd3f7d3f6d3f16c2c,0x3fbd3fad3f9d3f58,0xfd3fed3f6dd3f7cd,0x3f1e3f10e3ffc127,0xfc5e3f4e3f3e3f2e,0x9e3f8e3f7e3f6e3f,0x1fc21412f9125b0f,0x5b0fbe3f14ae3f10,0xfce3f21012012121,0x30f3ffe3fee3fde3,0x6b0f042f3f201f3f,0x29db3f1a49993f1a,0x3f5f3f4f3f3f3f49,0x27f3f07d3f7c3f6f,0x3faf3f9f3f28f3f0,0x3ff2ddf3f1cf3fbf,0x9204f104f004f4ff,0x2d010e3fcc3f4914,0x4f49404f304f1016,0xd0505704f0604f50,0x4fb04fa04f904f03,0xf04fe04fd04f89c0,0x8f0f214f114f13d0,0x1011e3f01020f901,0xf414f0201314f010,0xf04714f0614f3514,0x20502814f0490c11,0x11fa14f04914f050,0xe3f2e3f2908a08ac,0x14f1b14f01039013,0xe9f14fe14fd14f0c,0xa1f91212d0f0024f,0x24f224f1201124fb,0x312d0f424f141493,0x624f0524fba10131,0xf924f824f23d0505,0xd24fc24f3b24fa24,0x413a0f03f24f33d0,0x59343ea3a93fea23,0x82037ac3f8034f6a,0x3f2d8234f134f320,0xc3f13131334f3080,0x4f304f172d44e3fd,0x4f534f434f6a14b1,0x3d934f834f43d463,0x48b9c34f378b34f5,0xfd34f414124f9468,0x44f46044ff34fe34,0x1941940244f42411,0x4f462062344f46a4,0x35e3f414544f6044,0xf644f414c14f404f,0xc0f16944f844f744,0x2011b1f9121a44f4,0xad44f10c44fb44f1,0x44f1b6131314c0f6,0x54f63d4054ff44fe,0xf378554f73d354f2,0x3ff9261f848b9654,0x3ffb3f754ff949b9,0xf604f504fce3f0ec,0x54f01854f524fd14,0x4f644fd34f434f19,0xbc54fb54fa54f0e4,0x4ff54fe54ffb2f9f,0xf0364f264f164f06,0xf764f664f564f464,0xd010d83d964f864,0x3ffc3f017c3f2901,0x2f90f44f4534fde,0xf20204a64f05a54f,0xe64fd64fc64fb64,0x64f93dc93f10d83d,0x174f074f0107d3ff,0x4f634f624f0704f1,0x93d10d054f744fe3,0x374f607274f2b54f,0x94d94574f0474f70,0xd1674f524656954d,0x965774f75263d443,0x7c874f010a3d50b,0x7ca3d974f04083d,0x34fee3f0d3f2907c,0xa74f2c54f0254f48,0xa3d0d74fc74fb74f,0x756527ce74f5157c,0x34f934f52027ca3d,0x625652f354f844ff,0x4f2391239692f74f,0xf72b96283d184f08,0x40d94d94d95a2284,0x3d453d23d003d25a,0xc484f404b3dfb27,0xc3f1c3f46b21926b,0x904ffe3f1d3f41a,0x54f554fb34f4824f,0x74fb64f40a64f46e,0xf0c0684f42c3d42a,0x84f2c3f26b26b784,0xf0f3f2d3f2984f48,0xc3df54f2924f0a04,0x74fc64f240a84fb9,0xb4976b0cb84f70cb,0x4fc84f71720d6b76,0x4fa24fe14f414fb0,0xd84f75720d944f04,0x6b094f0cf84fe84f,0x94f194f720d6b20d,0x24ff14f514fc04f2,0x3d4494f394f720db,0x694f6047594f414d,0xd04f33d3f4594192,0xf064f654f4c34f30,0x794f42c3dc74fd64,0x3d994f894f4d3d40,0x97a1f2a94f040c2c,0x1f60d96230d4d94d,0xf1f3f4d3f3c3f27a,0x64f164f2c24f0e04,0x630d630d6b9d74fe,0xf7a1f630d630dd3d,0x4f614ff04fd3dd93,0x4f21269462d24f02,0xd940d20cc94f75b9,0xd013d27260d94d94,0x94fd94fb90f72733,0xa2f94f4a8e93f4ae,0x3f5d3f5c3fa94194,0x8692f3f82d06906e,0x2a4f1a4f10a4ff2d,0x96848f24f0114f18,0x64f264f4a4f3a4fa,0xa4f25a4f07a64f83,0x2809a4f8a4f7a4f6,0x684fb3d4505474f0,0x4604048b9794f678,0x601aa4f4037e3f40,0x4040206ba4f0e84f,0x462062da4fca4f41,0x38e3f45946a9ea4f,0x574f464f4590214f,0x20d9040406f84f45,0x50205fa4f010f90,0x1f4051ffa0a90b4f,0x190fa606052d405,0x64f084800a9e3f29,0x81f4f9240b960785,0x5260d450d1b4f526]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := aC stop_W 33 [0x34a849a57b21038,0x49a521703849a521,0x8b03849a52103b98,0x845218b03749a521,0x6903849a521033ad,0xd49a52103849a521,0x4b849a52103c98b0,0x5210309849a52103,0x38452103b2d749a,0x10381d871d49a521,0x49a5192103849a52,0x2103849a52103ca8,0xf2d52103749af2d5,0xf749a521032ad84,0x6d103898452103b3,0x7452103a38984527,0x20d21037452103a3,0x38984521038bd745,0xc0d03898a7d45210,0x984521c0d0374521,0x3894a8457b21038,0x9845217038984521,18711973944]
theorem stop_l_9_2 : af true stop_T 9 stop_d_9_2 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 992 [0x752f069040e3d01,0xf125b4f014b4f012,0xe3d04037b4f046b4,0x4f049b4f028b4f02,0xb4fbb4f010571fab,0xeb4f014db4f3903c,0x291a51a51a3d0f03,0xa49a4caf3d9a1290,0xf151a1010290c4fc,0xf5493c4f52c4f1c4,0x895c4f50290294c4,0x11a1514101731f50,94946622041771796,0xf50290297c4f5301,0x1ac50f5039c4f8c4,0xca4ac4f9a151b4f2,0xf5214cc4f152bc4f,0xb4f1ac50fec4fdc4,0x4f1d4f0d4ffc4f21,0xf63d4f72d4f11a8b,0x4f4b4f1275d4f4d4,0x4f6d4f151acb4fbb,0xd4f9d4f28d4f527d,0x52af0fcd4f5bd4fa,0x21af0fdd4f1411a1,0xf503ed4f5215015,0x7a059450d50dea7b,0xd4f7a07a0f3d7a40,0x9508450347ac4f8f,0xdb4f1411e4f0e4f5,0x46d4fcc4f17a1c4f,0x4342e4f7a4141c2d,0x84687a13e4f4343d,0x4f404e4f64141414,0x6e4f6504ea45415e,0x4f468e4f46507e4f,0x641437d4f418c12c,0x21b21fe3d19e4f41,0x50ae4f1014101f91,0x97a41eace4fbe4f1,0x7a460d60d1669466,0xee4f4363d434de4f,0x29010501f84687a1,0x3c4f0501f294010d,0xde4f42e4f998d4f,0x262690190f4ffe4f,0x4d9262725a218b4f,0xc4f04c4f240d94d9,0x1f4f25ee4f43e4f7,0x102f4f599d4f0404,0x7040404263f4f404,0xf4043ad4f041902,0x54a54a5f4f4f4f8b,0xf4f16f4ff3d7a404,0xd4f8c4f517a8f4f7,0xe4f504047a47a69b,0x5642942941f4f58f,0x459f4f4148068404,0x456459cd4f54544a,0xc4f4544ac80faf4f,0x54565ed4fdc4f41a,0x44ac80fbf4f7c80f,0xc4f55c4feb4f7b4f,0xf70f4f54cf4f7179,0x4147548657272df4,0x9ec4f5454745ef4f,0xff4f212694656545,0x2654301f4301f475,0x200d12120f0f5275,0x1210f0f005f25921,0x12205f105f1212f9,0x4405f214305f10f9,0x5f505f21212100d0,0xf9020f0128a00d60,0x5f805f4705f020f,0xb05fa05f28a28a9,0xf14e05fd05fc05f1,0x28a00d04015f2f05,0x415f315f215f115f,0x15f6615f7515f8a1,0xf2915f128a7815f7,0xfc15f18a1b15fa15,0x2025ff15fe15fd15,0x425f325f225f125f,0x825f725f625f525f,0x469060694d94d9f9,0x5f415f212f940d96,0xc25f4b25fa25f092,0xe25f7262125d25f2,0x12396924f25f6204,0xf46f0f4a276035f2,0xd004d2606f0f46f0,0x426505f459472714,0x14335f5907946467,0x5f46404f9435f4,0xf4fa4fa42426605f,0x5f47907940641705,0xf635f717fa831f53,0x35f835f2f9762735,0x35fc35fb35fa35f9,0x5f727f35fe35f47d,0x145f01210852f004,0x4040e3d01835f059,0x204245f01012f91,0x402d11f2415f345f,0x915f010d11f445f0,0xf0100bd11f935f03,0xa011a55c0f014545,0x5fa05f139105f11,0x25f0490b15fa15fb,0x908904d7914903d9,0x45f1a5c0fa35f798,0x290291a5f93f1a26,0x845f79479424d791,0x5f0945f179101029,0xf0f7929079b45fa4,0xfb35f05908a010b,0xc45f010120f901bf,1365087]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := aC stop_W 32 [0x89b9845210389998,0x5216903898452103,0xc98b0d4521038984,0x103894b845210389,0x984652103898452,0x5210389845210389,0x4521038981d871d4,0x389845192103898,0x5210389ca8fc4521,0x103845210389cb84,0x4521034a86c457b2,0x10386c452170386c,0x4521039986c45b52,0x376c452103b986c,0xc46521038452170d,0x40e76c4521030986,0x4543d21037452103,0x33d3745210350e7,0x374560e210374521,0x1070e374c30f5210,0x8457b2103c1d8452,4750506204490]
theorem stop_l_9_3 : af true stop_T 9 stop_d_9_3 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 912 [0x5f0401a058ae11f1,0xf0e908a010e11fe4,0xf45f0108ae11fc35,0x9b0f201f910055f1,0xf1411a14101f9121,0x15fc05f159b0f155,0xd791323da25f030c,0x519b0fd35f795914,0xf255f79290790101,0x284ea50d4ea0f355,0xf79230555f455f59,0x39205f1a2d478705,0x15fd15fe05fd05f1,0x6841353db25f434e,0x450d0a3feaea0f84,0x79024d794079059,0x179545f141655f79,0x79479755f414f45f,0x9141855f41246414,0x5f460955f414124f,0xf4b55f04ea4206a5,0x646f15f41d55fc55,0x5f1414055f1945f4,0x65f6c0f120f55fe5,0x65f1014101f91210,0xff05f60d16c0fea1,0x41373dc25f434025,0x65f460d16c0f8468,0x5f0c90cf0f794792,0x5f019093dfb04912,0x65fa45f0f9cf0fe3,0x465f0265f4755f13,0x5a0765f4665f565f,0x29010f902f11f20,0xf225f0990f11f294,0x11ff35f019049d25,0x5f079479b45f05af,0x5f4624325f059486,0x1902041a65f40696,0x25f0340404042070,0xb2d05890f4040d44,0x25f015f69069405f,0x64a8b3de25f0805,0x78535f46b9435f68,0x3f4ac65fb65f890f,0x94044a54a2d65f1a,0x75ff65f1e65f24d7,0x55f79c45f0791790,0x865f465f04047942,0x5f05940404294294,0x401175f406fa462,0xf414f9424206f946,0xf46725f45944a275,0xf604590794646045,0xaa0f4a375f010aa0,0xaaa0ffa6825f00a0,0xbb34079479355f0f,0xb3f01953f0694040,0x75f301475f35926b,0x75f3020b34030125,0x53f069403775f026,0xf1039875f300b3a,0x1a89db3f2a3f1a6e,0xa75f975f89302989,0x9d75f303c75fb75f,0x89493f75fe75f018,0xf0bb015185f085f,0x5920603b53f069e4,0x161385f301285f30,0x85fe90e90890601f,0x8a601f585f0e9504,0x785f685fe9030e90,0x936121861f103901,0x3861f885f5916138,0x936bb615985f3059,0x6bb3bb636bb3bb66,0xfa85f32eb3fea6bb,0x5f53a75fb85f2675,0x5f475f3b9d85f3c8,0x5f685f285fd75f87,0xfb9f85fe85f3678,0xe75f019fb3f0f94d,0x190c90e85f3095f,0x95f0295f1905195f,0x192930701f195023,0xa701f595f02495f0,0x9f85f19f75f01905,0x919795f695f01909,0x195495f21675f266,0x85f240d60d943d94,0x23a3f4a7f0f19300,0x95f01a75f895f290,0x9985f0185f1a95f9,0x5f495f02b95f020b,0x15fa931fb9695f19,0x931fb92d95fc95f5,0x6b9795f5b95202fa,0x12f95f6562e95f62,0x5f262a5f1a5f0a5f,0x905a5f16264a5f3a,0x16a5f52026262625,0x8a5f61677a5f6206,0x59aa5f2902629a5f,0x1010601259059060,0x60259010590409c0,0x2f084029c0402060,0x3090b010a5f03095,12901876740]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := aC stop_W 34 [0x3c1d84521703c1d8,0x103c1d99845b5210,0x8452103c1db98452,0xc1d0984652103c1d,0x45210380e7452103,0x3ffd74534d21037,0x384578d210374521,0x7b2103845197b210,0x8457b2103ca8fc45,0xd034a8457b2103cb,0x452188d037452188,0xa0b84521034a65d8,0x4521030b74521034,0x1037498d521034a8,0x21034ac2d8498d52,0x34a8452103c2d745,0x51d210374551d210,0xd74521034aa8d845,0x521034a8452103a8,0x4521034a90e825d4,0x10374540d21034a8,0x45217034a84540d2,0x34a84521034a998,4530537]
theorem stop_l_9_4 : af true stop_T 9 stop_d_9_4 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 957 [0xa5f6092ba5f0899c,0x9ea5f6092da5f0c,0xa5f0491a5f091d2d,0xf7950504d04913d5,0x29891891a9c1aa5,72224759961653545,0x290090b5ffa5f059,0x1016012059059079,0x10592060e40f09c0,0x9c04020606050590,74963536564322720,0x7a0091098a012a5f,0xf20161009010e90,0x97e0f591a143017e,0xe0f59514d33d5935,0xc905d0f59030597,0x5d0ff96026023a5f,0x84811b5ffa5f0190,0xf206060206078080,0xdf0f294029010df0,0x90df0f5a4a5f0990,0x12390808480b5f01,0xb5f2121239161212,0x1010201201039042,0xb5f6073b5f149390,88219723572311812,0x3f03975653a39152,0x3953a39010103a4c,0x45f6b4f12812316a,0xf7b5f7576a398132,0x3f0ab5f9b5f698b5,0x90182b5f6960a95c,0x69a969a969a95905,0x5b5fcb5fbb5f6978,0x303038b966978695,0xc53f0694040480f,0x19eb5f3db5f0493,0x1911959451f30301,0x359451f5969fb5f3,0xf30198b5f356b5f,0xa500c5f0a00a06d,0xaaa06d0f691c5f0,85885809176109184,0x3b62694300b303b3,0x7252c5f20b20b240,0xc5f2303c5f131262,0x5c5f301fc0d91044,0x140b027c5f6c5fd9,0x503010308c5fd940,0xac5f03a0399c5fd9,0xdcc5f0490bc5fd93,0x490d9fc5fec5f34,72574299373063427,0x4d03a64d54d10202,0x65d5f70ba34d0497,0x99070d44d76d5f60,0x4d99049070d070d0,0x3bb4d0a4d4994d8,0x303b3ba05cc5f03,0x2f251030e2fa31f3,0xc3131cbd5f53030e,0x490d94905065751,0xfed5fd9dd5f3cd5f,0xe5f0e5f0503a0fd5,0x51f0303a0d92e5f1,0xb9653a5049515255,0x90f22f551f3e5f75,0xd53a0f22f0f22f0c,0x5303b53ad4dc9c4,0x1f30303b30e5f34d,0x201020103a82fb3,0x6e5fba102303a82f,0x34d0ba38e5f07e5f,0x39e5f7063607349,0xd93ae5f01930d96,0xc31f30d97be5f303,0xe5f7576a70191727,0xe4d3703d53fc31fc,0x5fec5f3463b76a30,0x3f403b7319be5f1e,0xfe5fee5f30313e5,0xd930f5f06a30d97,0xd3b30d91f5f3603,0x2e5ffc5f368c5f38,0x5a0f2f5f3b1f5f37,0x80d300b313f5f303,0x75a0f5f5f4f5f303,0x4a3f380d5a0f6f5f,0xd23f9717f5f7271b,0x3880d3445fab4f80,0x5f79f5f38f5f1b19,0x9cf5fbf5f7571baf,0x95049162d3c5f013,0x5f350bd5f5349014,0x989089e4d7e5f6e,0xf53f090101398f5f,0xac5fdf5f49009039,0x949ff5f093f4d093,0x3a030949006f3903,0x49cd5f039039490,0x5f05039039106f03,0x90390399f5f0e98e,0x4d3196a72d313903,0x3f30313973b9c4d8,0x5f3545fdb4f09306,210265917870]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := aC stop_W 35 [0x34a84521034ac98,0xc4521034a8451921,0xacb84521034aca8f,0x2f0d170384521034,0x61d8452f0d103745,0x5217039984521703,0x2170384527039974,0xb8456a21037456a,0x52170a0384521703,0x21703845210a0374,0x9845217038c87c45,0x52103e974521703e,0x69703845b5270374,0x384521703c984521,0x8462170374652170,0x1703097452170309,0x1d871d4521703842,0x1921703845217038,0x3ca8fc4521703845,0x4521703cb8452170,0x13e1d6452103e1d7,0x45b52103098452]
theorem stop_l_9_5 : af true stop_T 9 stop_d_9_5 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 1636 [0x3130339701949319,0x139206f303490f5f,0x9af5f319d4d94d34,0x90f006f340940943,0x698682d4c5f0604,0x506f0406f306f378,0xf0505a4d0783606f,0xf860b96ee5f389e5,0x806f706f490f75f5,0x6980901090109009,0x30093906f093f4d8,0x340303b06fa06fa9,0x3d06f019c06f3030,0x1903030163f06940,0x4f0ff06f319e06f3,0x34604f0f0a931403,0x4f0fcf5f31935b4d,0x6f05016f05030303,0xf216f03930ef0f11,0xf819080ef0fa9316,0x1a360f30300a0ef0,0x45f05d5a3f1a205d,0x516f091290409106,0x91501a616f094094,0x6f7f3f0490910100,0x989816f0911a4971,0xa16f916fda5f0890,0xa360f09a00929009,0x6f101a2121a21a21,0x16f2627411a214b1,0x16f0905d1a92d04c,0xe16f049b15fa15fd,0x89ba5f091498f3f,0x5d1a92df16f0989,0x4026f091290291a2,0x91010126f09409,0x97929009326f226f,0x5149526f51426f53,0xd09010139626f589,0xc091290290903990,0x29826f09e909e92,0x9009c0d5b0da0d39,0xd090d491f5395092,0x29029090d090d090,0x6fe26fd26fc26f39,0x60f5029029d0d5f2,0xf0ca0cb0cbca0cb4,0x6f017f3f010493f3,0x74d15d490cb0cb13,0x536fca436f336fc9,0x5f49836f736f636f,0x36f936fc90c950df,0xc9c36fb36f15d49a,0xf36f890e36fd36f,0x460f246f146f046f,0x2010494f3f0c90cb,0xc5f490cb0cb02010,0x446f346fc904950a,0x7646f10546f74d49,0x46f0846f70746f60,0xf010b46fa46f44d9,0xd46f094918f3fc46,0x794915d0f46fe46f,0x156f7e5f6e5f056f,0x944d256f0989089,0x9009070d09070d,0x356f099974d15d49,0x990656f556f456f,0x756f2b7949099979,0x91956f09109856f,0xe0d516f09e0dba5f,0x99a25ddf3f026f09,0x56fb56fa56f09890,0x56f09e56fd56f49c,0x6f066ff56f7925d1,0x82cc26f093c35d16,0x5d356f09436f336f,0xd09466f366f89692,0x566f690969097835,0x666f790969c26f09,0x989866f7925d766f,0x2817272b966f72b7,0x8e0df2d8e2d69e0d,0x66f74b724df3de0d,0x692bf4d69877b72a,0x75d65d55d45d872c,0x9609409609ba0f7,0x979ca093ff3f094,0x3e9d26f09f66f891,0xf893456f09536fca,0x76f37893c466f366,0xd89176f3d26f090,0x3476f79376fca31f,0x8939676f576f8949,0x91776f898e0f895,0x6f976f876f892b89,0xfc76fb76f8949a7,0x94096094096098e,0x3e9e26f099a3004f,0x93556f09736f636f,0x9f76f3e76fd76f8,0xf79186f086f3e26f,0x386f091093c89286,0x1d090a509891da5f,0x46f09686f586f490,0x79509579109350f0,0x11d093c2b35d0939,0xf126f0911d616f09,0xf0979ca09350f104,0x9836fca8826ff26,0x7835d090a8ca656f,0x9ca09e76fd76f89,0xa79f26f09786f0a,0x6fca79986f886f09,0xc86f7989b86f79a8,0xdb70a717273cd86f,0x1d3c7397672e86f7,0x811d204f87a3f0a1,0xf0a87845f0c4f11d,0xf86f7826f0a3cff5,0x96f296f196f096f8,0x1015010139496f73,0x696f596f39290290,0x786ff76f076f566f,0x16f0913950290290,0x91796f31a2d091b,0x791c4f093304fd2d,0x989b9f0d3782b09,0xf936f339a0d09585,0x76f3809384d09346,0x938978886f093b91,0x32b0949e4d896f34,0x66f066f3509996f5,0x6fa96f3189a0d391,0xf8939793c96f79b9,0x32b89db01d891d96,0xf58949e96f893989,0x139c76fb76f89f96,0x93404f094091409,0x6f339b0d945f2c4f,0x6f89394d09446fa3,0x9b0d006f39f86f98,0xa6f1a6f0a6f33918,0x8b08bd60f893a6f2,0x8b049504f0ca08b0,0x8b08b4a6f51a45f5,0x66fba5a6f5c94929,0x6fca086f19ca45d6,0xa96fc9549c954909,0x54954921d5490a6f,0xaa6f9a6f8a6f7a6f,0x6f8bd60f50ba6f89,0x4f498a3fc9226f91,0xfe75f8bca6f58b60,0xbaea6fda6f495fa5,0xf186f376f55d766f,0x6fc95c949196fa86,0xffa6f21d491a6fb9,0x85d2b6f1b6f50b6,0x499949103d3b6f01,0x46fe46f291039129,0x798908995d79495f,0x5a9a05a7985d5b6f,0xd3c4f031d09a09a0,0xf49299a0b45f7931,0x1965d7999546fb36,0x99049296f791979,0x6f99799979d0dc0d,0x6b6f794921d5492a,0xd85d9b6f8b6f7b6f,0x499949bb6fab6f31,0x49eb6fdb6fcb6f99,0xf1c6f0c6ffb6f21d,0x26fa16f31d85d2c6,0xf75f31d499a3f993,0x6f493ad0dc0d0b5f,0x86f476f75d866fc3,0xf99c96f396fb86f2,0x90590597d0f493a6,0x934903c6f8915905,0xc6f6c6f5c6f4c6f8,0x989491898c6f3037,0x108d0f4959c6f894,0x37156f0113dac6f0,0xc6f37046f019bc6f,0x9dc6f3101e4d319c,0xf49ec6f350595d08,0x9009060906098d0,0x4930380938093490,0xd6ffc6f41d794989,0xb2d096c16f096090,0x1d6f0910951d114f,0x146f80950904d9a1,0x2b0951da4d09846f,0x98096989b9390978,0x86f09609b96676f0,0x92b096909690978c,0xd6fb56f09392d6f6,0xf51d0969569c56f3,0xa6f595d795d6f4d6,0x951d8951d6b6f797,0x6799d0f509895897,0x36d6f51590590590,0xd3038d6f7d6f8930,0xd6f54937b6f515f0,0xad6f899e0f895899,0x89391892b8939891,0x7949bd6f976f876f,0x49a6799e0f541d89,0x939a3214f5947959,0xb4d79946f246f357,0xf5353496fd86f893,0x589381f8b6f798a6,0xd6f51cd6f5ad0f89,0x9fd6f01d50aed6fd,0x6090609ad0f41d54,0x8090a29029090090,0x90a7900a00980989,0x89509290099b6f50,0x2512391612121239,0x1239040e6f212121,0xf21e6f5239121215,0x5e6f54e6f3e6f2e6,0x1f29303a0990801f,0x990991e6f05a080,448493217312826]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := aC stop_W 35 [0x521038452103f7d7,0xb5210381d871d45b,0xca845b5192103845,0x8d52103745b52103,0x37452175d0399846,0xa2103998452175d0,0x51e745da2103745d,0xd452103998452103,0x3742b52103998c8,0x45203b999742b521,0x99c9845216903998,0x8462103997452103,0x3099974521030999,0x71d4521039984210,0x399845210381d998,0x210399ca84519210,0x1037452161e03745,0x45241d10374592d2,0x3b90984652103b98,0x1d452103b9845210,0xb98452103b981d87,0x52103b9845192103,0xb8452103b9ca8fc4,18556664732]
theorem stop_l_9_6 : af true stop_T 9 stop_d_9_6 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 1283 [0x20501c3912020139,0x3903103973606370,0xf0d903038e6f1c50,0xe6f060263f069e40,0x3106019e6f303032,0x3190101070303030,0xe6f040d0340d9030,0xbe6fae6f69303033,0xa696c45f50590590,0x569594e6f0e6f694,0x6f6986e6f5030369,0x6fce6f532932938e,0x9021f696698303de,0x59021fee6f596935,0x1393535355e6f596,0x71231d45f513714f,0xf72fe6f77e6f5339,0x15f50f7576357363,0xf50f0f6f04426f0,0x9010e91f6f08a08a,0x8a128a28a2f50f00,0x42f6f10426f26274,0x26f0670f043f6f21,0x70f5f6f4f6f02055,0x6f6f0992903a0296,0x293a0502957f6f99,0x9909e1f670f0290,0xf0201020103a814f,0xcd5f3a09e1f09e1,0xf8f6f990526f9949,0x4905af6f3a5059f6,0xf5bf6f7062960729,0xf5db51525961fcf6,0xa0881f961f752df6,0xb0f7a5d575808700,0x34f6f5895096545a,0xe9009ab0f7e95e95,0xf6fe953530e91090,0x9e9293107f5161df,0xc5d0f6f5b5d50e92,0xe95e9585f6f626f5,0x9009307f207fb5d5,0x90090090109010,0x71d0912c09569569,0x707f5607f507f091,0x9290290902902909,0xc5db5d807f7b5d50,0xd8c5da14f8aa3f69,0x485f71727e45f5c5,0x17695626f106f698,0x7fa07f58907f74b7,0x21f72d07f7c07fb0,0x5696f395757e9577,0x290290101039539,0x91c2d2f6f091395,0x82c09e9b961d3580,0xf6f6f6f339a0d097,0x9ff6f38093c4d098,0x10313978507f093b,0x14f0939511f09009,0x93e909f45f7a093b,0x95032c0929303032,0xa0d39f07fe07f300,0x7f117f017f7a31e9,0x50e94b71de97a321,0xe939e931e9009139,0xf317fe950e929e90,0xd091409409139417,0xd099f6f7f6f339b0,0x939907f607fe93d4,0x9055f8c093c14f0,0x17f8c3391e9b0d39,0xa5495e9717f617f5,0xe1f591fa07f53953,0xae1f03ad14f0c90a,0x9017f5153a0ae1f0,0xc1c053a53a0517fc,0x90acb07f0190490a,0xdc0d0ac290290299,0x617f99117f099d0,0x1ca17f917f817f05,0x5d03a49d0dc0d0ac,0xacc07f707f107fa,0xc1fac29029052999,0xa0ac1f0ac1f0990a,0x1f3a717f99217f3,0xb17f0e950e904909,0x3a1c17fe9030901f,0x9040705019050290,0x803019af6f0490d,0x9029d17f010b52f,0xf0e9030307a0093,0xf541d50963f6f5fa,0x9e9ee6fe17f58bf6,0x9027ff17ffa0f80,0x969009010901090,0x9095695171d0912c,0x902909817f502902,0xfde6f5e90e95e902,0x1de91e917a0e9ae0,0x6545ae0f5e929306,0x9ae0fe93cf6f5895,0x93917f5353535905,0x2121212123950e92,0xf03904127f212161,0x90310201201ba124,0x73490327f227fba3,0x313903427f706360,0x6c4f593424f12812,0xb7672527f739155f,0x827f7727f627f817,0x230c9f92a0c9bd0f,0x7fc919c949c949c9,0x10ba524f2abd0f62,0xbac90c9032a927f5,0x7fb27fa27f535995,0x49990ba50d27f3c2,0x23de27f010be0f99,0xd7935f27f9929991,0x99be0f137f793d5,0x9979227fba995a2a,0xbe0f727f99199949,0x79ba53099037902a,0xf359d31f337f237f,0x5913631349319327,0x537f3059d31f437f,0x2f36901373193135,0x93435d5d33d3104a,0x932a02a34936303d,0x6127f69303037907,0x97869b9698427f69,0xf697869b966941d6,0x9359f24f3737f637,0x4f14d9a1837f9a17,0xf937f69793255f8c,0xd79c37fb37f35a37,0x80f237f79a27f5d5,0x30f3579353f80f3f,0xed6f595359480f3c,0x353059463f369353,0x59651f13637b3135,0x359651f369d37f31,0x59651f827f596389,0xb0f8d6f0a5793535,0x93f37f50a1e37f5b,0xa65900abb0f6957,0xf80a60a50a79830,0x300a59355f5059bb,23977998325]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := aC stop_W 38 [0x1037452abd169038,0x66d2169038452abd,0x90384566d2103745,0xbd5210374bbd5216,0x5c7452169035c84b,0x4652169038452103,0xd30f745216903098,0xd46521038452103,0xf7b0d452103098b,0x5bc21037452103e3,0xe03745210391e74,0x74523d210374521c,0xd9210374f5d52103,0x9c984652103c9845,0x45210b1d64521030,0x1d8d364521d8d037,0x3745a1e21037452,0x4521ab0374b1e521,0x34b09846521034b8,0x74652103ba845210,0x5218a038452103ba,0x31b845218a03746,0x3846510309746521,0x6192103746519210,4]
theorem stop_l_9_7 : af true stop_T 9 stop_d_9_7 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 1244 [0x7315935923ea060f,0xa060f147f047f303,0x230796f36ea2ea2e,0x660f0472ea25247f,0x60f3838383823759,0x1020106a034f0596,0x96f19ae5f6a59020,0x3505347f076a7308,0x359760f0376a447f,0x251059760f737b37,0x520315b9996f5359,0x597b10657573547f,0x137b37373597b735,0x9313136315923259,0x6372447f647f323b,0xf593334f597b7363,0x166f066f3655ffd4,0x847f747ff07fe07f,0x8f9303f98cb0f737,0x434f6aba3f3d91f0,0x7ad91f755f7ad91f,0x9838a47f947f143d,0x35080355d45d86a1,0x5085037b47f8747f,0xa96f3c9d47fc47f3,0xfe47f3017f7ab96f,0xc9319c93c4d7af47,0x7157f83881d81d6a,0xf179db0f8b9257f3,0x542f53d79457f357,0x7f30557f32937808,0x57f384d797829844,0xb0f83881d6a757f6,0x3542f085a3035a8d,0x542f2e4f796aca3f,0x375d65d86a198379,0x79399847f3a5d080,0x999217f117f3c96f,0x239879881d6a9931,0x2acd0f6212121621,0xb4eb42a42a19d34f,0xd19c919c9019f94e,0x190a57f957f91d91,0xfd57fc57fb57f195,0x12add0f195190e57,0x7f19091d199912a4,0x2add0f067f1929f5,0x99919990195a42a4,0xf190267f167f91d1,0x7f19391219139367,0x13919394039195f5,0x67f12467f119244f,0xf1939955f4e4f625,0xff57f867f767f667,0x9267f167fa57f957,0x9967f5391520139b,0xb9367f5396039b91,0xd96f26262621626,0x6690619643d96259,0x206219344f0360d9,0xe96f147010f5f190,0xfb67f195a67f1930,0x6251b55f50606121,0xb915dbf96f529029,0x1fb9d67f52c67f5,0x619544f6da3f696a,0x6e4f62f67f62e67f,0x6919d55fc55f7e4f,0xb177f697077f206f,0xf317fc76fb76f694,0xf377f277f19b9417,0xf677f577fb67f477,0x19eb0fb9877f777,0xf1950196a193f919,0xf977f1950677f577,0x9644f43ebeb0fa77,0x6f34eb4eb48c4eb1,0x77f3517f8c1a6f0a,0x9c9193d4d8cc77fb,0x9f77fe77fa1da1d1,0xfb0fb67f019087f2,0x7f196a1935a19019,0x77f19c67f01949a6,0xb1d4b1dfb0f877f7,0x387f287f394d187f,0x1d43b1dfb0fa1d19,0xf3a6f2a6f34b1d4b,0xa1d199919717f617,0x9e4f6390fa44f139,0x7f487f390f39065f,0x1212121239767658,0x9047212612121212,0x87f2392121212123,73068781722109942,0x887f1b3983802012,0x1ba87f0505987f07,0x5390101251039037,0x729029c87f52b87f,0xf12d87f13950e975,0x4f1340fd44f12e87,0xf340f39789165fae,0x7a87f197f097ff87,0x97f297f340f39789,0x9789789597f497f3,0x687f0c9487fce0fc,0x50c9887f1bc9f9c9,0x7fc950397f297fc9,0x4f2ace0f6a797f69,0xa12a265f7a2a1be4,0x9c983897f2a163d7,0xa97f838c1dc1d1b1,0xf9929998b9b97f37,0x79de0fa87f990c97,0xd1b99173dd97f2a1,0x9587fde0f99838c1,0x991b995a99787f09,0xa597f497f99b87f0,0x98379de4f2ade0f6,0xe5d8798c1d1b199,0x1901fb0f9e97f0c9,0x5754f0f9e5df97f0,0x47f1a7f0a7fca6f0,0xa7f3a7f2a7f02a49,0xa7f212e5d05a7f44,0xf92f9e5d72621056,0xf4a47f927f04a6f2,0x2a960f047a7f2897,0x49854f2a0f92a0f9,0x9292a02a0a7f5bc0,0xf192ab47f8a7fc94,0x7fc9549aa7f2a9a7,0xf549549549b77fe4,0xfea7fda7fca7fba7,0xbc20b7fbc960ffa7,0xc49ea3fc9bc21b7f,0x1b5f095fbc365f5b,0xf63b7f72b7fc9495,0x47fc954975b7f4b7,0x7b7f56b7f49c77ff,0x9bac9f92a0c9ed0f,0xb7fc919c949c949c,0x510ba954f2aed0f8,0xc95c9ba032a1a7f,0xab7f9b7f53599535,0x7f0d950cb7f3bb7f,0x902904929029fbdb,0xf5d0f5d0f5d691f2,0xd91d81d21d50f5d0,0xfb7fb40fd1dc1da1,0xa9264f04c04c0c7f,0x56465f54c04c0f98,0x7f45d80819087a7f,0x5c983c7f2c7fc91c,0x98696b7fa27f7a6f,0x519a95a9d1d5a981,0x7fb40f8b96578519,0x4fa9fa3f873f4c4c,0xa7f54c84c5c7f836,0xf6c7f55d8a981982,0x9b7f5ba7f8c7f7c7,0x9a98519d1da98198,2342111217]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := aC stop_W 38 [0x103cb74652103ca8,0x374639521038462,0x6439521037639521,0x6521037a83952103,0x1037a66521037a74,0x98452103f30f752,0x521ac0374521ac03,0xb845210309a0d84,0x2d10309845210309,0x45210309e8d8452d,0xea0374521ea03098,0x4521030953d84521,0x10309845210353d7,0x210309b8d812d452,0x3745f1d210309845,0x9210309845f1d210,0x984192103097451,0x10309ca8fc452103,0xb745210309cb8452,0x2103d0e74210309c,0x1037452115d03745,0x52103040f745cbd2,0x8d037452101e0374,0x4140f52103745210,296908361783]
theorem stop_l_9_8 : af true stop_T 9 stop_d_9_8 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 1179 [0x19c919f940190c0f,0xb0c0f0a919a9ac7f,0xf53456019464f03e,0x9519519537b7f8a6,0x849519cc7f5bc7f1,0x902f0902f791fa95,0x580819080aa564f0,0xfe1d06585aa08198,0x64f0da0daec7fdc7,0x7f5da0da0f980a96,0xfa6f5a90da0da83a,0xf0d7fc9fc7fb47f8,0x8ab7fca7f5c981d7,0xf8e77fb57f19157f,0x195a985a95a95a97,0xda3d7fe1d506d195,0xda0da0a9764f0da0,0xf0b6f5a94a7f5da0,0xf7d7f6d7f5d7f4d7,0x5a95a95a9bb7fda7,0xe1d8d7f7e1db906d,0xf5daa90b3f973fda,0x78da295f7da27565,0x7f717b27f59a6fa9,0x5719a9f77fc57f9d,0x3fdaad7fe1dbc7f7,0xa665f5daa91b3fa7,0x27f5aa6fa97bd7fd,0xbc7fa9dd7fcd7f7c,0xf19c919f94019f1d,0xf1d0a919a9195ed7,0x6d456019864f03eb,0xf3ea7f1b6f530191,0x5195195b97f19257,0xf1d506d1959c7f19,0xe7ffd7f1916d019,0x16df1da906d9c7f5,0x7f5609b964f016d0,0xb7ffa7f2b6f59b5a,0x73f6f1db959b59bc,0xf9b765f569b2b3fb,0x25e31f9bd27f5ba6,0x1fa95aa1e7f51515,0x5aa701e2f01e2fe3,0x2901025a570f5aa7,0x570f2940db7f290,0x6f0193e7f0992e7f,0xf4e7f02a4357fab,0x725a215e7f25a257,0x457fe27f03b6f262,0x46e7fdb7f2d97f4,0x8e7f9905b7e7fd91,0x93dd25fae7f9e7f0,0xe7fce7fd9be7f190,0x940fb2902905a02d,0x79479bb6f05ad92,0x2905bfe7fd91ee7f,0xf7fd9190ba546f0,0x7f64d54d01f7f990,0x2a790490d93f7f2f,0x929311f4f7f0187f,0x35f7f293a291f7f9,0x6f7f295a29311f29,0x91c3cb6f29992999,0xf7f29197f7f293a2,0x49227f0990d94908,0x7f990109f7fd9190,0x7f0990bf7fd930af,0x4d54d29129080fcf,0xf7fdf7f29af7f996,0x293a293a029080fe,0xeb6fdb6fff7f2919,0x8f29287f2a657f,0x229129229129080f,0xd2926d2926d9926d,0x993a4964d54d2926,0x8f6296108f7293a,0x9929f46fe46f3a72,0x8f3a387f757ff27f,0x508fd960408f2930,0x19708f608f09905b,0x19df7f5f7f0d9290,0x98fb6f0d9780808f,0x27908f690f708081,0xf719a9a08f71717,0xda970981f0981f69,0x29fd0f7a97d5d095,0x729808f192932f7f,0xb08f190c6f29fd0f,0x294929c08f192999,0x8fd08f0990d970aa,0xef7f030d9290a9e0,0x31c6f0d9f08f1906,0xf7f3f7f29a60f190,0xff08f192978019b,0x2c6f018f299929a6,0xf82980aa19298198,0xf29b62fa60f29118,0x2928129229129b62,0xf218f717aa8b62f7,0x9719aa7137f295b6,0xd6e7f0605b318f74,0x296906929a4d06b3,0x962979819a95308f,0x8f418f5b7829860b,0x5a9a05a809a09a51,0x5f7902dfe4f002d0,0x9618f65d80819086,0x6f79998818f718f9,0x37f79817f6e6f06b,0xd5708f918fa98192,0x5b12d8019019a9d1,0xf4f7fee7f4e7f02d,0xd1da9008fcf7f8f7,0x5b118f8c08f19819,0x93b3fd73f02db18f,0x8a9819802dc18f8a,0x9f18fe18fd18f75d,0x40aa12d8028fa981,0x671f0aa019293029,0x19099128f197b6f0,0x97c0f70709b19aa0,0xf228f1999195a401,0x7c0f0a9197949e08,0x408f293b4d060460,0x9a7c0f318f729195,0x3917f08b6f791903,0x328f0990cc190195,0xc29190290290cca9,0x58198337f9b6f0c,0x28fa5d0cc19012d8,0x912d8aa628f528f4,0xcc81905290290cca,0x8190802e2f02e2f,0x2626262616268198,0x236771f625903c6f,0xa65f2f4f66a59286,0x728f358535c6f86a,0xa36c17f38c6f6ab9,0x62010606f31fb96,0x28f0105c6f8a9602,0xa9b9537f09c6f188,0x8f51515206041fb9,0xa60606041fb9aa92,0x40d2141fb9aab95a,0x195b28f21a28f192,0x694646941930ac6f,0x11f4111f43111f64,0xf43c62f241424141,0xf1951974c62f4c62,0xf419d17f3dc6fc28,0xf51925103563f871,0x3f971f4197191d28,0x9119019102010366,0x1971930ec6fe28f1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := aC stop_W 25 [0x9521064495192107,0x3749c5192103844,0x3b5192103849c521,0x3297451921032984,0x4fa5192103845210,0x2103cb74fa521037,0x1e7fc51921037519,0x52104d0374521032,0x1e0374521039bd74,0x3745211c03745213,0x103cbca74526d210,0x37452185d03cb852,0x6d103cb8452185d0,0x745213c03cb84525,0xd2103cb845213c03,0x4595d210374595]
theorem stop_l_9_9 : af true stop_T 9 stop_d_9_9 := aj (nl := 1272) (nx := stop_x_8) (aD stop_P_9 898 [0xf78d94f6b3ff73f6,0x8b65f4f4f6786f28,0x38f038f7706f9b5f,0x37ff17fae6ffc6f1,0xd438f7338f6238f6,0x18f4c7ffb7f87822,0x6722d7538f6b18f4,0xf638f75b66a0f75b,0x4f7b3f083f6786a0,0x2dc65f5f4f622de9,0xe6f0d6f806fab5f2,0x8f6738f737f027fb,0x518f0c7f22d76783,0x75b66a0f767938f6,0x70ff28f7070f676,0x5f4a28f94f8b3f4a,0x9b38fa38f78047d6,0xb3f09690c38f9a00,0x8c18f5c7f0407695,0x64297d38f485a4f0,0x24a24a070f7064a0,0x38f2837f01d6f24a,0x950674764a27471e,0x780a4f0969038f76,0x5f6f4f097091a38f,0x6976909f38f696e6,0x7f87093048f72d6f,0x69d18f618f6c7f1c,0xb697093763f7148f,0x4b248f7569b90974,0xf865b3f348f09609,0x698506f09548f448,0xb7b9648f50969609,0x781a4f094b138f74,0xf7f4f09709dcb38f,0xf097869780969f65,0x8f7937f6909693d6,0x7c7f2c7f87095c74,0xf7e975c7e18f718f,0xa48f2948fdc4b848,0x48fc48fb48f5c7dc,0x77f571d69e9606fd,0xb3f69dc4b7e97b91,0xf4fdc5cdc2a4f5c9,0x906f695c7e9075f8,0x7a37f71dc56fb56f,0xc7f3c7f5c769e969,0xf7e97e9f18f818f8,0x32d160f438f8160,0x8032d8083a4f032d,0x8f048fa06f865a4f,0xf8698b37f04d6f74,0x28f918f878a9506,0x8b987019a98198a9,0x4a4f032d032d160f,0x98190820102010a9,0xf8c37f05d6fb06fa,0x819818606f010e48,0x819a97a97708fa9,0xfb9a950a1f7a9819,0x703e2f03e2f570a1,0x51fb912d58578080,0x2906060606638f7,0x90295848f248f729,0x65058ff48fb9a902,0x6d6f26262626162,0x92596236a71f6259,0x3236175f563aa4f5,0x135f0d49c06f158f,0x9128f53635f0d3b9,0x1c06f192196221fb,0x19036221f1954919,0x626195309d6fdb5f,0x590ad6f262626261,0x6362596236921f62,0x275f9f4f63ca4f59,0x358f2f06f258f323,0x76f3b97b3561d137,0x7f36d37f61d976f8,0x19643d94b9228fac,0x9da4f0360d966906,0xf1f06f3119020621,0x9709be08f1930bd6,0x619565b9058f5b91,0x452902906069d1f,0x7558f458f065270f,0xa658f070fa0270f,0xa2fa2270f4009070,0xcd6f2fa621758f2f,0xc52f5472747e37f0,0xf5db0a50a51458f5,0xa52d0a0900973858,0xa700a6097530360,0x428f5758087300a0,0xa50aec558f5db757,0x609db7542d958f50,0x975808700906090,0xdb757528f5750ca0,0xec2b58fec2a58fec,0xc42dfa4fecab3f0a,0x58f42d7897375f5e,0x1d116fe58fd58fc,0x5f0a42d78970a539,0xa501d316f216f0c,0x328fcc7f542d7897,0x770f5897897628f,0x770f8195958f858f,0x70f80aa585829029,0x1020104e2f04e2f7,0x10f58f8081908020,0xf37f0fd6f18116f0,0x907aa197aa507198,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9)
theorem stop_l_9 : af true stop_T 9 stop_d_9 := (ag (ag (ag (ag (ag (ag (ag (ag (ag stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9)
def stop_x_9 := ae stop_d_9
theorem stop_n_9 : 339 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[16,26,18,9,14,25,43,56,15,10,4,54,48,49,50,276],[30,940,1048,1049,324,47,1145,1195,63]]
def stop_d_10 : List (List Nat) := aC stop_W 25 [0x1031a745230d1037,0x2103745821037452,0x3745210389749a5,0x452103c1d76c4521,0x21034a7457b21037,0x5210374521703745,0x3b9745210399745b,0x3745216903745210,0x52103c97b0d45210,0x5210374521034b74,0x2103745210309746,0x745210381d771d45,0xc452103745192103,0x103cb7452103ca7f,1106]
theorem stop_l_10 : af true stop_T 10 stop_d_10 := aj (nl := 339) (nx := stop_x_9) (aD stop_P_10 1036 [0x863f050290290290,0x91b63fa63f963f,0x63fe63fd63fc63f3,0x73f273f173f073ff,0x3f473f35360241f3,0xf3773f09673f3557,0x9a73f3973f09873,0x609241fb73f09131,0x3e73fd73fc73f290,0x3f183f083ff73f09,0xf583f483f3383f28,0xf983f883f783f683,0x73f29321fb83fa83,0x83fd83f7c83f295c,0x93f573f303f83fe,0x93f393f293f193f0,0x93f793f693f593f4,0x3b93fa93f993f768,0xf93fe93fd93fc93f,0x3a3f2a3f1a3f0a3f,0x3f36a3f5a3f4a3f1,0x3faa3f9a3f8a3f7a,0xa3f3898929b21fba,0x3f0b3f4fa3fea3fd,0x3b3f873f402b3f1b,0xb3f6b3f5b3f4b3f0,0x35c93f4538b3f437,0xb3f6bb3fab3f9b3f,0xf1fb3feb3fdb3f4c,0x9893c21f1c3f30c3,0xc3f0302c3f673f32,0xf93f5c3f3534c3f3,0x3f1317c3f6c3f365,0xd73f29c21f9c3f8c,0xfcc3fbc3fac3f389,0xf0d3ffc3fec3fdc3,0xf4d3f3d3f2d3f1d3,0xf8d3f7d3f6d3f5d3,0x9341fbd3fad3f9d3,0x3f31291c83fe73f2,0x3ffd3fed3fdd3fcd,0xe3f802e3f11e3f0e,0xf6e3f5e3f154e3f3,0x19a73f31d21f7e3,0xf9e3f3538e3f1903,0x3ae3f196c3f357a3,0x9d21f6be3f191c3f,0xe3fde3fce3f31612,0x1921f3f0f3ffe3fe,0x2192193f3f2f3f32,0x94f3f0609d83f70,0xce3fcd3fac3fda3f,0x3f6f3f5f3f070707,0xaf3f9f3f8f3f017f,0xcf3f840f361fbf3f,0x3f07573fef3fdf3f,0x4f204f104f004fff,0x4f604f504f404f30,0xfa04f1904f804f70,0x840f361fc04fb04,0xc3fea3f840f7f73f,0xd04f507de3fdd3fb,0x4f7014ff04fe04f0,0x1f414f314f214f11,0x4f614f514f120f42,0xf120f083f0673f71,0xcc3ffa3f120f5193,0xf5b9a999ee3fed3f,0x4fc14fb14fa14,0x24f1f14fe14fd14f,0xfd04f05224f124f0,0x5524f424fa999324,0x924f824f724f624f,0xd24fc24fb24fa24f,0xf293f090f24fe24f,0x290609dc3f409680,0xffd3f09134f034f0,0x34f4680f324f0fe3,0x434f680f334f0502,0x34f4634f0b94534f,0x934f64b901834f07,0xfa99959873f4a34f,0x4f4c34fb34f39421,0x41e34fd34f403940,0x3f059b9044ff34f1,0xf4593959393f3918,0x390f3f0e3f59ec3,0x244f144fa999e04f,0xf544f444f439344f,0x44f844f744f39644,0x44f06b44f0a44f49,0x9d44f010421f05c,0x3f0b3f09930f493f,0xf144f01f3f1e3ffc,0xf054ff44fe44f930,0xf454f354f254f154,0x54f654fc9c01f554,0xf49283f0c9a73f27,0xd3f4b3fc949c9593,0xf2954f854f491210,0x4fa54fe14f249804,0x90d54fc54fd34fb5,82277839427096324,0x902121f54fe54f49,0x1d3f5b3f198693f0,0x64f164f801064f06,0xf564f464f364f152,0xf1c01f16664f1851,0x51f964f864f15764,0x98793f19383f0198,0xf014f082d3f6b3f1,0xfa64f8101344f524,0xd64f069c64f01b64,0x4f05f64f0296e64f,0x93f090c01f174f07,0x13d3f7b3f09140f8,0x1374f274f140f102,0x483fc63f6541f212,0x93f464d3f46993f7,0x3f3e3f574f474f6c,0x444f4724f624f72f,0x4f40774f674fe44f,0xf164fe54f0874f40,0xa74fd9d97274fa64,0x74fd74fc74f4b74f,0x4f1184f084ff74fe,0xf584f4484f384f28,0xf784f684f040f641,0xf004f984ff93f884,0xd84fc84fb84f0a84,0x1094ff84fe84fd97,0x641f394f294f194f,0x40f7583fd63f040f,0xf3f4e3f5d3f8b3f0,0x4f234f924f824f73,0x4ff54ff44f644f54,0x494fd9374fb64f26,0x894f794f694f594f,0x3fe63f19741f994f,0xf166d3fab3f19768,0x744f434fa24f7a94,0x4f17170b94f1054f,0x94f862841fd94fc9,0x208804f2687a3f2e,0xa4f8f84f21f94f80,0x841f51a4f8584f20,0x91f7783ff63f391f,0xb24f7287d3fbb3f3,0x7282154f844f534f,0xa4f2a4f6a0f28271,0xa3f883f073f520f3,0x25a4f4a4f520f798,0x8d3fcb3f520f6c3f,0x14f2114f8f3f7921,0x28a4f7a4f06a4fe,0x254f944f634fc24f,0x4f2aa4f9a4f79212,0x494fb74fa74f79f8,0xf169e9212791594f,0x173f19941fe92ca4,0x9d3f41989a3f983f,0x14f9f3f8da4f1619,0xea4f1354f4d24f2,0xa4ffa4f158694f48,99278141484111516,0x16a0f152b4f1b4f1,0x3fa83f273f19951f,0x3f8ad3fdb3f198aa,0x4f734fe24f314faf,0x794fc74f81454fa4,0xb4f64693b4f1b01f,0xf4a30f1c3f45b4f4,0x4f7b4f0406b4fd34,0x84f4ab4f9b4f548b,0x30f696a0fe921f95,0xff9ba3fb83f373fa,0xf3ff9212bd3f4a30,0x12554f4f24f414fb,0x994f894fd74f4f92,254730474002]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := ae stop_d_10
theorem stop_n_10 : 25 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[54,56,408,872,873,874,875,876,877]]
def stop_d_11 : List (List Nat) := aC stop_W 1 [72486966]
theorem stop_l_11 : af true stop_T 11 stop_d_11 := aj (nl := 25) (nx := stop_x_10) (aD stop_P_11 30 [0xf1e63f8760154302,0xf273f173f073ff63,0xf673f573f473f373,0xfa73f973f873f773,0xfe73fd73fc73fb73,8650611]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
theorem stop_L : bj true stop_R stop_T 12 := aq stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 1098878175581825760
def wit : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.or, [0,5]⟩, ⟨.or, [1,3]⟩, ⟨.and, [6,2]⟩, ⟨.or, [9,3]⟩, ⟨.or, [9,7]⟩, ⟨.and, [2,4]⟩, ⟨.and, [12,5]⟩, ⟨.not, [11]⟩, ⟨.or, [13,14]⟩, ⟨.and, [15,8]⟩, ⟨.or, [10,4]⟩, ⟨.not, [16]⟩, ⟨.and, [18,17]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 16) (p1 := 18) (p2 := 19) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change bj true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127817__k14

theorem PEqualNP.Outside.V_meta_127817__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098878175581825760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098878175581825760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127817__k14.upper, PEqualNP.Outside.V_meta_127817__k14.lower⟩
