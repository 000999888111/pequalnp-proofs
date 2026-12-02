import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127733__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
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
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xffff0000ffff0000ffff0000ffff0000
def w4:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w7:=0x30303030303030303030303030303030
def w8:=0x10101010101010101010101010101010
def w9:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w10:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w11:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w12:=0x50505050505050505050505050505050
def w13:=0xeeeeeeee00000000eeeeeeee
def w14:=0xeeeeeeee00000000eeeeeeee00000000
def w15:=0xee00ee00ee00ee00ee00ee00ee00ee
def w16:=0xf0f00000f0f00000f0f00000f0f00000
def w17:=0xbabababababababababababababababa
def w18:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w19:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w20:=0xffffffff30303030ffffffff30303030
def w21:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w22:=0xef00ef00ef00ef00ef00ef00ef00ef00
def w23:=0xeeee0000eeee0000eeee0000eeee0000
def w24:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w25:=0x11110000111100001111000011110000
def w26:=0xffccffccffccffccffccffccffccffcc
def w27:=0xfefeeeeefefeeeeefefeeeeefefeeeee
def w28:=0xcfcfcfcf00000000cfcfcfcf00000000
def w29:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w30:=0x33330000333300003333000033330000
def w31:=0x30300000303000003030000030300000
def w32:=0xefefefef00000000efefefef00000000
def w33:=0x44444444444444444444444444444444
def w34:=0xff10ff10ff10ff10ff10ff10ff10ff10
def w35:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w36:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w37:=0xffffffff10101010ffffffff10101010
def w38:=0x32322222323222223232222232322222
def w39:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w40:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w41:=0xefefaaaaefefaaaaefefaaaaefefaaaa
def w42:=0xfafafafafafafafafafafafafafafafa
def w43:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w44:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w45:=0xe0eeeee0e0eeeee0e0eeeee0e0eeeee
def w46:=0xbabaaaaababaaaaababaaaaababaaaaa
def w47:=0xe0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0
def w48:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w49:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w50:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w51:=0x10105050101050501010505010105050
def w52:=0x54544444545444445454444454544444
def w53:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w54:=0x50500000505000005050000050500000
def w55:=0x55550000555500005555000055550000
def w56:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w57:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w58:=0xdcdcccccdcdcccccdcdcccccdcdccccc
def w59:=0xe0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0
def w60:=0xee00ff00ee00ff00ee00ff00ee00ff00
def w61:=0xff000000ff000000ff000000ff000000
def w62:=0x22222222222222222222222222222222
def w63:=0x54545454545454545454545454545454
def w64:=0x88888888888888888888888888888888
def w65:=0xf000f000f000f000f000f000f000f000
def w66:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w67:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w68:=0xffcc0000ffcc0000ffcc0000ffcc
def w69:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w70:=0xf000f000f000f000f000f000f000f00
def w71:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w72:=0x10100000101000001010000010100000
def w73:=0x1010f0f01010f0f01010f0f01010f0f0
def w74:=0x1f1f00001f1f00001f1f00001f1f0000
def w75:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w76:=0x40404040404040404040404040404040
def w77:=0x55005500550055005500550055005500
def w78:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w79:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w80:=0xc8c88888c8c88888c8c88888c8c88888
def w81:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w82:=0xefef0000efef0000efef0000efef0000
def w83:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w84:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w85:=0xfefeeeee00000000fefeeeee
def w86:=0xfff00000fff00000fff00000fff0
def w87:=0xa000a000a000a000a000a000a000a
def w88:=0x2020202020202020202020202020202
def w89:=0x3000300030003000300030003000300
def w90:=0x4044444040444440404444404044444
def w91:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w92:=0x55505550555055505550555055505550
def w93:=0xaeaeeeeeaeaeeeeeaeaeeeeeaeaeeeee
def w94:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w95:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w96:=0xcccc0000cccc0000cccc0000cccc0000
def w97:=0xe0e00000e0e00000e0e00000e0e00000
def w98:=0xee00aa00ee00aa00ee00aa00ee00aa00
def w99:=0xeeeeaaaa00000000eeeeaaaa00000000
def w100:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w101:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w102:=0xf4f44444f4f44444f4f44444f4f44444
def w103:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w104:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w105:=0xfe00ee00fe00ee00fe00ee00fe00ee00
def w106:=0xfefefefefefefefefefefefefefefefe
def w107:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w108:=0xffffffff11110000ffffffff11110000
def w109:=0xefefaaaa00000000efefaaaa
def w110:=0x300030003000300030003000300030
def w111:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w112:=0xef00aa00ef00aa00ef00aa00ef00aa
def w113:=0xf000f000f000f000f000f000f000f0
def w114:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w115:=0xfe00ee00fe00ee00fe00ee00fe00ee
def w116:=0x2aa02aa02aa02aa02aa02aa02aa02aa
def w117:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w118:=0xfff00000fff00000fff00000fff0000
def w119:=0x11001100110011001100110011001100
def w120:=0x15150000151500001515000015150000
def w121:=0x30003000300030003000300030003000
def w122:=0x3030f0f03030f0f03030f0f03030f0f0
def w123:=0x30f030f030f030f030f030f030f030f0
def w124:=0x32323232323232323232323232323232
def w125:=0x33003300330033003300330033003300
def w126:=0x33303330333033303330333033303330
def w127:=0x33ff000033ff000033ff000033ff0000
def w128:=0x36366666363666663636666636366666
def w129:=0x3f3f00003f3f00003f3f00003f3f0000
def w130:=0x40405050404050504040505040405050
def w131:=0x54445444544454445444544454445444
def w132:=0x70707070707070707070707070707070
def w133:=0x74744444747444447474444474744444
def w134:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w135:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w136:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w137:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w138:=0xafaf0000afaf0000afaf0000afaf0000
def w139:=0xb0b00000b0b00000b0b00000b0b00000
def w140:=0xb0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0
def w141:=0xbaba0000baba0000baba0000baba0000
def w142:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w143:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w144:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w145:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w146:=0xcececececececececececececececece
def w147:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w148:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w149:=0xeaea0000eaea0000eaea0000eaea0000
def w150:=0xecececececececececececececececec
def w151:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w152:=0xeeeeffff00000000eeeeffff00000000
def w153:=0xefefccccefefccccefefccccefefcccc
def w154:=0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
def w155:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w156:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w157:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w158:=0xfeeefeeefeeefeeefeeefeeefeeefeee
def w159:=0xfefeeeee00000000fefeeeee00000000
def w160:=0xff11ff00ff11ff00ff11ff00ff11ff00
def w161:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w162:=0xffccccccffccccccffccccccffcccccc
def w163:=0xfff00030fff00030fff00030fff00030
def s1_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,10,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w132,w2],[1,3,2]),([w91,w0],[1,3,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w36,w2,w0],[1,5,7,3,2,0]),([w12,w2,w0],[1,8,2]),([w64,w2,w0],[2,4,3,5,1,0]),([w33,w2,w0],[2,6,1])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w1,w2,w0],[9,10,6,7,4,8,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w48,w0],[1,2]),([w1,w57],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w1,w21,w0],[1,2,3,4,6,0]),([w7,w1,w0],[1,5,3]),([w1,w6,w0],[3,4,1]),([w33,w1,w0],[3,4,7,2,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w1,w2,w0],[1,2,4,6,8,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w1,w2,w0],[1,2,4,3])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x1ada1ada1ada1ada1ada1ada1ada1ada
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=8) s4_B s2_B s2_L rfl,mkSlice (w:=2) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (1,[(3,0,1)]))) (RL (1,[(0,1,2),(1,3,0)]))) (RN (RN (RL (0,[])) (RL (1,[(3,1,2)]))) (RL (1,[(0,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(3,0,2)]))) (RL (0,[(0,0,2),(3,3,1)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(0,0,1)])))))
def s4_t : Tabs := (11,17,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (4,0)) (RL (1,2))) (RL (6,2))) (RN (RL (7,5)) (RL (7,2)))) (RN (RN (RL (6,14)) (RL (3,2))) (RN (RL (7,15)) (RL (3,8))))) (RN (RN (RN (RL (12,14)) (RL (12,8))) (RN (RL (11,15)) (RL (1,5)))) (RN (RN (RL (1,0)) (RL (11,14))) (RN (RL (4,5)) (RL (3,5)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w21,w48,w0,w4],[3,8,1,2,6,5,22,18]),([w1,w79,w0,w4],[4,2,7,1,8,3,10,18,20]),([w75,w2,w0,w4],[4,1,2,3,6,9,10,18,19,23]),([w1,w94,w0,w4],[5,4,6,1,7,3,18,19]),([w2,w48,w0,w4],[4,1,6,5,3,22,18]),([w75,w21,w0,w4],[3,8,10,5,15,9,2,23,18])]
noncomputable def s4_D3:=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w1,w21,w2,w0,w4],[4,7,1,18,24,8,2,21,0]),([w64,w1,w2,w0,w4],[1,6,3,7,2,11,5,17,4,25]),([w33,w1,w2,w0,w4],[1,3,6,7,9,5,2,4,18,26]),([w12,w1,w2,w0,w4],[5,7,2,3,6,14,8,1,4,13]),([w44,w1,w2,w0,w4],[4,7,11,1,5,8,3,2,10,21,18,19]),([w1,w21,w0,w4],[4,3,2,5,1,8,7,24,16,18,21,0]),([w36,w1,w2,w0,w4],[2,7,5,3,1,8,6,12,4,9,10]),([w18,w1,w2,w0,w4],[2,7,5,1,8,4,6,13,3,9,10,18,20,19,0]),([w7,w1,w0,w4],[4,3,8,28,5,9,2,6,1,7,18,21,27]),([w1,w2,w0,w42,w4],[2,7,5,6,8,14,12,4,3,1,18,20,19,0])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0:=[([w1,w2,w0,w4],[4,19,5,1,6,2,18,8,20,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,8,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w81,w0],[1,2]),([w2,w9],[1,6])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w36,w2,w0],[1,4,3]),([w12,w2,w0],[1,4,2,7,0]),([w2,w6,w0],[3,5,1,6,2,0]),([w62,w2,w0],[7,3,1])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w1,w2,w0],[2,5,4,8,3,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,8,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w1,w21],[1,3,2])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w1,w21,w0],[1,6,3,2,5]),([w44,w1,w2],[1,4,0]),([w7,w1,w0],[1,6,0]),([w1,w21],[1,8,2,3]),([w1,w21,w2],[1,4,7,5,2])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w1,w2,w0],[1,2,5,4,6,3,7,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x1af01af01af01af01af01af01af01af0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s7_B s5_B s5_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,mkSlice (w:=8) s7_B s2_B s2_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,1),(0,3,2)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,1)]))) (RL (0,[(1,0,1)]))))
def s7_t : Tabs := (6,13,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (12,14)) (RL (9,10))) (RN (RL (9,1)) (RL (7,3)))) (RN (RN (RL (12,13)) (RL (5,0))) (RL (9,8)))) (RN (RN (RN (RL (4,0)) (RL (4,1))) (RL (6,14))) (RN (RN (RL (5,1)) (RL (6,2))) (RL (5,13))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w1,w2,w0,w156],[1,3,2,6,5,4,18])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w12,w1,w2,w0,w4],[5,6,1,7,4,3,2,9,11,13,14,15]),([w36,w1,w2,w0,w4],[5,1,6,8,7,2,3,4,9,10,12,14,15]),([w18,w1,w2,w0,w4],[8,1,5,3,2,6,7,4,19,11,14]),([w1,w2,w0,w42,w4],[1,6,5,3,4,17,10,7,2,14,16,0])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w1,w2,w0,w4],[7,15,2,5,6,16,3,1,4,14,0])]
noncomputable def s7_D5:=(BL s7_G5x0)
theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,5,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w1,w79],[1,2]),([w135,w2],[1,2])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w44,w1,w2],[1,2,5,3,0]),([w1,w21,w2],[1,2,4]),([w36,w1,w2],[3,4,2]),([w18,w1,w2],[3,4,1,5,0])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w1,w2,w0],[1,2,3,4,5,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x1adaf0f01adaf0f01adaf0f01adaf0f0
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,16,17),(1,21,23),(2,0,4),(3,22,30),(4,1,17)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1,2,4]),(0x88888888888888888888888888888888,4,[2,4,3]),(0x33003300330033003300330033003300,4,[2,0,4]),(0x330033003300330033003300330033,4,[2,0,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,4,[0,2,4])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s9_B s4_B s4_L rfl,mkSlice (w:=8) s9_B s7_B s7_L rfl,mkSlice (w:=1) s9_B s1_B s1_L rfl,mkSlice (w:=3) s9_B s8_B s8_L rfl,mkSlice (w:=8) s9_B s6_B s6_L rfl,mkSlice (w:=0) s9_B s6_B s6_L rfl,mkSlice (w:=10) s9_B s5_B s5_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,2)]))) (RL (0,[(0,2,3)]))) (RN (RL (5,[])) (RL (0,[(3,1,2)])))) (RN (RN (RL (2,[])) (RL (0,[(0,1,3)]))) (RN (RL (1,[(3,1,2)])) (RL (0,[(2,0,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,0,2)]))) (RL (6,[]))) (RN (RL (2,[(0,0,1)])) (RL (0,[(0,1,2)])))) (RN (RN (RL (1,[])) (RL (0,[(0,2,3),(3,1,2)]))) (RN (RL (0,[])) (RL (1,[(2,0,2)]))))))
def s9_t : Tabs := (18,18,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RL (14,30)) (RL (7,3))) (RL (6,2))) (RN (RL (17,16)) (RL (23,31)))) (RN (RN (RL (28,30)) (RL (12,8))) (RN (RL (4,0)) (RL (25,9))))) (RN (RN (RN (RN (RL (17,1)) (RL (14,10))) (RL (23,21))) (RN (RL (22,30)) (RL (19,18)))) (RN (RN (RL (5,21)) (RL (28,29))) (RN (RL (20,21)) (RL (25,24)))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w18,w36,w2,w0,w4,w3],[4,3,15,10,5,7,19,16,8,12,11]),([w36,w1,w21,w0,w4,w3],[6,2,1,3,10,13,4,7,19,8,11]),([w18,w1,w21,w0,w4,w3],[6,4,1,2,19,3,7,5,11,24,20]),([w7,w1,w65,w0,w3],[5,2,12,1,3,6,9,23,4,30,17,25,21,19]),([w18,w1,w79,w0,w4,w3],[6,4,3,2,1,19,7,5,11,24,20])]
noncomputable def s9_D5:=(BL s9_G5x0)
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
noncomputable def s9_G6x0:=[([w1,w2,w65,w0,w3],[23,1,21,9,3,27,12,5,2,22,0]),([w7,w1,w0,w4,w3],[19,4,25,5,9,31,8,1,6,2,20,21,0]),([w36,w1,w2,w0,w4,w3],[19,6,2,3,1,7,10,36,35,13,4,8,21,0]),([w18,w1,w2,w0,w4,w3],[19,4,7,34,2,3,33,21,5,8,1,20,0]),([w1,w21,w0,w4,w3],[20,5,7,1,2,32,3,8,6,19,21,23,0]),([w1,w95,w2,w0,w3],[20,19,1,18,14,29,6,8,2,22,28])]
noncomputable def s9_D6:=(BL s9_G6x0)
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LL s9_B s9_W s9_I5 s9_C6x0)
noncomputable def s9_G7x0:=[([w1,w2,w0,w4,w3],[5,22,10,7,4,26,19,3,8,1,14,6,9,2,20,0])]
noncomputable def s9_D7:=(BL s9_G7x0)
theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LL s9_B s9_W s9_I6 s9_C7x0)
theorem s9_L : LowN true s9_R s9_T 8 := lowSearchT s9_B s9_I7 48 (rfl)
def s10_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,7,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D0 : BTree StP := BL []
theorem s10_I0 : LevelNT true s10_T 0 s10_D0 := levelEmpty
noncomputable def s10_G1x0:=[([w146,w0],[1,3]),([w2,w101],[1,3,2])]
noncomputable def s10_D1:=(BL s10_G1x0)
theorem s10_C1x0 : K true s10_T s10_t 0 s10_D0 s10_G1x0 = true := rfl
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := (LL s10_B s10_W s10_I0 s10_C1x0)
noncomputable def s10_G2x0:=[([w18,w2,w0],[2,3,1,5,0]),([w2,w0,w42],[2,3,4]),([w2,w6,w0],[4,5,2]),([w62,w2,w0],[4,5,3,1,0])]
noncomputable def s10_D2:=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0:=[([w1,w2,w0],[1,2,6,4,7,0])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 63 (rfl)
def s11_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,9,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D0 : BTree StP := BL []
theorem s11_I0 : LevelNT true s11_T 0 s11_D0 := levelEmpty
noncomputable def s11_G1x0:=[([w6,w0],[1,3])]
noncomputable def s11_D1:=(BL s11_G1x0)
theorem s11_C1x0 : K true s11_T s11_t 0 s11_D0 s11_G1x0 = true := rfl
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := (LL s11_B s11_W s11_I0 s11_C1x0)
noncomputable def s11_G2x0:=[([w6,w0],[1,3,2,5]),([w2,w6,w0],[2,6,4]),([w1,w6,w0],[2,5,1]),([w62,w2,w0],[6,2,1,3,0]),([w33,w1,w0],[4,7,1,3,0])]
noncomputable def s11_D2:=(BL s11_G2x0)
set_option maxHeartbeats 0 in theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
noncomputable def s11_G3x0:=[([w1,w2,w0],[1,4,2,3,7,8,9,0])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 63 (rfl)
def s12_T : Nat := 0x7fa07fa07fa07fa07fa07fa07fa07fa
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s10_B s10_L rfl,mkSlice (w:=2) s12_B s11_B s11_L rfl,mkSlice (w:=0) s12_B s8_B s8_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(1,3,1)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,2)]))) (RL (0,[(1,0,2)]))))
def s12_t : Tabs := (6,14,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (1,0)) (RL (10,2))) (RN (RL (10,11)) (RL (8,12)))) (RN (RN (RL (9,13)) (RL (3,2))) (RL (3,11)))) (RN (RN (RN (RL (9,11)) (RL (9,0))) (RN (RL (4,0)) (RL (7,13)))) (RN (RN (RL (8,0)) (RL (5,12))) (RL (4,2))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w1,w2,w100,w4],[2,5,4,3,1,10,9,19,17,15])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0:=[([w78,w1,w2,w0,w4],[3,2,6,1,4,5,7,11,12,8,9,16,15]),([w50,w1,w2,w0,w4],[6,2,3,5,4,1,7,10,8,9,20,15,17,0]),([w1,w2,w0,w4,w66],[2,6,3,5,7,18,12,1,8,4,15]),([w77,w1,w2,w0,w4],[13,2,6,1,7,5,4,11,3,10,8,14,16,15])]
noncomputable def s12_D4:=(BL s12_G4x0)
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
noncomputable def s12_G5x0:=[([w1,w2,w0,w4],[1,15,6,4,3,17,5,2,7,16,0])]
noncomputable def s12_D5:=(BL s12_G5x0)
theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 5 (rfl)
def s13_T : Nat := 0xaffcaffcaffcaffcaffcaffcaffcaffc
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s10_B s10_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s13_D4:=(BL s13_G4x0)
theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 5 (rfl)
def s14_T : Nat := 0x2fe02fe02fe02fe02fe02fe02fe02fe
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s3_B s3_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 5 (rfl)
def s15_T : Nat := 0x1afa1afa1afa1afa1afa1afa1afa1afa
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s8_B s8_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D3 : BTree StP := BL []
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := levelEmpty
noncomputable def s15_G4x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s15_D4:=(BL s15_G4x0)
theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchT s15_B s15_I4 5 (rfl)
def s16_T : Nat := 0x2560256025602560256025602560256
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s2_B s2_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s16_D4:=(BL s16_G4x0)
theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchT s16_B s16_I4 5 (rfl)
def s17_T : Nat := 0x256fe5e0256fe5e0256fe5e0256fe5e
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,3,19)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[1,4,2,0]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,3,1]),(0xffff0000ffff0000ffff0000ffff,5,[3,1,0,2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,3,1,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xf000f000f000f000f000f000f000f00,3,[0,1,4])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s4_B s4_L rfl,mkSlice (w:=0) s17_B s12_B s12_L rfl,mkSlice (w:=16) s17_B s2_B s2_L rfl,mkSlice (w:=0) s17_B s13_B s13_L rfl,mkSlice (w:=8) s17_B s14_B s14_L rfl,mkSlice (w:=0) s17_B s15_B s15_L rfl,mkSlice (w:=16) s17_B s16_B s16_L rfl,mkSlice (w:=8) s17_B s3_B s3_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(1,0,2)]))) (RL (0,[(2,0,2)]))) (RN (RN (RL (1,[(3,2,3),(1,0,2)])) (RL (0,[(2,0,2),(1,4,1)]))) (RL (3,[(1,1,3)])))) (RN (RN (RN (RL (0,[])) (RL (1,[(3,2,3)]))) (RL (0,[(3,1,2)]))) (RN (RN (RL (1,[])) (RL (1,[(1,2,3)]))) (RL (0,[(1,0,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (1,[(1,0,2),(0,1,4)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (7,[])) (RL (4,[(1,1,2)]))) (RL (6,[])))) (RN (RN (RN (RL (0,[(0,2,3)])) (RL (4,[]))) (RL (2,[(1,0,1)]))) (RN (RL (3,[])) (RL (2,[(3,1,2)]))))))
def s17_t : Tabs := (23,30,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (25,29))) (RN (RL (1,0)) (RL (3,0)))) (RN (RN (RL (10,26)) (RL (18,19))) (RN (RL (1,5)) (RL (2,7))))) (RN (RN (RN (RL (13,5)) (RL (20,16))) (RN (RL (14,26)) (RL (12,28)))) (RN (RN (RL (3,5)) (RL (18,16))) (RL (4,5))))) (RN (RN (RN (RN (RL (3,19)) (RL (25,27))) (RN (RL (10,8)) (RL (9,8)))) (RN (RN (RL (17,19)) (RL (13,8))) (RN (RL (1,8)) (RL (3,7))))) (RN (RN (RN (RL (18,26)) (RL (12,5))) (RN (RL (4,0)) (RL (12,8)))) (RN (RN (RL (6,5)) (RL (25,26))) (RL (20,21)))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D2 : BTree StP := BL []
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := levelEmpty
noncomputable def s17_G3x0:=[([w1,w53,w11,w49],[8,3,14,2,16,1,6,4,10])]
noncomputable def s17_D3:=(BL s17_G3x0)
theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
noncomputable def s17_G4x0:=[([w18,w1,w11,w49,w3],[1,6,5,2,3,14,7,20,31]),([w35,w1,w0,w53,w11],[9,16,3,2,7,1,11,28,18,31]),([w35,w18,w1,w11,w3],[2,5,10,18,4,3,7,1,9,41]),([w18,w63,w11,w4,w3],[4,2,5,6,22,21,9,14,1,8,20]),([w1,w11,w49,w3],[1,6,14,16,3,5,42,2,52,40,0]),([w1,w0,w53,w106,w4],[4,3,21,8,6,9,11,13,12,23,1,10]),([w18,w56,w11,w4,w3],[9,4,2,7,5,1,8,14,6,20,10,19]),([w18,w1,w53,w11,w4],[4,2,5,1,7,8,22,20,10,31,34,0]),([w63,w1,w0,w53,w4],[4,3,13,6,5,8,1,9,22,11,34])]
noncomputable def s17_D4:=(BL s17_G4x0)
set_option maxHeartbeats 0 in theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
noncomputable def s17_G5x0:=[([w18,w1,w11,w4,w3],[1,4,5,6,2,7,8,3,10,31,35,33,0]),([w1,w0,w11,w106,w4,w3],[4,2,21,3,8,6,24,9,13,11,7,18,39,35,36,43,31,0]),([w18,w1,w2,w0,w49,w3],[1,5,6,12,2,3,15,14,17,29,19,31,37,0]),([w56,w1,w0,w11,w4,w3],[4,5,3,7,2,1,9,8,6,24,12,11,10,23,32,33,0]),([w88,w1,w0,w11,w4,w3],[4,2,21,3,8,1,9,25,12,11,7,10,23,45,36,35,31,43]),([w35,w1,w0,w11,w3],[46,8,9,5,3,7,10,4,18,2,17,11,36,40,41,0]),([w63,w1,w0,w11,w4,w3],[3,2,4,7,5,6,9,8,1,25,13,11,18,32,33,0]),([w18,w1,w2,w42,w4,w3],[1,4,6,2,3,13,17,32,15,16,12,19]),([w1,w0,w53,w11,w4],[8,4,26,5,3,7,2,1,31,10,16,34,48,0]),([w1,w2,w0,w49,w3],[42,1,15,6,12,17,5,51,2,37,38,50,0])]
noncomputable def s17_D5:=(BL s17_G5x0)
set_option maxHeartbeats 0 in theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
noncomputable def s17_G6x0:=[([w1,w0,w11,w4,w3],[31,8,3,1,47,5,9,7,6,4,2,11,10,33,0]),([w1,w2,w0,w42,w4,w3],[1,4,3,5,6,2,30,15,17,32,45,53,16,12,38,44,0]),([w18,w1,w2,w0,w4,w3],[31,3,1,15,6,5,4,49,39,2,13,19,12,0])]
noncomputable def s17_D6:=(BL s17_G6x0)
set_option maxHeartbeats 0 in theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_C6x0)
noncomputable def s17_G7x0:=[([w1,w2,w0,w4,w3],[9,1,12,3,4,5,33,17,37,6,2,15,44,27,38,7,32,0])]
noncomputable def s17_D7:=(BL s17_G7x0)
theorem s17_C7x0 : K true s17_T s17_t 6 s17_D6 s17_G7x0 = true := rfl
theorem s17_I7 : LevelNT true s17_T 7 s17_D7 := (LL s17_B s17_W s17_I6 s17_C7x0)
theorem s17_L : LowN true s17_R s17_T 8 := lowSearchT s17_B s17_I7 48 (rfl)
def s18_T : Nat := 0x6060606060606060606060606060606
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  intro s hs; cases hs
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s18_t : Tabs := (0,7,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D0 : BTree StP := BL []
theorem s18_I0 : LevelNT true s18_T 0 s18_D0 := levelEmpty
noncomputable def s18_G1x0:=[([w18,w44],[1,2]),([w42,w11],[1,2])]
noncomputable def s18_D1:=(BL s18_G1x0)
theorem s18_C1x0 : K true s18_T s18_t 0 s18_D0 s18_G1x0 = true := rfl
theorem s18_I1 : LevelNT true s18_T 1 s18_D1 := (LL s18_B s18_W s18_I0 s18_C1x0)
noncomputable def s18_G2x0:=[([w18,w2,w0],[4,1,2,5,3,0]),([w2,w0,w42],[4,5,2,1,3,0]),([w1,w0,w11],[1,2,3,6,0]),([w44,w1,w0],[1,2,3,5,0])]
noncomputable def s18_D2:=(BL s18_G2x0)
set_option maxHeartbeats 0 in theorem s18_C2x0 : K true s18_T s18_t 1 s18_D1 s18_G2x0 = true := rfl
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := (LL s18_B s18_W s18_I1 s18_C2x0)
noncomputable def s18_G3x0:=[([w1,w2,w0],[1,4,3,6,2,7,0])]
noncomputable def s18_D3:=(BL s18_G3x0)
theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearchT s18_B s18_I3 63 (rfl)
def s19_T : Nat := 0x6fe06fe06fe06fe06fe06fe06fe06fe
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3]),(0x33333333333333333333333333333333,3,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s3_B s3_L rfl,mkSlice (w:=0) s19_B s3_B s3_L rfl,mkSlice (w:=0) s19_B s8_B s8_L rfl,mkSlice (w:=8) s19_B s18_B s18_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s19_t : Tabs := (4,9,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RL (1,0)) (RL (4,0))) (RL (10,14))) (RN (RL (9,13)) (RL (2,0)))) (RN (RN (RL (9,11)) (RL (4,12))) (RN (RL (3,11)) (RL (10,11))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0:=[([w1,w2,w6,w0,w4],[3,4,6,5,9,10,2,1])]
noncomputable def s19_D4:=(BL s19_G4x0)
theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
noncomputable def s19_G5x0:=[([w1,w2,w0,w4],[1,13,7,12,3,5,8,6,2,4,10,11,0])]
noncomputable def s19_D5:=(BL s19_G5x0)
theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_C5x0)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 5 (rfl)
def s20_T : Nat := 0x35a035a035a035a035a035a035a035a
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0x55555555555555555555555555555555,4,[2,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s20_B s18_B s18_L rfl,mkSlice (w:=0) s20_B s11_B s11_L rfl,mkSlice (w:=0) s20_B s2_B s2_L rfl,mkSlice (w:=0) s20_B s3_B s3_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (3,[]))) (RN (RL (0,[])) (RL (0,[(1,0,2),(1,1,2)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(1,0,2)]))) (RN (RL (1,[])) (RL (0,[(1,1,2)])))))
def s20_t : Tabs := (8,14,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RL (8,10)) (RL (8,5))) (RN (RL (3,10)) (RL (9,12)))) (RN (RN (RL (4,0)) (RL (1,2))) (RL (4,2)))) (RN (RN (RN (RL (4,5)) (RL (8,0))) (RN (RL (4,12)) (RL (6,14)))) (RN (RN (RL (1,0)) (RL (3,2))) (RL (8,12))))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0:=[([w2,w0,w66,w24],[1,4,2,21,9,3,16]),([w70,w2,w0,w66],[1,3,4,5,9,10,7,12,2,16]),([w137,w2,w0,w4],[2,1,3,6,5,7,17,15])]
noncomputable def s20_D3:=(BL s20_G3x0)
set_option maxHeartbeats 0 in theorem s20_C3x0 : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_C3x0)
noncomputable def s20_G4x0:=[([w1,w2,w0,w4,w24],[4,1,2,6,8,22,3,19,18,0]),([w2,w0,w4,w66],[1,3,13,20,4,5,2,16,15,0]),([w70,w1,w2,w0,w4],[4,1,6,3,8,11,2,7,14,19,15,18,17,0])]
noncomputable def s20_D4:=(BL s20_G4x0)
set_option maxHeartbeats 0 in theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_C4x0)
noncomputable def s20_G5x0:=[([w1,w2,w0,w4],[4,17,3,10,15,8,1,2,6,5,18,19,0])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 5 (rfl)
def s21_T : Nat := 0xada0ada0ada0ada0ada0ada0ada0ada
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s2_B s2_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s21_D4:=(BL s21_G4x0)
theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchT s21_B s21_I4 5 (rfl)
def s22_T : Nat := 0x2ff02ff02ff02ff02ff02ff02ff02ff0
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,3,1])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s22_B s8_B s8_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s22_D4:=(BL s22_G4x0)
theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 5 (rfl)
def s23_T : Nat := 0xabfcabfcabfcabfcabfcabfcabfcabfc
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s11_B s11_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s23_D4:=(BL s23_G4x0)
theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
theorem s23_L : LowN true s23_R s23_T 5 := lowSearchT s23_B s23_I4 5 (rfl)
def s24_T : Nat := 0x3cafbc003cafbc003cafbc003cafbc
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,7,23)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0x55555555555555555555555555555555,6,[1,4,2,3]),(0x33333333333333333333333333333333,5,[2,0,3,4]),(0x55550000555500005555000055550000,4,[1,2,3]),(0x5050505050505050505050505050505,3,[1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,4,1,2]),(0xffff0000ffff0000ffff0000ffff,5,[0,1,3,2]),(0xff000000ff000000ff000000ff,4,[0,1,2])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s24_B s19_B s19_L rfl,mkSlice (w:=0) s24_B s20_B s20_L rfl,mkSlice (w:=0) s24_B s21_B s21_L rfl,mkSlice (w:=16) s24_B s18_B s18_L rfl,mkSlice (w:=0) s24_B s3_B s3_L rfl,mkSlice (w:=0) s24_B s22_B s22_L rfl,mkSlice (w:=0) s24_B s23_B s23_L rfl,mkSlice (w:=0) s24_B s1_B s1_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,1)]))) (RN (RL (0,[(1,0,2),(1,1,2)])) (RL (0,[(1,1,2)])))) (RN (RN (RL (3,[])) (RL (0,[(1,0,2),(1,1,2),(3,3,5)]))) (RL (0,[(1,0,2),(3,3,4)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(1,0,2),(1,1,2),(3,3,4),(2,5,6)]))) (RN (RL (3,[(1,0,2)])) (RL (0,[(2,1,2)])))) (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(2,0,2)]))) (RL (0,[(3,0,1)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(1,0,2)]))) (RN (RL (0,[])) (RL (0,[(1,1,2),(3,3,4)])))) (RN (RN (RL (0,[(1,0,2)])) (RL (1,[(2,0,3)]))) (RL (2,[(2,2,3)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,2),(1,1,2),(3,3,4)]))) (RL (1,[]))) (RN (RN (RL (6,[])) (RL (1,[(1,2,3)]))) (RL (1,[(1,0,3),(1,2,3)]))))))
def s24_t : Tabs := (27,27,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RN (RL (13,12)) (RL (10,14))) (RN (RL (10,6)) (RL (18,24)))) (RN (RN (RL (7,6)) (RL (10,12))) (RL (15,23)))) (RN (RN (RN (RL (8,24)) (RL (7,1))) (RN (RL (4,12)) (RL (8,6)))) (RN (RN (RL (21,23)) (RL (20,28))) (RL (8,0))))) (RN (RN (RN (RN (RL (18,26)) (RL (7,22))) (RN (RL (7,23)) (RL (13,29)))) (RN (RN (RL (2,6)) (RL (4,1))) (RL (2,0)))) (RN (RN (RN (RL (4,6)) (RL (3,1))) (RL (5,1))) (RN (RN (RL (19,23)) (RL (8,12))) (RL (18,16)))))),RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0:=[([w1,w0,w26,w163],[6,1,2,14,7,46,31])]
noncomputable def s24_D3:=(BL s24_G3x0)
theorem s24_C3x0 : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_C3x0)
noncomputable def s24_G4x0:=[([w71,w1,w26,w24,w3],[1,3,2,12,13,4,7,9,36,29]),([w1,w83,w26,w24,w3],[1,3,20,2,12,13,16,9,4,6,36]),([w35,w1,w0,w26,w3],[1,2,3,6,4,8,7,15,5,13,18,28]),([w1,w0,w107,w26,w3],[6,1,20,3,11,2,8,5,18,13,16,31]),([w86,w1,w0,w26,w24],[1,14,4,3,9,48,30,2]),([w1,w83,w4,w67,w3],[1,3,4,2,7,12,16,5,18,9,19,15,13]),([w68,w1,w0,w26,w24],[1,3,16,7,13,2,9,30,47,0])]
noncomputable def s24_D4:=(BL s24_G4x0)
set_option maxHeartbeats 0 in theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
noncomputable def s24_G5x0:=[([w71,w1,w2,w0,w4,w3],[1,3,10,4,2,11,5,12,6,22,19,39,37,28,31]),([w71,w1,w0,w4,w26,w3],[1,3,10,2,12,4,7,6,22,5,19,11,33,34,31,28,29,0]),([w1,w83,w0,w4,w26,w3],[1,3,10,2,12,20,16,22,5,6,4,15,34,33,31,28,0]),([w86,w1,w2,w0,w4,w24],[1,14,4,11,17,30,53,2,29,32,0])]
noncomputable def s24_G5x1:=[([w7,w1,w0,w4,w26,w3],[5,3,2,20,26,1,6,16,4,8,9,19,13,28,31,0]),([w110,w1,w0,w4,w26,w3],[1,3,6,20,2,8,16,12,4,5,18,9,19,15,13,38,33,30,0]),([w68,w1,w0,w4,w26],[38,6,1,12,3,10,30,7,2,16,9,23,40,41,0]),([w1,w2,w0,w4,w67,w3],[1,3,6,4,2,11,5,8,18,21,14,7,12,15,32,37,35]),([w1,w2,w0,w4,w107,w3],[1,6,14,10,3,5,11,29,8,19,4,31,0]),([w68,w1,w2,w0,w4,w26],[1,6,12,3,5,2,30,18,9,41,32,40])]
noncomputable def s24_G5x2:=[([w126,w1,w2,w0,w4,w3],[1,6,3,10,5,2,11,4,14,8,19,28,31]),([w1,w0,w26,w24,w3],[1,4,3,9,2,13,7,30,36,29,43,28,0]),([w1,w2,w0,w26,w24,w3],[1,3,9,2,13,11,5,36,21,27,28,23,30,29]),([w1,w0,w11,w4,w26,w3],[1,3,10,7,2,6,4,8,5,29,9,25,28,34,33,0]),([w1,w2,w145,w0,w4,w3],[5,6,2,15,1,8,4,7,29,18,9,35,32,28]),([w35,w1,w2,w0,w4,w3],[1,6,3,10,5,4,17,2,8,21,15,28,29,0]),([w1,w0,w4,w26,w67,w3],[1,3,6,4,2,8,7,5,18,9,12,11,13,38,33,29,30,0])]
noncomputable def s24_D5:=(BN (BL s24_G5x0) (BN (BL s24_G5x1) (BL s24_G5x2)))
set_option maxHeartbeats 0 in theorem s24_C5x0 : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s24_C5x1 : K true s24_T s24_t 4 s24_D4 s24_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s24_C5x2 : K true s24_T s24_t 4 s24_D4 s24_G5x2 = true := rfl
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LN (LL s24_B s24_W s24_I4 s24_C5x0) (LN (LL s24_B s24_W s24_I4 s24_C5x1) (LL s24_B s24_W s24_I4 s24_C5x2)))
noncomputable def s24_G6x0:=[([w1,w2,w0,w11,w4,w3],[5,2,10,3,7,6,15,44,28,17,8,11,45,4,29,31,35,32,0]),([w111,w1,w0,w4,w3],[30,49,8,17,10,3,1,28,4,14,2,11,15,50]),([w113,w1,w2,w0,w4,w3],[29,7,10,30,1,5,17,2,15,11,24,3,28,54,0]),([w1,w2,w0,w4,w24,w3],[30,1,7,14,10,3,17,52,24,11,51,29,28,32,0]),([w1,w0,w4,w26,w3],[30,34,8,10,1,12,2,4,3,33,9,29,28,32,0]),([w1,w2,w0,w4,w26,w3],[30,8,5,10,12,34,3,28,2,33,9,29,32,0]),([w7,w1,w2,w0,w4,w3],[29,11,10,1,2,5,3,6,14,28,8,4,16,17,32,35,31,42,0])]
noncomputable def s24_D6:=(BL s24_G6x0)
set_option maxHeartbeats 0 in theorem s24_C6x0 : K true s24_T s24_t 5 s24_D5 s24_G6x0 = true := rfl
theorem s24_I6 : LevelNT true s24_T 6 s24_D6 := (LL s24_B s24_W s24_I5 s24_C6x0)
noncomputable def s24_G7x0:=[([w1,w2,w0,w4,w3],[1,14,12,2,10,3,37,11,17,7,32,5,35,28,31,39,0])]
noncomputable def s24_D7:=(BL s24_G7x0)
theorem s24_C7x0 : K true s24_T s24_t 6 s24_D6 s24_G7x0 = true := rfl
theorem s24_I7 : LevelNT true s24_T 7 s24_D7 := (LL s24_B s24_W s24_I6 s24_C7x0)
theorem s24_L : LowN true s24_R s24_T 8 := lowSearchT s24_B s24_I7 48 (rfl)
def s25_T : Nat := 0x1efa1efa1efa1efa1efa1efa1efa1efa
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s25_B s6_B s6_L rfl,mkSlice (w:=2) s25_B s10_B s10_L rfl,mkSlice (w:=8) s25_B s11_B s11_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s25_t : Tabs := (3,7,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RL (1,0)) (RL (12,14))) (RN (RL (12,13)) (RL (5,13)))) (RN (RN (RL (10,8)) (RL (10,2))) (RL (4,0)))),RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D4 : BTree StP := BL []
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := levelEmpty
noncomputable def s25_G5x0:=[([w1,w2,w0,w4],[1,9,4,7,3,6,8,10,2,5])]
noncomputable def s25_D5:=(BL s25_G5x0)
theorem s25_C5x0 : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LL s25_B s25_W s25_I4 s25_C5x0)
theorem s25_L : LowN true s25_R s25_T 6 := lowSearchT s25_B s25_I5 5 (rfl)
def s26_T : Nat := 0x6fa06fa06fa06fa06fa06fa06fa06fa
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s26_B s5_B s5_L rfl,mkSlice (w:=0) s26_B s6_B s6_L rfl,mkSlice (w:=8) s26_B s18_B s18_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s26_t : Tabs := (3,7,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (9,12)) (RL (10,2)))) (RN (RN (RL (3,2)) (RL (4,12))) (RL (6,2)))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D4 : BTree StP := BL []
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := levelEmpty
noncomputable def s26_G5x0:=[([w1,w2,w0,w4],[1,10,4,8,9,2,5,6,7,3])]
noncomputable def s26_D5:=(BL s26_G5x0)
theorem s26_C5x0 : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_C5x0)
theorem s26_L : LowN true s26_R s26_T 6 := lowSearchT s26_B s26_I5 5 (rfl)
def s27_T : Nat := 0x2cec2cec2cec2cec2cec2cec2cec2cec
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s27_B s8_B s8_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s27_D4:=(BL s27_G4x0)
theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchT s27_B s27_I4 5 (rfl)
def s28_T : Nat := 0x35afff0035afff0035afff0035afff0
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,16,17),(1,24,26),(2,0,4),(3,0,8),(4,1,17)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x33333333333333333333333333333333,6,[3,0,2,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0xcccccccccccccccccccccccccccccccc,6,[2,0,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[3,1,2,4]),(0x55555555555555555555555555555555,5,[2,1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,3,4,1]),(0xcc00cc00cc00cc00cc00cc00cc00cc,4,[2,0,4])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s28_B s25_B s25_L rfl,mkSlice (w:=16) s28_B s20_B s20_L rfl,mkSlice (w:=2) s28_B s26_B s26_L rfl,mkSlice (w:=1) s28_B s12_B s12_L rfl,mkSlice (w:=0) s28_B s15_B s15_L rfl,mkSlice (w:=0) s28_B s27_B s27_L rfl,mkSlice (w:=2) s28_B s6_B s6_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (6,[])) (RL (1,[]))) (RN (RL (2,[(2,1,2)])) (RL (0,[(1,0,2)])))) (RN (RN (RL (5,[])) (RL (3,[(1,0,2)]))) (RL (4,[])))) (RN (RN (RN (RL (3,[])) (RL (0,[]))) (RL (0,[(3,0,1)]))) (RN (RN (RL (2,[])) (RL (1,[(1,2,3)]))) (RL (1,[(2,0,3)])))))
def s28_t : Tabs := (13,13,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RL (17,16)) (RL (4,0))) (RN (RL (5,21)) (RL (22,30)))) (RN (RN (RL (20,21)) (RL (24,28))) (RL (17,1)))) (RN (RN (RN (RL (24,26)) (RL (25,28))) (RL (8,0))) (RN (RN (RL (20,28)) (RL (25,29))) (RL (10,26))))),RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D5 : BTree StP := BL []
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := levelEmpty
noncomputable def s28_G6x0:=[([w50,w2,w0,w4,w3],[14,10,1,7,21,2,20,6,3,5,4,18,19,15]),([w1,w2,w0,w4,w24,w3],[14,1,5,12,8,2,3,25,24,4,7,16,13,26])]
noncomputable def s28_D6:=(BL s28_G6x0)
theorem s28_C6x0 : K true s28_T s28_t 5 s28_D5 s28_G6x0 = true := rfl
theorem s28_I6 : LevelNT true s28_T 6 s28_D6 := (LL s28_B s28_W s28_I5 s28_C6x0)
noncomputable def s28_G7x0:=[([w1,w2,w0,w4,w3],[1,17,9,6,5,8,15,22,11,2,4,3,23,16,14,0])]
noncomputable def s28_D7:=(BL s28_G7x0)
theorem s28_C7x0 : K true s28_T s28_t 6 s28_D6 s28_G7x0 = true := rfl
theorem s28_I7 : LevelNT true s28_T 7 s28_D7 := (LL s28_B s28_W s28_I6 s28_C7x0)
theorem s28_L : LowN true s28_R s28_T 8 := lowSearchT s28_B s28_I7 48 (rfl)
def s29_T : Nat := 0x18181818181818181818181818181818
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := []
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  intro s hs; cases hs
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s29_t : Tabs := (0,9,s29_C.map (mkCut true s29_Z),(RN (RN (RN (RN (RL (4,5)) (RL (4,2))) (RL (4,0))) (RN (RL (4,6)) (RL (3,0)))) (RN (RN (RL (3,2)) (RL (3,7))) (RN (RL (3,1)) (RL (4,1))))),RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D1 : BTree StP := BL []
theorem s29_I1 : LevelNT true s29_T 1 s29_D1 := levelEmpty
noncomputable def s29_G2x0:=[([w1,w150,w0],[3,2,6,5,1]),([w56,w2,w0],[1,2,5,6]),([w1,w2,w101],[1,2,4,3,6]),([w1,w2,w148],[3,4,2,1,5])]
noncomputable def s29_G2x1:=[([w44,w7,w1],[1,2,9]),([w1,w57,w2],[2,1,3,4,5]),([w1,w94,w0],[1,4,3,5,6]),([w2,w48,w0],[1,2,4,6,5]),([w91,w1,w0],[1,2,4,3]),([w75,w2,w0],[1,2,4,3]),([w1,w2,w155],[1,4,3,2,6]),([w124,w1,w0],[3,4,1,2]),([w63,w2,w0],[1,2,3,4]),([w64,w6,w0],[6,5,7]),([w18,w12,w2],[3,4,8])]
noncomputable def s29_D2:=(BN (BL s29_G2x0) (BL s29_G2x1))
set_option maxHeartbeats 0 in theorem s29_C2x0 : K true s29_T s29_t 1 s29_D1 s29_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s29_C2x1 : K true s29_T s29_t 1 s29_D1 s29_G2x1 = true := rfl
theorem s29_I2 : LevelNT true s29_T 2 s29_D2 := (LN (LL s29_B s29_W s29_I1 s29_C2x0) (LL s29_B s29_W s29_I1 s29_C2x1))
noncomputable def s29_G3x0:=[([w36,w1,w2,w0],[3,4,1,6,2,8,5,0]),([w18,w1,w2,w0],[3,4,2,6,5,1,0]),([w12,w1,w2,w0],[4,3,1,5,2,6,0]),([w1,w2,w0,w42],[4,3,1,8,6,2,5,0]),([w7,w1,w2,w0],[2,1,3,5,4,6,0]),([w1,w2,w0,w11],[1,2,9,3,6,4,5,0]),([w1,w21,w2,w0],[1,2,3,6,9,5,4,0]),([w44,w1,w2,w0],[1,2,4,6,5,3,0]),([w64,w1,w2,w0],[5,6,2,4,3,1,0]),([w1,w2,w6,w0],[6,5,2,4,1,3,0]),([w62,w1,w2,w0],[5,6,1,4,3,2,7,0]),([w33,w1,w2,w0],[5,6,2,3,1,4,7,0])]
noncomputable def s29_D3:=(BL s29_G3x0)
set_option maxHeartbeats 0 in theorem s29_C3x0 : K true s29_T s29_t 2 s29_D2 s29_G3x0 = true := rfl
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := (LL s29_B s29_W s29_I2 s29_C3x0)
noncomputable def s29_G4x0:=[([w1,w2,w0],[1,2,3,4,5,6,0])]
noncomputable def s29_D4:=(BL s29_G4x0)
theorem s29_C4x0 : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_C4x0)
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchT s29_B s29_I4 63 (rfl)
def s30_T : Nat := 0x25c025c025c025c025c025c025c025c
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,3,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,2,0])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s30_B s29_B s29_L rfl,mkSlice (w:=1) s30_B s18_B s18_L rfl,mkSlice (w:=0) s30_B s5_B s5_L rfl,mkSlice (w:=0) s30_B s3_B s3_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2)]))) (RL (1,[(1,0,2)]))) (RN (RL (0,[])) (RL (0,[(2,0,1)])))) (RN (RN (RL (1,[])) (RL (0,[(1,1,2)]))) (RN (RL (2,[(0,0,2)])) (RL (0,[(1,0,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(2,1,2)]))) (RL (0,[(2,1,2)]))) (RN (RL (1,[(1,0,2),(1,1,2)])) (RL (0,[(2,0,1),(1,3,2)])))) (RN (RN (RL (0,[(1,1,2),(0,3,0)])) (RL (0,[(0,0,1)]))) (RN (RL (1,[(1,1,2)])) (RL (2,[(2,0,1)]))))))
def s30_t : Tabs := (18,22,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RN (RL (4,5)) (RL (2,8))) (RL (9,13))) (RN (RN (RL (3,7)) (RL (9,0))) (RL (4,12)))) (RN (RN (RN (RL (9,8)) (RL (6,7))) (RL (2,1))) (RN (RL (4,0)) (RL (4,1))))) (RN (RN (RN (RN (RL (9,11)) (RL (3,11))) (RL (3,1))) (RN (RN (RL (2,0)) (RL (3,0))) (RL (4,8)))) (RN (RN (RN (RL (2,10)) (RL (9,12))) (RL (6,10))) (RN (RL (9,1)) (RL (3,10)))))),RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D1 : BTree StP := BL []
theorem s30_I1 : LevelNT true s30_T 1 s30_D1 := levelEmpty
noncomputable def s30_G2x0:=[([w35,w39,w11],[1,3,11]),([w39,w84,w11],[1,3,4,2,28])]
noncomputable def s30_D2:=(BL s30_G2x0)
theorem s30_C2x0 : K true s30_T s30_t 1 s30_D1 s30_G2x0 = true := rfl
theorem s30_I2 : LevelNT true s30_T 2 s30_D2 := (LL s30_B s30_W s30_I1 s30_C2x0)
noncomputable def s30_G3x0:=[([w1,w103,w11,w4],[1,10,4,5,2,11,16,26]),([w116,w0,w11,w4],[1,3,4,8,7,5,12]),([w50,w18,w11,w4],[6,5,3,10,2,8]),([w1,w11,w4,w49],[6,2,1,3,4]),([w87,w1,w11,w4],[10,6,4,8,1,3,2,26]),([w39,w1,w11,w4],[6,2,4,28,1]),([w92,w11,w4,w24],[11,2,1,3,8,26]),([w1,w84,w11,w24],[1,10,5,12,11,2,4,7,28,0]),([w35,w89,w1,w0],[1,3,10,17,5,7,9]),([w39,w11,w4],[11,2,3,1,4,29,28,0])]
noncomputable def s30_G3x1:=[([w18,w56,w11,w4],[3,5,18,8,25]),([w35,w1,w11,w24],[3,5,1,8,24,0]),([w39,w11,w4,w24],[11,2,1,3,5,4]),([w136,w0,w11,w4],[1,3,4,11,15,5,12,2])]
noncomputable def s30_D3:=(BN (BL s30_G3x0) (BL s30_G3x1))
set_option maxHeartbeats 0 in theorem s30_C3x0 : K true s30_T s30_t 2 s30_D2 s30_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s30_C3x1 : K true s30_T s30_t 2 s30_D2 s30_G3x1 = true := rfl
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := (LN (LL s30_B s30_W s30_I2 s30_C3x0) (LL s30_B s30_W s30_I2 s30_C3x1))
noncomputable def s30_G4x0:=[([w78,w1,w0,w11,w4],[5,2,1,4,3,24,8,11,16,7,12,29,0]),([w50,w1,w0,w11,w4],[5,6,10,4,3,1,8,21,7,12,2,23,0]),([w87,w1,w2,w0,w4],[10,3,1,2,7,9,6,5,8,26,0]),([w39,w1,w2,w0,w4],[2,7,6,9,4,30,1,0]),([w18,w1,w11,w4],[6,2,4,8,5,1,31,23,27,0]),([w89,w1,w0,w11,w4],[1,3,4,8,7,5,12,33,24,0])]
noncomputable def s30_G4x1:=[([w1,w2,w0,w103,w4],[6,1,4,2,9,20,16,24,26,25,0]),([w39,w2,w0,w4],[11,19,15,4,2,9,29,26,30,0]),([w1,w0,w84,w11,w4],[3,1,5,8,7,2,4,17,31,23,27,24,0]),([w1,w11,w4,w24],[3,6,2,1,5,12,23,28,27,0]),([w18,w1,w2,w4,w24],[6,2,9,1,14,7,30,23,24]),([w50,w18,w2,w0,w4],[10,1,4,6,7,3,2,14,23,25,24,0]),([w1,w2,w0,w4,w49],[1,10,3,7,9,6,2,4,0]),([w92,w2,w0,w4,w24],[11,19,2,9,13,1,14,5,8,23,26,0])]
noncomputable def s30_G4x2:=[([w35,w1,w0,w11,w4],[3,1,5,8,4,9,2,23,27,24,0]),([w134,w1,w2,w0,w4],[10,5,4,7,6,24,3,2,14,25]),([w1,w2,w0,w100,w4],[1,10,3,4,13,6,5,7,36]),([w39,w2,w0,w4,w24],[11,2,9,13,14,15,4,23,24,25,0]),([w56,w1,w0,w11,w4],[4,5,18,3,6,1,11,7,12,8,23,27,25,0]),([w88,w1,w0,w11,w4],[4,8,1,5,3,6,22,7,12,37,38]),([w1,w0,w11,w4,w67],[3,1,4,9,5,12,17,2,8,32,31,0])]
noncomputable def s30_D4:=(BN (BN (BL s30_G4x0) (BL s30_G4x1)) (BL s30_G4x2))
set_option maxHeartbeats 0 in theorem s30_C4x0 : K true s30_T s30_t 3 s30_D3 s30_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s30_C4x1 : K true s30_T s30_t 3 s30_D3 s30_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s30_C4x2 : K true s30_T s30_t 3 s30_D3 s30_G4x2 = true := rfl
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := (LN (LN (LL s30_B s30_W s30_I3 s30_C4x0) (LL s30_B s30_W s30_I3 s30_C4x1)) (LL s30_B s30_W s30_I3 s30_C4x2))
noncomputable def s30_G5x0:=[([w1,w2,w0,w4,w24],[1,6,2,9,13,3,23,33,30,24,25,0]),([w1,w0,w11,w4],[1,3,4,8,23,6,2,5,31,12,27,0]),([w78,w1,w2,w0,w4],[2,9,6,5,1,4,25,13,24,34,3,15,29,0]),([w50,w1,w2,w0,w4],[6,7,5,10,4,3,13,25,35,9,24,2,23,0]),([w18,w1,w2,w0,w4],[6,4,8,2,7,1,23,39,25,14,24,0]),([w70,w1,w2,w0,w4],[3,2,1,6,5,13,7,24,32,23,9,40,0])]
noncomputable def s30_D5:=(BL s30_G5x0)
set_option maxHeartbeats 0 in theorem s30_C5x0 : K true s30_T s30_t 4 s30_D4 s30_G5x0 = true := rfl
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := (LL s30_B s30_W s30_I4 s30_C5x0)
noncomputable def s30_G6x0:=[([w1,w2,w0,w4],[1,6,7,4,27,3,9,2,25,13,23,5,0])]
noncomputable def s30_D6:=(BL s30_G6x0)
theorem s30_C6x0 : K true s30_T s30_t 5 s30_D5 s30_G6x0 = true := rfl
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := (LL s30_B s30_W s30_I5 s30_C6x0)
theorem s30_L : LowN true s30_R s30_T 7 := lowSearchT s30_B s30_I6 5 (rfl)
def s31_T : Nat := 0x25cfefc025cfefc025cfefc025cfefc
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,5,21)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s31_B s30_B s30_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D6 : BTree StP := BL []
theorem s31_I6 : LevelNT true s31_T 6 s31_D6 := levelEmpty
noncomputable def s31_G7x0:=[([w1,w2,w0,w4,w3],[1])]
noncomputable def s31_D7:=(BL s31_G7x0)
theorem s31_C7x0 : K true s31_T s31_t 6 s31_D6 s31_G7x0 = true := rfl
theorem s31_I7 : LevelNT true s31_T 7 s31_D7 := (LL s31_B s31_W s31_I6 s31_C7x0)
theorem s31_L : LowN true s31_R s31_T 8 := lowSearchT s31_B s31_I7 48 (rfl)
def s32_T : Nat := 0x3c5f4c003c5f4c003c5f4c003c5f4c
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,4,20)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[4,1,3,2])]
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s32_B s30_B s30_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s32_t : Tabs := (1,0,s32_C.map (mkCut true s32_Z),RE,RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D6 : BTree StP := BL []
theorem s32_I6 : LevelNT true s32_T 6 s32_D6 := levelEmpty
noncomputable def s32_G7x0:=[([w1,w2,w0,w4,w3],[1])]
noncomputable def s32_D7:=(BL s32_G7x0)
theorem s32_C7x0 : K true s32_T s32_t 6 s32_D6 s32_G7x0 = true := rfl
theorem s32_I7 : LevelNT true s32_T 7 s32_D7 := (LL s32_B s32_W s32_I6 s32_C7x0)
theorem s32_L : LowN true s32_R s32_T 8 := lowSearchT s32_B s32_I7 48 (rfl)
def s33_T : Nat := 0x18f818f818f818f818f818f818f818f8
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2])]
theorem s33_Y : ∀ s ∈ s33_Z, SliceN true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s33_B s29_B s29_L rfl,by simp⟩
def s33_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s33_t : Tabs := (1,0,s33_C.map (mkCut true s33_Z),RE,RE)
theorem s33_W : TabsP true s33_R s33_T s33_t := ⟨cutsGoodT s33_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s33_D4 : BTree StP := BL []
theorem s33_I4 : LevelNT true s33_T 4 s33_D4 := levelEmpty
noncomputable def s33_G5x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s33_D5:=(BL s33_G5x0)
theorem s33_C5x0 : K true s33_T s33_t 4 s33_D4 s33_G5x0 = true := rfl
theorem s33_I5 : LevelNT true s33_T 5 s33_D5 := (LL s33_B s33_W s33_I4 s33_C5x0)
theorem s33_L : LowN true s33_R s33_T 6 := lowSearchT s33_B s33_I5 5 (rfl)
def s34_T : Nat := 0x7a0ffa007a0ffa007a0ffa007a0ffa0
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,1,5),(3,0,8),(4,11,27)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4])]
theorem s34_Y : ∀ s ∈ s34_Z, SliceN true s34_R s34_T s := by
  unfold s34_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s34_B s33_B s33_L rfl,by simp⟩
def s34_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s34_t : Tabs := (1,0,s34_C.map (mkCut true s34_Z),RE,RE)
theorem s34_W : TabsP true s34_R s34_T s34_t := ⟨cutsGoodT s34_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s34_D5 : BTree StP := BL []
theorem s34_I5 : LevelNT true s34_T 5 s34_D5 := levelEmpty
noncomputable def s34_G6x0:=[([w1,w2,w0,w4,w3],[1])]
noncomputable def s34_D6:=(BL s34_G6x0)
theorem s34_C6x0 : K true s34_T s34_t 5 s34_D5 s34_G6x0 = true := rfl
theorem s34_I6 : LevelNT true s34_T 6 s34_D6 := (LL s34_B s34_W s34_I5 s34_C6x0)
theorem s34_L : LowN true s34_R s34_T 7 := lowSearchT s34_B s34_I6 48 (rfl)
def s35_T : Nat := 0x7a007a007a007a007a007a007a007a0
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
def s35_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3])]
theorem s35_Y : ∀ s ∈ s35_Z, SliceN true s35_R s35_T s := by
  unfold s35_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s35_B s29_B s29_L rfl,by simp⟩
def s35_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s35_t : Tabs := (1,0,s35_C.map (mkCut true s35_Z),RE,RE)
theorem s35_W : TabsP true s35_R s35_T s35_t := ⟨cutsGoodT s35_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s35_D4 : BTree StP := BL []
theorem s35_I4 : LevelNT true s35_T 4 s35_D4 := levelEmpty
noncomputable def s35_G5x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s35_D5:=(BL s35_G5x0)
theorem s35_C5x0 : K true s35_T s35_t 4 s35_D4 s35_G5x0 = true := rfl
theorem s35_I5 : LevelNT true s35_T 5 s35_D5 := (LL s35_B s35_W s35_I4 s35_C5x0)
theorem s35_L : LowN true s35_R s35_T 6 := lowSearchT s35_B s35_I5 5 (rfl)
def s36_T : Nat := 0x2eee2eee2eee2eee2eee2eee2eee2eee
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
def s36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3])]
theorem s36_Y : ∀ s ∈ s36_Z, SliceN true s36_R s36_T s := by
  unfold s36_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s36_B s3_B s3_L rfl,by simp⟩
def s36_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s36_t : Tabs := (1,0,s36_C.map (mkCut true s36_Z),RE,RE)
theorem s36_W : TabsP true s36_R s36_T s36_t := ⟨cutsGoodT s36_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s36_D2 : BTree StP := BL []
theorem s36_I2 : LevelNT true s36_T 2 s36_D2 := levelEmpty
noncomputable def s36_G3x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s36_D3:=(BL s36_G3x0)
theorem s36_C3x0 : K true s36_T s36_t 2 s36_D2 s36_G3x0 = true := rfl
theorem s36_I3 : LevelNT true s36_T 3 s36_D3 := (LL s36_B s36_W s36_I2 s36_C3x0)
theorem s36_L : LowN true s36_R s36_T 4 := lowSearchT s36_B s36_I3 5 (rfl)
def s37_T : Nat := 0xbcfcbcfcbcfcbcfcbcfcbcfcbcfcbcfc
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
def s37_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s37_Y : ∀ s ∈ s37_Z, SliceN true s37_R s37_T s := by
  unfold s37_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s37_B s8_B s8_L rfl,by simp⟩
def s37_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s37_t : Tabs := (1,0,s37_C.map (mkCut true s37_Z),RE,RE)
theorem s37_W : TabsP true s37_R s37_T s37_t := ⟨cutsGoodT s37_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s37_D3 : BTree StP := BL []
theorem s37_I3 : LevelNT true s37_T 3 s37_D3 := levelEmpty
noncomputable def s37_G4x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s37_D4:=(BL s37_G4x0)
theorem s37_C4x0 : K true s37_T s37_t 3 s37_D3 s37_G4x0 = true := rfl
theorem s37_I4 : LevelNT true s37_T 4 s37_D4 := (LL s37_B s37_W s37_I3 s37_C4x0)
theorem s37_L : LowN true s37_R s37_T 5 := lowSearchT s37_B s37_I4 5 (rfl)
def stop_T : Nat := 0x10fe4eee1e3e4e6e10fe4eee1e3e4e6e
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13),(4,4,20),(5,7,39)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,8,[2,5,1,3,4]),(0xffff0000ffff0000ffff0000ffff0000,8,[2,0,1,5,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8,[5,4,1,0,3]),(0xffffffff00000000ffffffff,8,[4,3,1,0,2]),(0xffffffff00000000ffffffff00000000,8,[2,1,0,4,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[5,1,4,0,2]),(0xff00ff0000000000ff00ff0000000000,7,[2,1,0,4]),(0x33333333333333333333333333333333,7,[4,5,2,0,3]),(0x33003300330033003300330033003300,6,[4,5,2,0]),(0x33333333000000003333333300000000,6,[2,4,0,3]),(0xff00ff0000000000ff00ff,6,[0,4,1,2]),(0x55550000555500005555000055550000,6,[2,5,1,3]),(0xff00ff0000000000ff00ff00,6,[1,4,0,2]),(0x55005500550055005500550055005500,6,[2,5,1,4]),(0x50505050505050505050505050505050,5,[5,3,1,4]),(0x500050005000500050005000500050,4,[5,1,4]),(0xf000f00000000000f000f00000000000,4,[1,4,0]),(0x550000005500000055000000550000,4,[5,1,2]),(0x33330000333300003333000033330000,5,[2,5,0,3]),(0xf0f00000f0f00000f0f00000f0f0,5,[1,5,0,3]),(0xffff000000000000ffff,5,[1,3,0,2]),(0x333300000000000033330000,4,[0,2,3]),(0xff00000000000000ff00,3,[1,0,2]),(0xffff000000000000ffff00000000,4,[1,0,2,3]),(0xff000000ff000000ff000000ff,5,[5,0,1,2]),(0x303030300000000030303030,3,[4,0,3]),(0xff00000000000000ff,4,[0,1,2]),(0xf0f0000000000000f0f000000000,3,[1,0,3]),(0x30303030000000003030303000000000,3,[4,0,3]),(0x33000000330000003300000033000000,4,[2,5,0]),(0x55000000550000005500000055000000,4,[2,5,1]),(0x50505050000000005050505000000000,4,[1,4,3]),(0xf0000000f0000000f0000000f0,4,[5,0,1]),(0xf0f0000000000000f0f0,4,[1,3,0])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=16) stop_B s17_B s17_L rfl,mkSlice (w:=4) stop_B s24_B s24_L rfl,mkSlice (w:=0) stop_B s28_B s28_L rfl,mkSlice (w:=32) stop_B s31_B s31_L rfl,mkSlice (w:=8) stop_B s32_B s32_L rfl,mkSlice (w:=40) stop_B s30_B s30_L rfl,mkSlice (w:=0) stop_B s34_B s34_L rfl,mkSlice (w:=8) stop_B s35_B s35_L rfl,mkSlice (w:=32) stop_B s33_B s33_L rfl,mkSlice (w:=0) stop_B s25_B s25_L rfl,mkSlice (w:=16) stop_B s4_B s4_L rfl,mkSlice (w:=8) stop_B s26_B s26_L rfl,mkSlice (w:=8) stop_B s7_B s7_L rfl,mkSlice (w:=4) stop_B s22_B s22_L rfl,mkSlice (w:=4) stop_B s1_B s1_L rfl,mkSlice (w:=44) stop_B s18_B s18_L rfl,mkSlice (w:=16) stop_B s1_B s1_L rfl,mkSlice (w:=16) stop_B s15_B s15_L rfl,mkSlice (w:=4) stop_B s21_B s21_L rfl,mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=16) stop_B s8_B s8_L rfl,mkSlice (w:=8) stop_B s3_B s3_L rfl,mkSlice (w:=32) stop_B s36_B s36_L rfl,mkSlice (w:=0) stop_B s37_B s37_L rfl,mkSlice (w:=4) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,mkSlice (w:=36) stop_B s3_B s3_L rfl,mkSlice (w:=36) stop_B s3_B s3_L rfl,mkSlice (w:=24) stop_B s2_B s2_L rfl,mkSlice (w:=24) stop_B s2_B s2_L rfl,mkSlice (w:=36) stop_B s8_B s8_L rfl,mkSlice (w:=4) stop_B s1_B s1_L rfl,mkSlice (w:=4) stop_B s2_B s2_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (15,[])) (RL (0,[(2,0,2),(3,1,2)]))) (RN (RL (11,[(3,0,2)])) (RL (2,[(1,2,3),(2,2,3)])))) (RN (RN (RL (2,[])) (RL (3,[(1,2,3),(0,0,4)]))) (RL (15,[(3,0,1)])))) (RN (RN (RN (RL (31,[])) (RL (2,[(1,1,2),(2,5,3)]))) (RN (RL (2,[(1,1,2)])) (RL (1,[(1,1,2),(2,0,1)])))) (RN (RN (RL (6,[(1,1,2),(2,0,2)])) (RL (5,[(0,2,4),(2,5,1)]))) (RL (0,[(2,0,2),(0,0,4)]))))) (RN (RN (RN (RN (RL (18,[])) (RL (5,[(1,1,3)]))) (RN (RL (2,[(2,2,3)])) (RL (0,[(1,2,3)])))) (RN (RN (RL (13,[])) (RL (11,[(2,0,2),(1,4,1)]))) (RL (2,[(3,0,2),(1,2,3),(0,6,4)])))) (RN (RN (RN (RL (12,[])) (RL (3,[(0,3,4),(2,5,2)]))) (RN (RL (3,[(1,2,3),(0,5,4)])) (RL (0,[(0,0,2),(2,2,3)])))) (RN (RN (RL (1,[(1,1,2),(0,4,5)])) (RL (2,[(0,0,2),(1,2,3),(2,6,4)]))) (RL (0,[(3,1,2)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (4,[(3,2,3)]))) (RN (RL (11,[(2,0,2)])) (RL (1,[(1,1,2),(2,0,5),(2,4,6)])))) (RN (RN (RL (2,[(1,2,3),(3,0,5)])) (RL (0,[(2,0,2),(1,5,3),(1,1,5)]))) (RL (5,[(3,1,4),(2,0,5)])))) (RN (RN (RN (RL (32,[])) (RL (5,[(1,1,3),(0,2,4)]))) (RN (RL (9,[(2,0,2)])) (RL (1,[(2,0,2),(2,5,1),(1,4,6)])))) (RN (RN (RL (1,[(1,1,2),(0,5,0)])) (RL (4,[(1,1,2),(0,3,5)]))) (RL (2,[(1,2,3),(1,1,3)]))))) (RN (RN (RN (RN (RL (20,[])) (RL (5,[(1,1,3),(0,2,4),(1,6,3)]))) (RN (RL (3,[(1,2,3),(3,2,4)])) (RL (0,[(2,2,3),(3,2,4)])))) (RN (RN (RL (3,[])) (RL (3,[(2,0,2)]))) (RL (1,[(1,0,2),(1,5,1)])))) (RN (RN (RN (RL (2,[(1,2,3)])) (RL (2,[(3,0,2),(1,1,2)]))) (RN (RL (5,[(1,1,3),(3,3,4)])) (RL (5,[(1,1,3),(0,4,5)])))) (RN (RN (RL (2,[(1,2,3),(0,5,4),(0,0,5)])) (RL (0,[(1,2,4)]))) (RL (0,[(2,0,2),(0,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (28,[])) (RL (12,[(3,0,3)]))) (RN (RL (3,[(1,2,3)])) (RL (1,[(1,1,2),(0,0,2),(0,4,5)])))) (RN (RN (RL (5,[])) (RL (5,[(2,1,3),(3,1,4),(3,6,0)]))) (RL (4,[(1,1,2)])))) (RN (RN (RN (RL (29,[])) (RL (3,[(0,0,4),(1,5,3)]))) (RN (RL (6,[(1,1,2),(2,0,1)])) (RL (1,[(2,0,2),(2,5,1),(1,3,6)])))) (RN (RN (RL (0,[])) (RL (1,[(1,1,2),(2,0,2),(3,3,5)]))) (RL (8,[(1,0,3)]))))) (RN (RN (RN (RN (RL (19,[])) (RL (0,[(2,2,3)]))) (RN (RL (3,[(3,2,4)])) (RL (1,[(1,1,2),(3,4,5),(0,3,5)])))) (RN (RN (RL (14,[(0,0,2)])) (RL (8,[(0,0,3)]))) (RL (4,[(1,1,2),(2,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (4,[(2,0,2),(1,5,1)]))) (RN (RL (17,[(3,0,1)])) (RL (7,[(0,3,4)])))) (RN (RN (RL (1,[(1,1,2),(3,3,5)])) (RL (1,[(1,1,2),(2,0,2),(2,3,6)]))) (RL (1,[(2,0,2),(1,3,5)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,2),(0,0,4)]))) (RN (RL (7,[(0,2,3)])) (RL (0,[(3,1,2),(0,0,4)])))) (RN (RN (RL (9,[(0,2,3)])) (RL (3,[(2,0,3)]))) (RL (0,[(2,0,2),(3,5,1)])))) (RN (RN (RN (RL (6,[(1,1,2),(3,4,0)])) (RL (2,[(3,0,2)]))) (RN (RL (1,[(1,1,2),(2,0,2)])) (RL (0,[(0,0,2),(0,1,2)])))) (RN (RN (RL (8,[(0,2,3)])) (RL (1,[(1,1,2),(2,0,2),(3,4,5)]))) (RL (7,[(2,3,4)]))))) (RN (RN (RN (RN (RL (17,[])) (RL (3,[(1,2,3),(0,0,4),(1,6,3)]))) (RN (RL (2,[(1,2,3),(2,5,4),(0,0,5)])) (RL (0,[(0,2,3),(0,1,2)])))) (RN (RN (RL (30,[])) (RL (4,[(0,0,3),(2,5,1)]))) (RL (1,[(1,1,2)])))) (RN (RN (RN (RL (2,[(1,2,3),(1,5,1)])) (RL (1,[(2,0,1),(1,5,2)]))) (RL (11,[(0,1,2)]))) (RN (RN (RL (3,[(1,2,3),(3,3,4)])) (RL (7,[(0,1,3)]))) (RL (1,[(1,1,2),(2,0,2),(0,0,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (24,[])) (RL (0,[(2,0,2),(2,2,3)]))) (RN (RL (3,[(3,3,4),(2,5,2)])) (RL (1,[(1,1,2),(0,0,2),(0,3,5)])))) (RN (RN (RL (10,[(3,2,3)])) (RL (0,[(2,0,4)]))) (RL (0,[(0,2,3),(3,1,2)])))) (RN (RN (RN (RL (33,[])) (RL (1,[(1,1,2),(0,3,5)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,4)])))) (RN (RN (RL (9,[(0,0,2)])) (RL (4,[(1,1,2),(2,0,2),(3,4,5)]))) (RL (9,[(0,0,1)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (12,[(3,2,3)]))) (RN (RL (3,[(1,2,3),(0,1,5)])) (RL (0,[(2,2,3),(0,0,4)])))) (RN (RN (RL (0,[(0,0,4),(1,5,2)])) (RL (1,[(1,1,2),(2,0,2),(0,4,5)]))) (RL (4,[(0,0,3),(1,5,1)])))) (RN (RN (RN (RL (10,[(1,0,2)])) (RL (1,[(1,0,2),(1,5,1),(3,4,6)]))) (RN (RL (0,[(0,2,3)])) (RL (4,[(1,1,2),(2,0,2),(0,0,5)])))) (RN (RN (RL (4,[(1,1,2),(2,0,2),(0,4,5)])) (RL (2,[(0,0,2),(1,2,3),(0,6,4)]))) (RL (3,[(1,2,3),(0,2,4)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(0,2,4),(0,5,0)]))) (RN (RL (2,[(1,2,3),(0,0,2)])) (RL (16,[(1,0,2)])))) (RN (RN (RL (7,[(2,2,3)])) (RL (3,[(0,0,4)]))) (RL (4,[(1,1,2),(0,4,5)])))) (RN (RN (RN (RL (16,[])) (RL (4,[(1,1,2),(0,0,3)]))) (RN (RL (18,[(0,2,3)])) (RL (0,[(0,0,2),(3,1,2)])))) (RN (RN (RL (14,[(3,0,2)])) (RL (2,[(1,2,3),(3,4,5),(3,0,2)]))) (RL (2,[(1,2,3),(2,5,1)]))))) (RN (RN (RN (RN (RL (23,[])) (RL (4,[(1,1,2),(0,0,3),(1,6,2)]))) (RN (RL (2,[(1,2,3),(3,0,2)])) (RL (1,[(1,1,2),(0,5,4),(3,3,5)])))) (RN (RN (RL (0,[(2,0,2)])) (RL (5,[(3,1,4),(3,5,2)]))) (RL (6,[(3,2,3),(2,4,1)])))) (RN (RN (RN (RL (26,[])) (RL (1,[(1,0,2),(1,5,1),(3,3,6)]))) (RN (RL (6,[(1,1,2),(0,4,3)])) (RL (3,[(1,2,3),(0,5,4),(0,0,4)])))) (RN (RN (RL (2,[(1,2,3),(0,5,4),(3,0,5)])) (RL (2,[(1,2,3),(2,2,3),(3,0,2)]))) (RL (2,[(2,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (4,[(1,1,2),(2,3,5)]))) (RN (RL (8,[(0,1,3)])) (RL (7,[(3,1,3)])))) (RN (RN (RL (2,[(1,2,3),(3,4,5)])) (RL (0,[(2,0,2),(3,5,3),(2,1,5)]))) (RL (0,[(0,1,2)])))) (RN (RN (RN (RL (6,[])) (RL (2,[(1,1,3),(2,5,2)]))) (RN (RL (6,[(0,0,3)])) (RL (1,[(2,0,2),(2,5,1),(2,4,6)])))) (RN (RN (RL (27,[])) (RL (1,[(1,1,2),(2,0,2),(0,3,5)]))) (RL (13,[(0,0,2)]))))) (RN (RN (RN (RN (RL (22,[])) (RL (13,[(2,0,2)]))) (RN (RL (8,[(2,2,3)])) (RL (0,[(2,2,3),(0,1,2)])))) (RN (RN (RL (1,[(1,1,2),(3,4,5)])) (RL (10,[(2,1,2)]))) (RL (1,[(1,1,2),(0,5,4),(0,3,5)])))) (RN (RN (RN (RL (4,[])) (RL (10,[(3,0,3)]))) (RN (RL (0,[(2,0,2),(0,0,2)])) (RL (4,[(1,1,2),(0,0,5)])))) (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(2,0,2),(1,5,1)]))) (RL (6,[(1,1,2),(2,0,1),(1,5,2)])))))) (RN (RN (RN (RN (RN (RL (21,[])) (RL (2,[(1,1,3)]))) (RN (RL (6,[(1,1,2)])) (RL (5,[(1,1,3),(2,2,5)])))) (RN (RN (RL (0,[(0,0,4),(3,2,5)])) (RL (2,[(2,1,3)]))) (RL (1,[(1,1,2),(2,0,2),(1,6,3)])))) (RN (RN (RN (RL (2,[(1,2,3),(0,0,5)])) (RL (3,[(3,3,4),(1,5,2)]))) (RN (RL (2,[(1,2,3),(2,5,4),(3,0,5)])) (RL (5,[(1,1,3),(3,3,4),(0,4,5)])))) (RN (RN (RL (12,[(1,0,2)])) (RL (9,[(0,1,2)]))) (RL (3,[(3,3,4)]))))) (RN (RN (RN (RN (RL (25,[])) (RL (5,[(0,2,4),(1,5,1)]))) (RN (RL (6,[(2,0,1)])) (RL (1,[(1,1,2),(2,5,3),(3,4,5)])))) (RN (RN (RL (1,[(1,1,2),(2,0,5)])) (RL (3,[(3,2,4),(0,5,0)]))) (RL (7,[(2,2,3),(3,5,4)])))) (RN (RN (RN (RL (7,[])) (RL (2,[(2,2,3),(1,5,1)]))) (RL (6,[(1,1,2),(0,4,0)]))) (RN (RN (RL (8,[(1,2,3)])) (RL (5,[(1,1,3),(3,1,4),(1,6,3)]))) (RL (2,[(0,0,2)])))))))))
def stop_t : Tabs := (222,84,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (25,57)) (RL (28,12))) (RL (33,32))) (RN (RN (RL (49,57)) (RL (50,48))) (RL (42,40)))) (RN (RN (RN (RL (2,0)) (RL (26,24))) (RL (11,13))) (RN (RL (25,29)) (RL (38,36))))) (RN (RN (RN (RN (RL (5,7)) (RL (41,13))) (RL (18,16))) (RN (RL (28,29)) (RL (25,24)))) (RN (RN (RN (RL (46,47)) (RL (54,36))) (RL (21,29))) (RN (RL (18,22)) (RL (3,0)))))) (RN (RN (RN (RN (RN (RL (3,7)) (RL (34,4))) (RL (37,7))) (RN (RN (RL (20,12)) (RL (46,45))) (RL (37,36)))) (RN (RN (RN (RL (1,0)) (RL (60,58))) (RL (1,4))) (RN (RL (34,32)) (RL (9,4))))) (RN (RN (RN (RN (RL (6,7)) (RL (17,0))) (RL (28,24))) (RN (RL (54,22)) (RL (60,61)))) (RN (RN (RN (RL (39,45)) (RL (34,7))) (RL (60,62))) (RN (RL (9,8)) (RL (1,16))))))) (RN (RN (RN (RN (RN (RN (RL (41,57)) (RL (52,56))) (RL (20,48))) (RN (RN (RL (21,23)) (RL (33,24))) (RL (50,58)))) (RN (RN (RN (RL (9,13)) (RL (2,4))) (RL (42,58))) (RN (RL (20,22)) (RL (19,7))))) (RN (RN (RN (RN (RL (6,22)) (RL (19,23))) (RL (6,4))) (RN (RL (10,8)) (RL (26,58)))) (RN (RN (RN (RL (20,16)) (RL (18,0))) (RL (5,0))) (RN (RL (14,15)) (RL (41,40)))))) (RN (RN (RN (RN (RN (RL (5,13)) (RL (20,36))) (RL (21,7))) (RN (RN (RL (19,22)) (RL (37,32))) (RL (49,48)))) (RN (RN (RN (RL (54,62)) (RL (39,47))) (RL (60,57))) (RN (RL (14,13)) (RL (14,12))))) (RN (RN (RN (RN (RL (39,7)) (RL (43,59))) (RL (43,47))) (RN (RL (17,16)) (RL (52,48)))) (RN (RN (RN (RL (20,4)) (RL (51,57))) (RL (6,0))) (RN (RL (5,4)) (RL (5,23)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0:=[([w85,w1,w2,w0,w105,w3],[7,5,1,3,4,2,6,10,9,85,26,20,15,104]),([w17,w10,w6,w0,w3,w20],[7,3,2,5,6,9,4,32,1,30,20,22,17,19,85]),([w2,w9,w23,w19,w4,w5],[9,2,7,4,1,8,11,13,85,15,6,95,90,86,96]),([w2,w9,w14,w19,w4,w3],[9,1,4,2,7,3,8,5,13,12,36,20,6,100,96]),([w13,w2,w10,w0,w19,w3],[4,1,5,3,33,2,30,12,10,36,20,6,85,114]),([w6,w41,w0,w4,w3,w20],[9,4,3,7,2,5,53,1,17,87,34,30,6]),([w17,w9,w6,w4,w3,w20],[7,4,2,5,6,9,3,1,20,11,30,32,17,22,16,27,89]),([w2,w9,w10,w19,w3,w5],[4,11,9,2,1,20,8,13,85,36,89,96,86]),([w46,w6,w0,w4,w3,w20],[7,3,4,2,9,21,6,5,1,20,30,17,91]),([w128,w1,w0,w4,w3,w5],[28,3,12,4,2,1,23,25,7,11,20,21,8,93,86])]
noncomputable def stop_D5:=(BL stop_G5x0)
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LL stop_B stop_W stop_I4 stop_C5x0)
noncomputable def stop_G6x0:=[([w7,w17,w9,w6,w4,w3,w5],[2,4,5,7,6,9,3,17,87,13,35,22,16,89,0]),([w7,w1,w9,w10,w6,w3,w5],[5,2,8,19,3,4,13,85,1,34,11,7,6,22,9,27,89,88]),([w7,w1,w9,w14,w6,w4,w3],[5,4,2,16,3,7,14,17,13,20,6,27,9,22,162,100,89,91]),([w13,w1,w2,w9,w10,w0,w3],[7,1,2,6,27,17,33,5,85,87,30,15,3]),([w1,w2,w22,w0,w3,w20],[181,2,1,11,13,6,34,17,9,3,37,107,24,98,86]),([w7,w1,w28,w10,w6,w0,w3],[2,19,7,12,9,3,5,13,27,28,87,270,41,11,20,22,17,142,88]),([w8,w1,w2,w22,w0,w3,w20],[2,6,11,13,9,3,1,17,19,32,57,34,48,85,101,104,248]),([w7,w1,w28,w9,w6,w4,w3],[4,2,16,3,7,5,1,14,12,9,34,13,20,6,27,17,22,87,89]),([w7,w1,w2,w22,w0,w3,w37],[11,2,17,1,6,51,9,3,19,106,5,10,85,7,48,101,189,94]),([w7,w1,w59,w6,w4,w3,w5],[5,4,2,3,1,14,6,9,7,13,8,15,34,11,22,37,27,89,88]),([w1,w2,w9,w82,w4,w3,w5],[11,4,5,1,10,8,12,24,18,25,13,9,2,86]),([w7,w17,w10,w6,w0,w3,w5],[2,1,19,7,3,5,17,9,4,13,85,41,6,22,27,88,0])]
noncomputable def stop_G6x1:=[([w15,w7,w1,w9,w6,w3,w5],[6,8,5,14,2,4,7,1,13,19,85,34,20,31,22,49,88]),([w15,w7,w1,w14,w6,w0,w3],[2,19,17,5,3,30,4,1,22,7,9,28,163,41,31,20,49,266,85]),([w15,w1,w2,w9,w16,w3,w5],[7,4,18,1,12,23,2,14,53,5,96,44,41,85,8,128]),([w15,w1,w2,w59,w0,w3,w5],[7,5,17,2,6,1,31,8,22,95,13,96]),([w1,w40,w6,w0,w4,w3,w20],[3,4,5,7,37,1,12,22,188,87,20,2,17,138,0]),([w7,w1,w2,w28,w9,w4,w3],[11,3,12,2,6,13,87,1,5,34,9,17,89]),([w15,w45,w1,w2,w0,w3,w5],[30,4,5,10,12,2,19,1,14,18,3,8,28,13,99,88,109,104])]
noncomputable def stop_G6x2:=[([w15,w1,w2,w9,w14,w0,w3],[30,5,17,2,6,1,22,4,31,85,11,3]),([w1,w2,w41,w0,w4,w3,w20],[9,3,12,2,1,24,102,37,17,87,34,101,118,104,237,86,0]),([w7,w6,w41,w0,w4,w3,w5],[9,2,4,7,8,17,87,1,53,41,5,3,211,88,0]),([w15,w7,w1,w28,w6,w0,w3],[2,19,12,4,3,7,22,5,13,49,9,17,28,269,41,31,20,262,88]),([w7,w1,w2,w9,w14,w4,w3],[11,3,12,2,6,14,13,9,100,5,89,17,162,91]),([w7,w1,w2,w9,w32,w4,w3],[11,3,12,2,6,14,13,9,100,101,89,17])]
noncomputable def stop_G6x3:=[([w13,w1,w2,w10,w23,w0,w3],[7,1,3,8,5,4,25,18,33,19,92,30,52,82,15,2,123]),([w1,w2,w9,w10,w14,w0,w3],[11,2,6,13,9,1,17,5,85,100,15,3]),([w45,w1,w2,w10,w0,w3,w5],[1,26,7,4,14,2,23,19,5,3,30,15,10,86,88]),([w13,w1,w2,w10,w16,w0,w3],[7,23,5,12,1,2,52,18,3,10,98,30,25,6,58,114,92,182,0]),([w1,w2,w9,w10,w16,w3,w5],[7,4,9,1,18,12,23,2,11,85,86,141,8,96,0])]
noncomputable def stop_G6x4:=[([w17,w6,w0,w4,w3,w20],[208,7,29,6,9,274,16,12,3,5,4,37,1,188,209,0]),([w13,w7,w1,w10,w6,w0,w3],[2,19,1,5,3,7,17,27,146,9,6,28,41,30,33,20,49,85,142,87]),([w7,w1,w2,w9,w22,w3,w5],[11,2,1,85,6,8,14,7,87,43,89,19,34,88]),([w15,w7,w17,w6,w0,w3,w5],[2,17,21,4,7,22,6,5,208,3,41,18,85,88]),([w2,w9,w16,w19,w4,w3,w5],[9,4,1,10,18,12,11,8,13,23,2,90,89,86]),([w1,w2,w9,w43,w4,w3,w5],[11,4,2,6,13,3,12,1,8,10,9]),([w13,w1,w2,w9,w16,w4,w3],[7,1,4,5,3,12,23,2,14,52,18,10,8,44,92,87]),([w13,w45,w1,w2,w0,w4,w3],[13,1,5,3,12,4,14,2,18,16,8,7,28,10,92,98])]
noncomputable def stop_G6x5:=[([w7,w46,w6,w0,w4,w3,w5],[9,4,1,21,6,17,2,5,3,41,18,85,27,8,93,88,87,100,0]),([w13,w7,w1,w9,w6,w4,w3],[5,4,14,2,6,7,17,13,3,27,9,1,20,49,16,87,89]),([w31,w1,w2,w9,w4,w3,w5],[11,45,1,10,2,6,13,14,8,5,44,18,4,34,9,15,111,86,87]),([w8,w1,w2,w9,w4,w3,w20],[4,2,6,7,9,3,1,101,34,66,16,14,11,13,15,17,87,85]),([w7,w1,w10,w14,w6,w0,w3],[2,19,7,5,3,17,1,9,145,28,41,30,11,20,22,27,100,189,85]),([w7,w1,w2,w9,w10,w3,w5],[11,2,1,85,6,8,14,7,87,43,89,19,34,88]),([w45,w1,w2,w14,w0,w4,w3],[5,7,14,2,16,1,4,26,3,8,13,15,10,97,91,94,109]),([w1,w46,w2,w0,w4,w3,w20],[9,29,12,23,6,2,1,17,3,21,47,102,91,0]),([w38,w1,w0,w43,w4,w3,w5],[7,3,9,4,2,6,8,1,10,12,5,20,61,13,93,86]),([w1,w2,w9,w23,w16,w4,w5],[11,2,14,4,18,1,23,9,12,7,89,8,86,90,96,0]),([w1,w2,w9,w14,w16,w4,w3],[11,5,1,4,3,12,23,2,14,7,18,24,92,8,96,100,0])]
noncomputable def stop_G6x6:=[([w17,w2,w10,w6,w0,w3,w5],[7,2,3,1,6,5,32,13,10,85,35,21,43,19,51,88,87,89]),([w8,w17,w2,w22,w0,w3,w5],[2,1,6,11,13,9,3,10,19,85,21,43,51,32,35,87,89]),([w13,w8,w1,w2,w22,w0,w3],[2,6,7,1,5,3,33,10,19,30,85,51,57,14,15,145,104,87]),([w8,w1,w2,w10,w0,w3,w37],[2,6,11,13,9,1,3,10,19,85,51,57,34,15,172,94,87]),([w15,w73,w1,w2,w0,w3,w5],[7,5,17,2,1,8,31,19,22,95,13,18,96]),([w1,w2,w0,w105,w27,w3,w5],[3,2,1,6,26,7,4,8,13,10,5,20,11,15,9,99,85,119,94,0]),([w7,w1,w2,w22,w0,w3,w20],[11,2,17,6,32,9,3,1,19,106,57,34,7,48,85,101,94])]
noncomputable def stop_G6x7:=[([w1,w2,w9,w27,w4,w3,w5],[4,2,1,6,7,5,3,8,39,13,10,56,28,20,11,9,15,95,85]),([w1,w2,w22,w0,w3,w37],[11,9,29,6,2,1,12,13,10,4,18,85,24,22,27,17,34,86]),([w8,w1,w2,w22,w32,w0,w3],[2,19,9,11,13,1,3,10,85,32,26,14,15,6,109,146,100]),([w1,w2,w6,w22,w0,w3,w37],[3,2,1,6,34,7,5,13,19,10,87,28,11,9,15,85,146,104,94]),([w13,w1,w2,w0,w27,w4,w3],[3,2,4,6,13,1,5,8,7,10,28,20,33,27,15,92,136,97,110,104]),([w85,w1,w2,w0,w27,w4,w3],[3,2,4,6,13,1,5,8,7,10,26,20,33,27,15,106,242,129,0]),([w7,w133,w1,w0,w4,w3,w5],[11,8,4,103,5,3,87,47,7,92,1,85]),([w12,w2,w47,w29,w4,w3,w5],[9,12,14,23,2,1,31,105,4,5,38,36,24,33,131])]
noncomputable def stop_G6x8:=[([w15,w12,w2,w9,w6,w3,w5],[6,8,7,14,19,1,4,10,85,5,13,31,62]),([w15,w12,w2,w14,w6,w0,w3],[6,2,4,7,10,5,1,31,3,85,30,15,11,28,20,22,62,19,163]),([w7,w1,w9,w6,w4,w3,w20],[4,2,7,34,1,3,16,9,13,17,6,67,5,20,22,27,91,87,85,0]),([w13,w1,w2,w60,w6,w0,w3],[2,3,6,14,1,7,5,13,10,16,92,28,33,15,27,99,94,142,104]),([w80,w6,w0,w19,w4,w3,w5],[3,4,1,2,9,28,8,5,50,26,41,7,15,38,22,37,27,93,20,90,91]),([w93,w2,w0,w19,w4,w3,w5],[7,5,3,4,1,2,12,26,25,8,93,90,89,97,98,88,91])]
noncomputable def stop_G6x9:=[([w17,w2,w9,w6,w4,w3,w5],[7,6,1,4,2,5,3,43,13,10,89,87,15,35,59,16]),([w8,w1,w2,w10,w32,w0,w3],[2,19,9,11,13,1,3,10,85,32,26,14,15,6,163,142,100]),([w8,w1,w2,w10,w14,w0,w3],[2,19,9,11,13,1,3,10,85,32,26,14,15,6,163,146,100]),([w13,w8,w1,w2,w10,w0,w3],[2,6,7,1,5,3,33,10,19,30,85,51,57,14,15,145,172,87]),([w13,w25,w1,w2,w10,w0,w3],[3,14,4,7,1,8,2,6,33,52,81,19,30,15,5,10,192,292]),([w15,w2,w6,w0,w19,w3,w5],[10,7,8,2,4,1,5,21,20,13,99,36,44,55,88,128,90,96]),([w1,w2,w23,w0,w27,w4,w5],[3,4,1,7,5,2,6,8,13,10,28,20,11,9,15,132,96,95,86,98]),([w1,w2,w60,w6,w0,w3,w108],[3,2,1,6,14,7,5,13,10,68,92,28,11,15,9,99,86,104,94,98]),([w1,w2,w14,w0,w27,w4,w3],[3,2,4,6,26,7,1,8,13,10,5,20,11,9,15,92,100,98,94,109]),([w52,w2,w0,w27,w4,w3,w5],[3,6,4,1,2,5,7,11,8,13,10,26,20,61,15,46,31,24,33,117]),([w38,w1,w0,w27,w4,w3,w5],[3,4,1,2,6,7,5,9,8,13,10,26,15,20,61,38,22,37,27,117])]
noncomputable def stop_G6x10:=[([w2,w10,w6,w0,w19,w3,w5],[3,7,1,4,5,8,99,10,13,114,90,88,85,96,0]),([w69,w38,w1,w0,w4,w3,w5],[7,3,2,8,1,21,25,4,12,9,5,22,6,44,13,86,93])]
noncomputable def stop_G6x11:=[([w7,w1,w10,w6,w0,w3,w20],[2,19,1,7,12,9,3,13,189,83,34,5,11,20,22,17,6,87,85,0]),([w1,w2,w40,w9,w4,w3,w5],[7,4,9,1,8,24,12,10,18,5,36,2,87,89,93,90,86]),([w8,w1,w2,w22,w0,w3,w37],[2,6,11,13,9,1,3,10,19,85,51,57,34,15,104,94,87]),([w17,w2,w6,w22,w0,w3,w5],[3,7,2,1,6,32,5,13,10,85,20,35,21,43,19,51,89,87]),([w8,w17,w2,w10,w0,w3,w5],[2,1,6,11,13,9,3,10,19,85,21,43,51,32,35,87,89]),([w13,w1,w2,w6,w22,w0,w3],[2,3,6,14,1,7,5,13,19,10,87,28,33,27,15,85,94,142,104]),([w1,w2,w0,w159,w27,w4,w3],[3,2,4,6,26,7,1,8,13,10,5,20,11,9,15,92,100,112,94,109]),([w15,w8,w1,w2,w9,w3,w5],[6,8,2,7,4,10,1,31,85,14,5,59,19,34,13]),([w2,w9,w6,w19,w4,w3,w5],[14,13,4,2,1,8,5,3,44,10,12,36,89,90,0]),([w15,w8,w17,w2,w0,w3,w5],[6,1,2,10,4,7,5,8,85,3,19,59,55,21,20,13]),([w15,w8,w1,w2,w32,w0,w3],[6,2,30,5,10,4,1,3,19,31,85,11,9,21,60,14,145,104]),([w15,w8,w1,w2,w14,w0,w3],[6,2,30,5,10,4,1,3,19,31,85,11,9,21,60,14,145,172])]
noncomputable def stop_G6x12:=[([w12,w2,w10,w14,w6,w0,w3],[6,2,5,7,3,4,1,11,13,10,28,85,20,15,9,31,33,24,145]),([w12,w17,w2,w0,w34,w3,w5],[11,9,2,6,1,85,29,87,35,3,10,106,100]),([w12,w58,w6,w0,w4,w3,w5],[5,11,6,2,4,1,26,8,7,13,3,10,20,15,31,33,89]),([w12,w17,w2,w9,w4,w3,w5],[11,9,4,2,6,1,10,89,31,33,15,35,87,85]),([w2,w23,w6,w0,w19,w4,w5],[3,7,4,1,5,2,8,10,13,90,93,15,6,85,96,95,86,98,0]),([w2,w14,w6,w0,w19,w4,w3],[3,7,4,2,5,1,8,21,13,10,12,92,9,36,20,114,98,0]),([w112,w1,w2,w41,w0,w3,w5],[5,3,2,1,9,23,105,24,25,12,36,39,96,125,104])]
noncomputable def stop_G6x13:=[([w8,w1,w2,w32,w0,w34,w3],[19,11,13,2,9,1,3,6,10,85,21,60,39,15,104,94,100]),([w8,w1,w2,w14,w0,w34,w3],[19,11,13,2,9,1,3,6,10,85,21,60,39,15,172,94,100]),([w8,w1,w2,w28,w9,w4,w3],[4,2,6,11,13,9,3,12,101,39,14,16,10,89,87]),([w74,w1,w2,w9,w16,w4,w5],[37,8,7,6,4,1,18,14,12,2,11,23,44,10,85,111,86]),([w76,w1,w58,w0,w4,w3,w5],[4,2,6,1,5,11,3,8,26,9,7,38,29,46,31,33,10,96,98,88]),([w8,w1,w2,w28,w0,w34,w3],[19,11,13,2,9,1,3,6,10,85,21,60,39,249,94,101,87]),([w1,w21,w10,w14,w6,w0,w3],[2,6,7,4,14,1,41,5,13,19,28,11,15,85,26,3,22,27]),([w109,w1,w2,w41,w0,w4,w3],[5,3,4,2,9,12,1,24,114,87,36,34,10,98,104,101]),([w8,w1,w2,w9,w32,w4,w3],[4,2,6,11,13,9,1,3,39,10,74,34,14,16,15,85,100]),([w8,w1,w2,w9,w14,w4,w3],[4,2,6,11,13,9,1,3,39,10,74,14,16,15,85,100,121]),([w90,w38,w1,w0,w4,w3,w5],[2,3,12,1,5,21,9,4,42,23,25,7,38,22,27,20,8,116,0])]
noncomputable def stop_G6x14:=[([w1,w80,w0,w27,w4,w3,w5],[3,12,2,1,26,28,4,9,23,25,5,20,11,21,8,87,93,88,0]),([w12,w1,w2,w9,w32,w4,w3],[9,3,1,4,2,6,101,5,15,10,100,85]),([w13,w2,w6,w0,w19,w4,w3],[7,2,3,4,1,8,5,55,10,12,92,27,36,44,20,30,97,136,0])]
noncomputable def stop_G6x15:=[([w12,w2,w9,w14,w6,w4,w3],[7,4,6,2,5,14,1,3,13,10,11,9,15,46,33,85,31,24]),([w72,w1,w2,w9,w4,w3,w5],[1,4,11,2,6,13,8,5,39,9,44,75,16,34,15,10,111,85,86]),([w13,w12,w2,w9,w6,w4,w3],[13,2,4,6,14,1,5,3,10,33,85,11,27,15,84,62,16]),([w8,w1,w2,w9,w34,w3,w5],[2,1,6,11,13,8,9,4,85,19,59,66,39,5,10]),([w8,w1,w2,w9,w10,w3,w5],[2,1,6,7,4,9,8,11,85,14,43,19,34,120,89]),([w8,w17,w2,w0,w34,w3,w5],[2,1,6,9,11,13,8,3,10,19,85,59,55,21,87]),([w13,w1,w2,w60,w0,w3],[136,7,14,5,2,6,49,10,12,1,30,33,92,99,3])]
noncomputable def stop_G6x16:=[([w31,w1,w6,w0,w4,w3,w20],[4,7,9,3,2,6,5,45,13,1,47,34,18,20,48,22,37,27,17,138,87,0]),([w8,w17,w2,w9,w4,w3,w5],[4,16,1,6,9,11,13,3,43,2,10,87,59,15,35,89]),([w8,w46,w2,w0,w4,w3,w5],[7,4,6,1,2,9,21,3,8,11,10,86,38,44,30,15,98,87]),([w8,w1,w58,w0,w4,w3,w5],[4,2,9,1,6,7,26,3,8,11,13,10,32,75,96,15,98]),([w8,w1,w2,w59,w4,w3,w5],[4,2,1,10,6,11,13,14,8,5,32,38,96,9,15,98,85]),([w1,w2,w10,w0,w27,w3,w5],[3,2,1,6,26,7,4,8,13,10,5,20,11,15,9,99,85,96,94,142]),([w15,w1,w2,w0,w27,w3,w5],[10,6,8,2,30,4,5,1,3,7,26,28,20,31,13,22,99,85,86,109,104]),([w115,w1,w2,w0,w27,w3,w5],[10,6,8,2,30,4,5,1,3,7,15,26,20,31,13,22,106,238,94,109])]
noncomputable def stop_G6x17:=[([w13,w12,w2,w10,w6,w0,w3],[2,6,13,3,1,5,4,33,7,10,85,11,28,20,15,27,62,19,146]),([w73,w1,w2,w9,w4,w3,w5],[11,9,4,2,1,8,13,25,12,5,16,86,18]),([w51,w2,w47,w29,w4,w3,w5],[9,1,4,2,8,39,5,105,31,12,38,34,36,10,20,24,33]),([w12,w2,w9,w10,w6,w3,w5],[7,2,1,6,5,3,4,11,85,13,35,10,79,31,24,33,89]),([w46,w2,w6,w0,w4,w3,w5],[7,3,4,6,1,2,21,5,8,10,93,9,15,44,55,86,88,91]),([w38,w6,w0,w19,w4,w3,w5],[3,4,1,9,21,2,8,7,5,10,13,12,27,124,20,116]),([w52,w2,w6,w0,w4,w3,w5],[7,3,4,6,1,2,11,5,8,10,90,26,15,46,31,24,33,88,91]),([w8,w1,w2,w28,w22,w0,w3],[19,2,9,11,13,3,1,10,181,32,26,14,6,109,101,87]),([w52,w2,w0,w19,w4,w3,w5],[5,3,11,4,1,2,12,26,25,8,90,7,61,46,31,6,33,89,97,98])]
noncomputable def stop_G6x18:=[([w8,w1,w2,w9,w22,w3,w5],[2,1,6,7,4,9,10,8,85,14,43,39,19,34,11,89]),([w8,w1,w2,w9,w4,w3,w37],[4,2,6,11,13,9,1,3,34,10,67,66,16,14,15,85,87]),([w13,w8,w1,w2,w9,w4,w3],[2,4,6,7,1,33,5,3,39,10,85,67,14,16,30,15,87,108]),([w13,w1,w2,w22,w0,w3],[13,1,27,4,14,2,6,3,12,18,52,7,17,85,49,10,86]),([w8,w1,w2,w14,w22,w0,w3],[2,19,9,11,13,1,3,10,85,32,26,14,15,6,146,109,100]),([w51,w1,w2,w47,w4,w3,w5],[9,4,1,2,11,3,39,8,25,12,95,38,14,34,5,24,33,36]),([w1,w2,w47,w41,w4,w3,w5],[9,4,2,1,5,23,105,12,39,25,24,36,34]),([w12,w2,w59,w6,w4,w3,w5],[7,3,4,6,1,14,2,11,8,10,13,5,9,15,31,24,33,89])]
noncomputable def stop_D6:=(BN (BN (BN (BL stop_G6x0) (BN (BN (BL stop_G6x1) (BL stop_G6x2)) (BL []))) (BN (BL stop_G6x3) (BN (BL stop_G6x4) (BL stop_G6x5)))) (BN (BN (BN (BN (BL stop_G6x6) (BN (BL stop_G6x7) (BL stop_G6x8))) (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BL stop_G6x11))) (BN (BL stop_G6x12) (BL stop_G6x13))) (BN (BL stop_G6x14) (BN (BN (BL stop_G6x15) (BL stop_G6x16)) (BN (BL stop_G6x17) (BL stop_G6x18))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x1) (LL stop_B stop_W stop_I5 stop_C6x2)) levelEmpty)) (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10)) (LL stop_B stop_W stop_I5 stop_C6x11))) (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13))) (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x15) (LL stop_B stop_W stop_I5 stop_C6x16)) (LN (LL stop_B stop_W stop_I5 stop_C6x17) (LL stop_B stop_W stop_I5 stop_C6x18))))))
noncomputable def stop_G7x0:=[([w1,w21,w23,w6,w0,w4,w3,w5],[4,8,7,14,1,41,5,93,18,9,13,25,38,3,15,2,22,27,88,85]),([w25,w1,w2,w9,w0,w4,w3,w5],[1,4,14,11,2,6,13,8,5,9,17,24,37,16,15,3,115,85,139,134,173,0]),([w8,w1,w2,w23,w0,w4,w3,w5],[4,1,11,16,9,3,12,18,8,25,13,32,38,14,96,63,2,202,86,90,98,122,89]),([w7,w1,w2,w22,w0,w3,w5],[85,2,1,32,17,19,9,118,11,105,7,6,8,88,10,89,196,0])]
noncomputable def stop_G7x1:=[([w74,w1,w2,w9,w0,w4,w3,w5],[24,13,37,17,4,8,1,5,14,6,2,15,3,137,86,0]),([w1,w2,w9,w16,w4,w3,w5],[11,5,4,1,10,12,23,2,14,13,22,137,40,18,17,85,27,39,56,44,219,42,8,306,0]),([w13,w1,w2,w6,w16,w0,w4,w3],[4,23,1,2,3,12,7,5,18,10,283,136,8,92,143,168,87,0]),([w7,w1,w9,w6,w4,w3,w5],[5,12,2,1,39,16,3,7,4,9,8,176,56,17,6,22,27,13,211,89,155,88,91,0]),([w1,w2,w6,w82,w0,w4,w3,w5],[3,4,1,7,5,8,132,13,10,96,28,11,20,9,15,2,95,86,98,88,85,0]),([w45,w1,w2,w0,w4,w3,w5],[149,4,3,1,23,5,12,16,2,21,10,7,47,202,94,13,42,40,119,112,116]),([w1,w57,w2,w16,w4,w3,w5],[103,8,11,3,5,23,12,4,21,197,18,92,87,2]),([w1,w2,w40,w0,w4,w3,w20],[87,24,9,17,23,29,30,40,102,12,1,207,22,2,101,104,118,0]),([w1,w140,w2,w0,w4,w3,w5],[102,103,8,9,5,11,1,6,2,29,105,124,15,93])]
noncomputable def stop_G7x2:=[([w8,w7,w1,w2,w22,w0,w3,w5],[19,1,2,17,7,9,8,11,85,89,32,10,6,88,118,87,0]),([w1,w2,w47,w0,w4,w3,w5],[105,1,9,4,2,11,5,8,17,218,102,155,16,15,36,3,0])]
noncomputable def stop_G7x3:=[([w12,w2,w23,w6,w0,w4,w3,w5],[4,1,7,3,5,12,25,8,11,18,16,93,20,13,9,24,2,46,31,63,33,89,122]),([w7,w1,w10,w6,w0,w3,w5],[85,2,1,19,7,4,9,5,17,3,27,88,18,8,254,186,20,13,40,0]),([w8,w1,w2,w82,w0,w4,w3,w5],[4,1,11,9,3,12,8,132,13,10,32,38,96,2,86,98,0]),([w1,w2,w149,w48,w0,w4,w3,w5],[3,5,8,4,7,103,18,14,1,25,13,9,15,2,92,86,85,98]),([w2,w47,w29,w0,w4,w3,w5],[105,134,4,1,2,9,17,5,16,8,31,15,36,3,137,102,139,0]),([w1,w2,w47,w29,w0,w4,w3,w5],[9,4,2,1,5,16,23,105,14,12,36,3,139,90,102,134,0]),([w7,w1,w2,w10,w0,w3,w5],[85,2,1,123,7,19,17,4,24,37,32,9,8,3,29,89,86,141,118]),([w1,w2,w23,w6,w16,w0,w4,w5],[4,1,2,3,16,12,23,5,7,90,10,18,8,96,89,93,86,95,98,0]),([w1,w2,w14,w6,w16,w0,w4,w3],[4,23,7,18,3,12,1,5,92,8,114,179,10,108,98,96,0]),([w38,w1,w2,w16,w0,w4,w3,w5],[7,12,8,4,9,21,3,1,10,2,23,124,5,37,25,6,58,86,0]),([w52,w1,w2,w16,w0,w4,w3,w5],[5,4,1,12,23,26,3,2,11,126,10,7,93,25,6,58,8,90,86,0])]
noncomputable def stop_G7x4:=[([w31,w1,w2,w6,w0,w4,w3,w5],[1,4,3,6,7,2,5,8,13,10,86,93,18,85,20,9,15,115,88,87,91,147,210,261,260,259,0]),([w7,w1,w2,w28,w6,w0,w4,w3],[12,2,16,7,3,87,13,91,6,154,20,17,127,213,118,185,0]),([w13,w7,w1,w6,w0,w4,w3],[167,6,5,3,7,27,12,121,16,4,29,1,2,18,91,138,263,9,8,28,87,154,108,0]),([w1,w2,w9,w10,w6,w0,w3,w5],[2,1,6,4,85,14,8,7,17,19,5,11,13,3,88,89,120,0]),([w1,w2,w16,w0,w27,w4,w3,w5],[4,1,26,7,3,12,2,23,5,21,10,149,11,9,25,6,58,106,8,126,86,97]),([w30,w1,w2,w81,w0,w4,w3,w5],[24,13,3,45,8,1,25,12,6,26,86,111,4,9,38,77,87]),([w31,w7,w1,w2,w0,w4,w3,w20],[21,45,11,2,6,12,9,3,102,92,7,17,87,241,105,103]),([w30,w1,w17,w2,w0,w4,w3,w5],[3,45,1,21,8,25,32,5,4,9,29,6,87,18,11,15,86,90,88,97,91]),([w8,w7,w1,w2,w32,w0,w4,w3],[4,2,1,11,12,6,13,3,101,100,10,9,48,17,89,215,118,102,92,154,0]),([w7,w1,w2,w14,w6,w0,w4,w3],[12,2,16,1,7,3,4,100,6,91,127,20,162,152,89,147,108,118,0]),([w30,w1,w2,w23,w6,w0,w4,w5],[3,4,8,90,25,93,6,14,268,7,15,5,255,86,97]),([w8,w7,w1,w2,w28,w0,w4,w3],[4,2,11,12,6,13,3,9,101,87,10,48,1,17,89,185,118,102,92,0])]
noncomputable def stop_G7x5:=[([w7,w1,w46,w2,w0,w4,w3,w5],[4,1,12,21,3,153,8,102,10,9,17,115,91,0]),([w15,w1,w2,w9,w0,w3,w5],[139,6,8,7,2,1,4,22,18,17,14,53,13,301,56,96,49,3,120,128,104,0]),([w15,w1,w2,w23,w0,w3,w5],[96,17,25,1,8,7,31,128,3,5,22,99,95,13,2,90,85,0]),([w7,w33,w1,w28,w0,w4,w3],[87,12,2,11,29,6,1,4,9,5,3,92,247,85,26,7,17,91,127,161]),([w1,w2,w10,w6,w16,w0,w3,w5],[1,12,5,7,3,2,4,23,18,99,10,114,11,85,8,96,0]),([w15,w1,w2,w6,w16,w0,w3,w5],[1,12,4,10,2,23,7,5,18,3,286,96,31,120,8,128,86,168,0]),([w31,w1,w17,w2,w0,w4,w3,w5],[45,1,21,5,29,6,10,32,8,4,9,87,18,25,11,15,90,100,86,103,97,98])]
noncomputable def stop_G7x6:=[([w7,w1,w40,w6,w0,w4,w3,w5],[4,8,7,9,17,3,1,5,37,171,87,20,30,2,22,93,89,0]),([w1,w2,w9,w10,w0,w3,w5],[85,2,1,6,7,8,4,24,9,17,14,13,18,27,3,56,89,86,141,94,142,0]),([w1,w2,w9,w6,w16,w4,w3,w5],[4,1,14,2,3,12,23,7,5,42,10,28,90,11,89,18,8,137,0]),([w1,w2,w0,w102,w4,w3,w5],[103,11,23,3,5,1,6,2,21,4,12,26,92,29,126,244]),([w15,w1,w2,w9,w6,w0,w3,w5],[2,1,6,4,7,5,8,14,17,13,19,85,28,120,31,3,88,180,0]),([w1,w2,w10,w23,w6,w0,w3,w5],[3,1,4,5,7,8,25,141,14,13,11,2,99,114,90,96,0]),([w15,w1,w2,w23,w6,w0,w3,w5],[10,8,4,1,7,5,128,14,3,13,25,99,28,31,2,96,178]),([w1,w2,w59,w6,w0,w4,w3,w5],[4,2,1,6,14,7,5,8,17,13,136,28,93,11,9,15,3,90,137,86,97,0]),([w45,w1,w2,w6,w0,w4,w3,w5],[14,4,2,1,3,16,5,7,18,8,13,28,21,26,15,10,99,88,86,92,91,0]),([w1,w2,w9,w14,w6,w0,w4,w3],[2,4,6,1,7,5,14,17,108,13,16,28,15,3,100,127,89,121,0]),([w1,w2,w23,w14,w6,w0,w4,w3],[3,4,12,8,14,1,7,18,5,92,25,9,2,114,90,98,96])]
noncomputable def stop_G7x7:=[([w13,w1,w2,w9,w6,w0,w4,w3],[2,4,6,1,7,5,14,17,121,13,16,28,138,15,3,87,108,180,0]),([w13,w1,w2,w23,w6,w0,w4,w3],[3,4,1,12,14,8,7,5,143,25,28,27,2,92,178,98,0]),([w1,w141,w17,w2,w0,w4,w3,w5],[5,29,45,1,21,25,8,32,18,4,9,3,87,11,6,15,96,111,86,98]),([w1,w2,w97,w6,w0,w4,w3,w5],[4,1,14,2,7,5,16,3,18,8,13,28,11,9,15,25,6,10,149,88,96,85,91,92,86,98]),([w1,w93,w2,w16,w0,w4,w3,w5],[26,4,8,12,7,3,5,149,103,97,1,115,98,87,92,91,0])]
noncomputable def stop_G7x8:=[([w7,w1,w14,w6,w0,w4,w3],[12,2,16,7,5,29,1,9,4,40,8,108,91,22,18,30,161,264,127,28,100,162,133,0]),([w1,w2,w153,w0,w4,w3,w5],[101,86,25,1,4,24,12,13,6,16,11,10,3,97,89]),([w1,w17,w2,w0,w4,w3,w20],[87,6,29,12,1,40,9,4,2,101,8,21,32,11,22,37,89,118,104,98,92,0]),([w1,w2,w0,w43,w27,w4,w3,w5],[3,4,2,8,6,12,7,10,1,126,18,11,5,103,95,86,97,190,0]),([w7,w1,w2,w9,w4,w3,w5],[134,6,12,7,4,3,39,2,1,22,8,176,16,17,56,37,43,30,24,89,88,93,87,0])]
noncomputable def stop_G7x9:=[([w30,w12,w2,w6,w0,w4,w3,w5],[45,8,7,3,24,1,25,31,4,5,93,13,18,2,20,9,15,6,64,46,33]),([w7,w1,w28,w6,w0,w4,w3],[12,2,16,154,4,27,7,1,29,5,40,13,8,22,91,18,127,271,28,87,167,213,0]),([w1,w2,w9,w14,w0,w4,w3],[11,9,1,2,6,12,13,8,17,18,14,108,4,299,22,96,24,173,3,39,94,92,0]),([w7,w17,w6,w0,w4,w3,w5],[87,9,6,12,1,3,7,5,4,2,16,22,37,29,85,41,276,18,17,100,277,93,91,0]),([w25,w7,w1,w6,w0,w4,w3,w5],[1,4,5,3,2,7,9,6,17,13,90,93,16,20,48,22,78,27,8,85,88,91,161,216,0]),([w7,w1,w2,w10,w6,w0,w3,w5],[2,1,19,17,85,7,3,88,6,8,20,87,123,89,158,118,0]),([w8,w30,w1,w2,w0,w4,w3,w5],[1,45,24,13,8,3,25,4,6,9,86,111,38,14,18,15,64,87,88,91,257]),([w30,w1,w2,w10,w6,w0,w3,w5],[3,8,170,13,4,14,6,123,7,18,86,9,10,90,88,256]),([w8,w7,w1,w2,w0,w4,w3,w37],[4,2,1,16,12,7,11,9,3,101,6,87,10,17,154,134,106,102,0]),([w8,w1,w2,w0,w4,w3,w20],[101,2,4,9,1,107,11,16,3,6,8,12,37,29,34,24,69,87,98,92,187,0]),([w7,w1,w2,w41,w0,w4,w3,w5],[12,2,1,24,87,8,9,3,102,37,17,85,10,155,88,0])]
noncomputable def stop_G7x10:=[([w8,w31,w1,w2,w0,w4,w3,w5],[45,1,11,2,6,13,8,9,4,5,86,103,38,18,25,15,3,10,87,101,97,98,150,0]),([w13,w1,w2,w9,w0,w4,w3],[134,6,7,4,2,27,17,1,8,18,14,52,180,298,3,121,92,98,0]),([w13,w1,w2,w23,w0,w4,w3],[136,3,12,4,143,33,27,30,25,5,14,49,86,96,2,90,93,104,110]),([w8,w7,w1,w2,w9,w4,w3,w5],[4,2,1,16,3,12,11,176,6,8,89,7,17,87,139,134,0]),([w15,w7,w1,w6,w0,w3,w5],[167,19,2,3,5,7,22,17,4,214,1,120,18,88,267,8,85,0]),([w7,w1,w2,w9,w6,w4,w3,w5],[4,2,1,14,3,12,16,7,134,6,8,89,139,113,0]),([w2,w6,w16,w0,w19,w4,w3,w5],[4,1,5,21,7,3,12,18,23,90,86,10,13,8,93,98,89,0]),([w1,w2,w6,w0,w43,w4,w3,w5],[3,4,2,8,6,12,7,10,1,93,95,20,13,26,5,135,115,86,228,97,190,0]),([w1,w2,w0,w19,w43,w4,w3,w5],[3,1,12,2,26,21,23,4,10,95,103,54,18,20,90,58,86,115,0]),([w52,w1,w2,w0,w43,w4,w3,w5],[3,23,4,2,6,1,12,18,29,26,10,7,11,5,126,0]),([w8,w7,w1,w2,w0,w34,w3,w5],[2,1,19,11,9,3,8,224,6,85,21,10,7,48,89,139,106,215,107,87,0])]
noncomputable def stop_G7x11:=[([w8,w1,w2,w10,w0,w3,w5],[85,2,1,7,9,19,4,24,8,12,10,6,3,18,27,32,14,94,123,13,25,40,120,86,141,0]),([w69,w1,w2,w0,w19,w4,w3,w5],[3,1,12,21,18,25,86,23,4,131,93,26,44,97,115,101,95,88,91,0]),([w15,w8,w1,w2,w6,w0,w3,w5],[6,8,10,2,4,7,1,19,3,85,5,13,14,28,31,20,107,148,140,120,0]),([w15,w25,w1,w2,w6,w0,w3,w5],[10,8,2,6,4,14,1,3,7,99,5,13,19,28,31,96,199,133,140,128,194]),([w12,w1,w2,w58,w0,w4,w3,w5],[12,6,2,23,1,4,26,10,11,3,95,90,29,89,115,0])]
noncomputable def stop_G7x12:=[([w1,w2,w6,w22,w0,w3,w5],[85,2,1,4,3,5,14,19,8,110,6,281,13,196,10,89,107,86,0]),([w8,w1,w2,w10,w6,w0,w3,w5],[2,1,19,3,5,4,7,85,10,14,11,20,6,35,120,89,123,158,0]),([w25,w1,w2,w10,w6,w0,w3,w5],[3,1,14,2,6,4,8,99,19,5,90,10,170,128,114,123,158,0]),([w25,w1,w2,w60,w6,w0,w3,w5],[3,1,14,4,2,6,8,99,16,5,90,96,10,170,88,110,98,0]),([w15,w8,w1,w2,w0,w3,w5],[107,6,3,7,5,2,1,53,4,22,8,19,25,85,17,18,214,21,14,96,128,120,109,0]),([w13,w1,w2,w10,w6,w0,w3],[123,3,6,2,14,1,13,4,5,17,8,19,182,10,290,133,158,146,0]),([w15,w25,w1,w2,w0,w3,w5],[96,14,8,3,17,7,2,6,5,31,1,22,99,53,289,19,95,85,109,104,0]),([w1,w80,w2,w0,w19,w4,w3,w5],[3,12,42,1,21,4,23,25,2,9,50,20,11,5,124,87,8,86,92,0])]
noncomputable def stop_G7x13:=[([w1,w2,w60,w6,w0,w3,w5],[99,10,8,2,1,6,5,110,85,3,13,14,16,170,90,88,0]),([w1,w6,w0,w104,w4,w3,w5],[282,99,1,16,3,2,14,88,7,5,110,85,91]),([w1,w2,w6,w0,w158,w4,w3,w5],[3,4,2,1,14,16,99,5,21,7,30,15,35,10,160,106,110,85,91]),([w1,w2,w0,w27,w4,w3,w5],[29,4,2,1,6,26,21,10,12,8,13,115,47,5,7,94,193,11,126,9,40,119,112,124,0]),([w1,w2,w6,w0,w27,w4,w3,w5],[3,4,2,1,6,7,5,8,13,10,28,21,20,26,15,115,99,124,193,88,92,91,0]),([w1,w2,w0,w19,w27,w4,w3,w5],[3,12,42,1,26,21,4,2,54,25,50,8,5,20,7,9,131,101,126,116,86,97,0]),([w8,w1,w2,w9,w6,w4,w3,w5],[4,2,1,16,3,5,7,8,39,13,6,10,89,14,34,28,20,11,15,0]),([w8,w1,w2,w22,w0,w3,w5],[85,2,1,7,9,19,4,10,8,107,11,6,296,3,32,14,94,86,89,0]),([w8,w1,w2,w40,w0,w4,w3,w5],[4,1,7,9,3,12,24,8,29,10,87,38,86,103,18,36,2,90,97,89,0]),([w1,w2,w154,w0,w4,w3,w5],[102,131,8,11,13,1,9,85,2,14,103]),([w8,w1,w2,w6,w22,w0,w3,w5],[2,1,19,4,3,5,7,85,10,14,11,20,6,35,89,120,110,0]),([w1,w139,w57,w2,w0,w4,w3,w5],[21,5,17,8,11,1,4,9,18,2,87,92,15,85,88])]
noncomputable def stop_G7x14:=[([w8,w1,w2,w6,w32,w0,w4,w3],[4,2,16,1,3,5,7,13,10,108,14,28,20,15,6,100,127,121,85,140,110,0]),([w13,w8,w1,w2,w6,w0,w4,w3],[2,4,6,3,1,7,16,5,107,87,14,28,20,41,108,138,85,121,0]),([w25,w1,w2,w6,w152,w0,w4,w3],[3,4,14,8,179,5,1,7,92,16,15,10,98,91,140,110,86,96]),([w13,w25,w1,w2,w6,w0,w4,w3],[3,4,14,2,6,1,8,7,5,92,16,28,30,15,10,175,90,133,194,98,143,0]),([w8,w12,w17,w2,w0,w4,w3,w5],[4,2,1,6,85,31,9,16,29,33,15,35,3,10,87,89,100,0]),([w8,w12,w1,w2,w9,w4,w3,w5],[2,1,4,6,89,3,5,16,101,14,7,15,10,85,200,0]),([w120,w1,w2,w48,w0,w4,w3,w5],[37,3,8,4,14,5,103,7,92,16,13,15,1,86,85,91,98]),([w8,w1,w2,w28,w0,w4,w3],[4,2,16,9,11,1,29,13,8,10,12,18,101,24,22,6,40,154,87,14,94,109,97,92,0]),([w51,w1,w2,w29,w0,w4,w3,w5],[38,4,2,16,1,5,3,23,12,105,160,14,20,36,102,169,0]),([w1,w2,w40,w6,w0,w4,w3,w5],[3,4,8,7,5,1,93,87,85,20,30,9,15,36,2,86,10,132,90,88,258,100,0]),([w45,w1,w2,w16,w0,w4,w3,w5],[26,7,4,1,12,23,5,21,3,149,10,8,115,16])]
noncomputable def stop_G7x15:=[([w1,w21,w14,w6,w0,w4,w3],[152,6,14,41,4,2,8,7,9,1,5,16,127,278,206,108,91,3,15,0]),([w31,w7,w1,w6,w0,w4,w3,w5],[1,4,7,9,2,17,5,3,6,13,93,85,28,64,20,22,37,27,8,210,115,88,87,91,161,0]),([w31,w7,w33,w1,w0,w4,w3,w5],[12,21,11,6,4,3,198,5,9,103,38,7,92,136,85,87,0]),([w8,w54,w1,w2,w0,w4,w3,w5],[12,1,9,2,23,4,3,7,85,11,131,97,32,29,36,10,8,219,98,201,122,0]),([w1,w2,w41,w0,w4,w3,w5],[153,4,8,86,10,5,1,97,9,12,95,132,14,87,89,119,112,0]),([w25,w1,w21,w6,w0,w4,w3,w5],[1,4,41,14,7,8,5,93,9,13,149,16,3,15,22,27,85,88,91,206]),([w8,w1,w2,w32,w0,w4,w3],[4,2,16,9,11,1,29,13,8,10,12,18,107,24,6,127,100,14,108,94,27,40,97,92,109,0]),([w8,w1,w2,w14,w0,w4,w3],[4,2,16,9,11,1,29,13,8,10,12,18,150,24,22,6,127,100,14,108,94,109,121,97,92,0]),([w8,w12,w1,w2,w0,w34,w3,w5],[2,1,6,4,9,85,19,5,3,7,29,11,46,35,10,200,106,222,101,0]),([w1,w17,w2,w28,w0,w4,w3],[87,12,29,6,1,10,2,5,4,22,32,21,8,89,11,18,154,94,109,97,92]),([w51,w2,w29,w0,w4,w3,w5],[105,169,16,2,9,160,102,38,5,3,14,15,36,35,11,0])]
noncomputable def stop_G7x16:=[([w12,w2,w14,w6,w0,w4,w3],[4,2,6,5,7,10,1,11,12,8,3,13,108,31,16,127,133,18,24,275,20,25,184,230,147,0]),([w7,w30,w1,w6,w0,w4,w3,w5],[8,4,5,3,93,7,9,88,91,20,48,90]),([w1,w2,w97,w9,w0,w4,w3,w5],[11,4,5,1,23,2,30,17,9,16,18,12,6,3,137,155,89,95,0]),([w51,w12,w1,w2,w0,w4,w3,w5],[9,12,16,2,23,1,38,4,102,5,29,11,36,3,10,106,218,99]),([w90,w1,w2,w0,w19,w4,w3,w5],[3,12,42,1,2,26,4,50,23,5,25,9,20,21,11,87,8,101,92,90,115,97,0]),([w25,w12,w2,w6,w0,w4,w3,w5],[1,4,7,3,6,2,11,5,8,13,10,93,16,20,9,15,46,31,71,33,273,85,177,191,147,0]),([w13,w12,w2,w6,w0,w4,w3],[133,6,7,3,5,33,2,4,121,12,1,16,25,8,138,18,52,280,11,20,143,147,205,0]),([w7,w1,w23,w6,w0,w4,w3,w5],[4,8,5,3,7,17,29,1,9,18,171,13,2,48,22,27,90,93,265]),([w1,w2,w9,w23,w0,w4,w3,w5],[11,4,9,1,8,18,17,13,16,14,89,63,15,3,2,95,90,155,0])]
noncomputable def stop_G7x17:=[([w8,w12,w1,w2,w32,w0,w4,w3],[4,2,16,9,1,101,5,3,100,29,11,46,15,6,10,222,240,85,0]),([w1,w2,w16,w0,w102,w4,w3,w5],[5,11,1,4,21,23,26,12,3,103,8,87,117]),([w130,w12,w1,w2,w0,w4,w3,w5],[38,23,4,2,6,1,9,11,105,14,5,31,15,3,10,124,125,103]),([w15,w12,w2,w6,w0,w3,w5],[133,6,7,3,5,31,2,1,85,25,17,8,19,120,18,53,203,4,20,223,128,0]),([w76,w54,w1,w2,w0,w4,w3,w5],[4,1,9,2,11,3,8,85,131,97,7,21,14,5,46,15,36,10,88,89,197,98,92,91,0]),([w54,w12,w2,w6,w0,w4,w3,w5],[12,1,5,11,4,23,2,85,3,10,36,31,24,33,8,122,246,115,294,0]),([w2,w98,w29,w0,w3,w5],[114,123,19,105,2,10,9,5,14,1,36,35,88,90]),([w1,w2,w98,w29,w0,w3,w5],[99,123,3,105,1,2,19,5,10,14,88,35,114,90]),([w30,w1,w2,w9,w0,w4,w3,w5],[24,13,45,8,1,14,5,6,42,9,17,4,89,18,15,64,3,93,90,87,0])]
noncomputable def stop_G7x18:=[([w8,w1,w2,w6,w0,w4,w3,w37],[4,2,1,16,3,5,7,107,6,87,34,28,20,41,138,108,121,85,0]),([w25,w1,w2,w6,w0,w160,w3,w5],[3,1,14,2,6,8,7,5,13,99,19,28,11,96,93,199,133,140,128,98]),([w25,w1,w2,w6,w0,w4,w3,w108],[3,4,14,1,2,6,7,5,92,175,68,28,30,15,10,86,143,99,133,96,0]),([w12,w2,w29,w0,w4,w3,w5],[105,169,12,1,9,90,4,23,3,38,11,160,102,0]),([w13,w1,w2,w10,w0,w3],[123,3,6,182,2,4,1,17,175,13,5,52,10,181,27,86,0])]
noncomputable def stop_G7x19:=[([w1,w21,w10,w6,w0,w3,w5],[85,2,1,123,14,41,19,5,12,9,8,279,7,3,6,22,4,203,0]),([w74,w1,w2,w6,w0,w4,w3,w5],[3,4,1,14,8,7,5,137,13,96,85,2,28,11,9,15,10,93,90,88,86,98]),([w13,w8,w1,w2,w0,w4,w3],[107,6,29,7,5,2,4,52,10,1,8,16,12,138,18,121,87,14,108,98,92,0]),([w73,w1,w2,w6,w0,w4,w3,w5],[2,4,1,16,5,7,25,8,29,18,13,99,3,28,11,9,15,136,122,88,86,97,0]),([w13,w25,w1,w2,w0,w4,w3],[136,3,4,14,12,7,5,2,6,49,92,30,10,175,16,104,90,93,96,0]),([w51,w1,w2,w0,w4,w3,w5],[105,169,4,16,9,2,1,29,38,5,160,102,14,15,36,35,0]),([w7,w55,w1,w2,w0,w4,w3,w20],[12,32,2,4,3,9,253,102,7,92,17,101,85,103])]
noncomputable def stop_G7x20:=[([w12,w2,w9,w6,w4,w3,w5],[14,13,4,2,1,6,5,3,11,8,12,25,89,31,16,33,18,17,24,302,300,113,0]),([w17,w2,w6,w0,w4,w3,w5],[87,6,3,148,7,8,32,12,21,1,16,25,5,18,43,4,89,90,91,100,0]),([w72,w8,w1,w2,w0,w4,w3,w5],[1,4,11,9,3,8,132,13,10,16,32,38,96,15,107,85,150,86,98,0]),([w8,w1,w2,w0,w4,w3,w37],[107,6,11,9,29,2,4,10,1,16,12,7,5,8,295,138,87,34,121,98,108,0]),([w8,w7,w1,w2,w0,w4,w3,w20],[4,2,16,7,1,12,11,9,3,101,6,87,69,17,187,85,134,106,0]),([w31,w1,w2,w0,w4,w3,w20],[102,21,45,7,29,198,6,12,40,23,1,9,2,47,22,92,101,104,118,87,0])]
noncomputable def stop_G7x21:=[([w12,w2,w10,w6,w0,w3,w5],[85,2,1,11,5,4,10,6,12,8,7,3,19,33,18,24,142,20,31,25,303,141,177,0]),([w7,w1,w6,w0,w4,w3,w20],[167,6,7,9,3,12,162,16,272,4,188,2,8,91,5,87,161,209,88,0])]
noncomputable def stop_G7x22:=[([w8,w1,w2,w0,w34,w3,w5],[107,6,11,9,29,2,1,10,4,19,8,85,7,297,21,39,5,120,96,148,109,89,0]),([w72,w1,w2,w6,w0,w4,w3,w5],[4,1,3,2,6,7,5,8,13,10,14,16,28,11,20,9,15,96,126,85,88,92,91,95,86,132,98,0]),([w8,w1,w2,w14,w6,w0,w4,w3],[4,2,16,3,5,7,1,13,10,100,121,14,28,20,15,6,127,85,152,110,108,0]),([w25,w1,w2,w23,w6,w0,w4,w5],[3,4,1,14,2,6,8,90,16,5,19,68,15,10,93,96,86,98]),([w25,w1,w2,w14,w6,w0,w4,w3],[3,4,14,8,179,5,1,7,92,16,15,10,143,114,152,110,96]),([w117,w1,w2,w6,w0,w4,w3,w5],[16,3,17,1,39,2,5,7,13,99,21,80,35,106,110,88,91,85]),([w2,w6,w0,w19,w4,w3,w5],[10,7,4,2,1,50,21,5,8,90,3,55,54,201,86,116,226,225,42,44,85,227,0]),([w1,w2,w58,w0,w4,w3,w5],[86,1,13,10,11,2,6,8,3,4,26,12,126,95,97]),([w1,w46,w2,w0,w4,w3,w5],[86,1,10,124,23,5,4,12,2,6,97,9,21,3,95,115,0]),([w131,w1,w2,w0,w4,w3,w5],[99,106,6,1,3,2,23,11,29,160,5]),([w38,w1,w2,w0,w4,w3,w5],[7,3,12,6,2,8,4,1,25,21,9,124,232,22,37,27,86,5,13,40,119,129,112,115,0]),([w38,w1,w2,w0,w19,w4,w3,w5],[3,12,42,1,21,4,2,54,25,9,50,8,124,5,7,86,116,0]),([w52,w1,w2,w0,w4,w3,w5],[5,3,4,2,6,1,23,12,47,11,29,10,229,126,8,86,7,31,24,33,40,90,119,129,112,0])]
noncomputable def stop_G7x23:=[([w8,w1,w2,w9,w4,w3,w5],[4,2,1,6,7,22,3,12,18,8,39,24,25,56,13,89,16,27,17,40,43,176,0]),([w8,w17,w2,w0,w4,w3,w5],[87,6,1,12,3,21,32,9,11,25,8,13,4,2,16,89,43,24,22,18,100,0]),([w1,w2,w10,w14,w6,w0,w3],[3,2,291,6,17,1,14,4,8,5,30,40,19,123,192,140,13,145,114,186,0]),([w15,w1,w2,w14,w6,w0,w3],[152,3,6,2,14,8,12,7,4,1,19,288,5,40,287,133,17,158,163,96,0]),([w2,w99,w29,w0,w4,w3],[114,152,102,14,9,1,5,3,92,15,36,95,91,90,86]),([w1,w2,w99,w29,w0,w4,w3],[102,152,3,12,14,5,9,4,1,92,91,36,95,114,90]),([w8,w17,w2,w6,w0,w4,w3,w5],[4,2,1,16,7,5,3,8,89,6,13,10,100,20,15,87,148,0]),([w8,w1,w2,w6,w0,w34,w3,w5],[2,1,4,19,3,5,7,107,6,85,39,28,11,20,41,8,148,140,120,0]),([w8,w25,w1,w2,w0,w4,w3,w5],[1,4,3,2,6,11,13,8,10,96,90,32,38,14,24,37,16,9,15,85,107,86,98,150,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BL stop_G7x4) (BL stop_G7x5))) (BN (BN (BL stop_G7x6) (BL stop_G7x7)) (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BL stop_G7x10)))) (BN (BN (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BL stop_G7x13)) (BN (BN (BL stop_G7x14) (BL stop_G7x15)) (BL stop_G7x16))) (BN (BL stop_G7x17) (BN (BN (BL stop_G7x18) (BN (BL stop_G7x19) (BL stop_G7x20))) (BN (BN (BL stop_G7x21) (BL stop_G7x22)) (BL stop_G7x23))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9)) (LL stop_B stop_W stop_I6 stop_C7x10)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12)) (LL stop_B stop_W stop_I6 stop_C7x13)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15)) (LL stop_B stop_W stop_I6 stop_C7x16))) (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LN (LL stop_B stop_W stop_I6 stop_C7x19) (LL stop_B stop_W stop_I6 stop_C7x20))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LL stop_B stop_W stop_I6 stop_C7x22)) (LL stop_B stop_W stop_I6 stop_C7x23))))))
noncomputable def stop_G8x0:=[([w1,w57,w2,w0,w4,w3,w5],[88,8,6,130,91,11,5,12,2,1,32,16,93,4,17,18,157,86,87,0]),([w1,w142,w2,w0,w4,w3,w5],[93,86,90,95,91,7,9,11,88,15,35,97]),([w127,w1,w2,w0,w4,w3,w5],[99,91,7,95,93,9,86,88,11,15,35,94]),([w1,w2,w9,w0,w4,w3,w5],[113,2,17,1,6,11,9,8,144,4,139,137,134,22,173,12,27,85,3,14,86,0]),([w1,w2,w23,w0,w4,w3,w5],[86,90,1,25,95,97,12,4,7,11,3,8,63,16,2,116]),([w1,w138,w2,w0,w4,w3,w5],[101,86,1,24,13,18,4,10,12,3,90,2,116,119,94,89,97,0]),([w123,w1,w2,w0,w4,w3,w5],[85,91,7,2,9,11,105,88,94,15,26,35]),([w118,w1,w2,w0,w4,w3,w5],[99,106,24,10,9,7,1,95,94,3,111]),([w114,w1,w2,w0,w4,w3,w5],[85,103,7,2,9,94,11,1,131,35,117]),([w1,w2,w6,w16,w0,w4,w3,w5],[90,4,8,5,3,12,1,7,2,10,113,18,23,92,234,86,233,42,85,168,97,245,0]),([w33,w1,w2,w16,w0,w4,w3,w5],[92,12,23,11,21,1,5,4,3,90,103,157,18,8,86,7,0])]
noncomputable def stop_G8x1:=[([w7,w1,w2,w147,w0,w4,w3,w5],[87,85,1,2,30,105,3,164,9,11,6,12,88,94]),([w7,w1,w2,w6,w0,w4,w3,w5],[88,6,8,7,3,130,12,91,16,113,4,171,2,95,87,151,159,0]),([w30,w1,w2,w6,w0,w4,w3,w5],[92,3,4,8,7,88,90,14,6,5,91,15,95,17,42,93,89,86,0]),([w7,w1,w2,w28,w0,w4,w3],[212,11,2,17,16,1,92,13,9,4,12,187,32,185,118,6,159,3,37,102,91,87,85,95,0]),([w7,w77,w1,w2,w0,w4,w3,w5],[85,2,1,164,32,105,224,7,118,16,6,88,11,89]),([w7,w1,w17,w2,w0,w4,w3,w5],[87,6,12,1,3,23,2,130,4,9,32,21,85,148,153,11,48,22,17,95,100,0]),([w55,w1,w2,w0,w61,w4,w5],[131,95,3,8,9,7,1,97,2,90,11,4,103,86])]
noncomputable def stop_G8x2:=[([w7,w1,w2,w40,w0,w4,w3,w5],[87,105,1,24,17,3,9,166,12,4,153,7,8,2,93,97,0]),([w1,w2,w9,w6,w0,w4,w3,w5],[4,2,8,6,113,1,12,144,5,17,16,7,14,305,304,137,155,85,173,3,0]),([w1,w2,w23,w6,w0,w4,w3,w5],[90,3,4,8,1,5,25,12,7,178,16,14,92,17,99,195,2,95,89,86,97,0]),([w69,w1,w2,w16,w0,w4,w3,w5],[103,95,50,7,8,3,18,92,21,149,11,13,12,1,90,86,165,87,91,0])]
noncomputable def stop_G8x3:=[([w7,w1,w6,w0,w4,w3,w5],[130,4,2,1,16,113,17,9,5,88,171,91,3,8,7,85,161,22,27,183,0]),([w7,w33,w1,w0,w4,w3,w5],[88,6,23,11,91,130,5,3,12,157,2,93,4,87,7,37,8,89,90,95,0]),([w121,w7,w1,w2,w0,w4,w3,w5],[105,21,1,164,6,7,65,85,88,11,2,118,106,87,159]),([w30,w12,w1,w2,w0,w4,w3,w5],[102,12,90,3,4,1,23,5,25,24,38,105,93,2,85,125,0]),([w7,w55,w1,w2,w0,w4,w3,w5],[105,153,1,4,3,102,32,12,7,8,93,2,71,9,17,217,89,0]),([w7,w1,w2,w0,w61,w4,w3,w5],[103,85,7,102,73,3,164,32,11,95,93]),([w129,w1,w2,w0,w4,w3,w5],[86,91,14,95,93,7,9,3,88,5,15,6,35,97,111]),([w122,w1,w2,w0,w4,w3,w5],[105,91,16,2,11,9,29,88,5,94,70,15,36,35,102,135,0]),([w1,w2,w16,w0,w19,w4,w3,w5],[95,1,26,12,90,4,3,23,21,9,50,97,86,54,5,10,93,89,0]),([w1,w2,w0,w43,w4,w3,w5],[165,11,1,4,12,2,13,8,103,6,86,47,10,18,126,3,190,97,0]),([w8,w7,w1,w2,w0,w4,w3,w5],[4,2,1,16,11,12,9,3,8,30,85,40,29,87,6,113,24,22,37,102,130,107,88,10,93,122,132,150,101,91,159,0]),([w31,w1,w2,w0,w4,w3,w5],[95,21,1,86,97,9,2,6,13,10,4,12,5,8,124,26,16,11,3,93,94,165,119,112,0])]
noncomputable def stop_G8x4:=[([w1,w2,w16,w0,w61,w4,w5],[85,97,21,1,47,3,7,10,42,6,11,88,2,76,4,8,111,104,117]),([w1,w2,w10,w6,w0,w3,w5],[174,3,2,8,6,1,17,14,123,5,4,99,30,19,85,158,10,221,186,86,141,94,0]),([w15,w1,w2,w6,w0,w3,w5],[156,3,6,14,88,7,8,223,19,128,4,2,5,120,17,1,174,109,0]),([w1,w2,w0,w157,w4,w3,w5],[99,106,10,6,1,5,2,3,94,30,21,125,85]),([w1,w2,w0,w104,w4,w3,w5],[106,11,88,8,6,3,2,99,94,7,1,103,86,0]),([w1,w2,w0,w4,w162,w3,w5],[103,94,42,13,131,8,11,3,10,1,88,73,6,95,112,0]),([w1,w2,w0,w4,w161,w3,w5],[85,103,2,3,5,94,125,1,35,99]),([w1,w2,w10,w0,w3,w5],[94,2,13,10,174,5,8,1,6,17,24,9,141,3,86,85,95,88,0]),([w1,w2,w6,w0,w61,w4,w3,w5],[103,85,3,7,156,16,6,14,1,5,131,110,90]),([w1,w2,w40,w0,w4,w3,w5],[86,1,24,95,13,12,97,166,10,4,153,5,8,2,93,0])]
noncomputable def stop_G8x5:=[([w1,w2,w48,w0,w4,w3,w5],[88,3,6,8,144,91,50,113,4,16,2,54,93,7,5,18,86,0]),([w7,w30,w1,w2,w0,w4,w3,w5],[105,93,12,11,8,3,91,32,88,7,6,102,37,9,29,90,0]),([w2,w29,w0,w4,w3,w5],[88,3,91,11,16,5,14,2,95,90,4,1,9,15,36,35,17,0]),([w1,w2,w29,w0,w4,w3,w5],[90,88,3,91,16,5,4,2,1,14,95,9,15,35,17,94,0]),([w31,w7,w1,w2,w0,w4,w3,w5],[105,21,1,45,13,12,102,29,166,3,9,23,93,17,165,124,89,87,91,159,0]),([w1,w21,w6,w0,w4,w3,w5],[88,6,8,14,91,7,41,113,9,144,16,93,5,4,2,3,15,18,89,0]),([w12,w2,w6,w0,w4,w3,w5],[113,2,1,4,6,12,11,85,7,5,3,293,13,8,191,10,177,16,122,147,31,33,135,116,0]),([w1,w144,w2,w0,w4,w3,w5],[105,103,102,9,6,2,14,13,25,1,23,93,5,15,86]),([w8,w12,w1,w2,w0,w4,w3,w5],[85,2,1,4,9,101,16,18,3,11,12,25,6,8,122,7,29,24,95,90,113,157,144,125,204,132,0]),([w54,w1,w2,w0,w4,w3,w5],[95,90,1,86,24,97,12,4,10,26,7,3,8,21,116,94,89,112,0])]
noncomputable def stop_G8x6:=[([w76,w12,w1,w2,w0,w4,w3,w5],[85,2,1,12,6,4,23,9,122,3,11,18,25,8,87,14,46,24,27,40,113,92,130,106,99,95,147,0]),([w54,w12,w1,w2,w0,w4,w3,w5],[85,1,95,12,26,4,2,23,9,11,101,10,3,90,5,220,122,0]),([w12,w1,w96,w2,w0,w4,w3,w5],[105,1,90,4,23,9,12,10,24,38,70,102,122,5,6,89,0]),([w55,w1,w21,w2,w0,w4,w3,w5],[92,95,12,1,37,10,13,14,8,7,144,103,90,3,91])]
noncomputable def stop_G8x7:=[([w8,w1,w2,w6,w0,w4,w3,w5],[4,2,1,16,3,5,30,12,8,130,10,113,107,6,132,85,14,151,122,7,150,88,91,0]),([w119,w1,w2,w6,w0,w4,w3,w5],[99,156,3,39,65,1,2,85,5,88,7,110,285,174,151]),([w25,w1,w2,w6,w0,w4,w3,w5],[90,3,4,8,14,5,1,2,6,12,92,13,17,284,216,99,16,7,95,89,88,91,151,86,97,0]),([w1,w17,w2,w0,w4,w3,w5],[130,4,1,2,6,5,10,23,87,12,157,153,21,148,3,32,22,8,85,101,11,40,94,86,100,0]),([w1,w143,w2,w0,w4,w3,w5],[103,90,3,8,5,92,6,2,24,1,29,95,9,15,17,94,119,112,0]),([w1,w2,w14,w6,w0,w4,w3],[184,3,2,4,6,92,1,5,8,140,12,14,16,13,40,110,108,18,17,183,97,151,94,109,0]),([w8,w1,w2,w0,w4,w3,w5],[4,2,1,130,113,16,9,107,12,8,11,85,10,132,6,150,3,32,14,94,86,119,112,122,0]),([w25,w1,w2,w0,w4,w3,w5],[86,90,95,1,97,14,11,4,7,3,12,8,16,2,6,10,94,93,119,112]),([w1,w2,w81,w0,w4,w3,w5],[85,2,1,7,4,10,12,6,24,8,3,38,47,239,243,236,9,113,122,86,0])]
noncomputable def stop_G8x8:=[([w7,w1,w2,w0,w4,w3,w20],[164,11,6,235,9,2,17,91,32,16,1,207,4,101,3,8,7,29,87,212,89,0]),([w1,w2,w151,w0,w4,w3,w5],[85,91,3,2,5,99,88,94,35,125]),([w13,w1,w2,w6,w0,w4,w3],[156,3,6,14,91,7,4,205,5,16,143,2,8,121,1,17,184,0]),([w1,w2,w6,w65,w0,w4,w3,w5],[85,2,1,156,3,14,65,99,7,88,30,5,106,110,89,151,0]),([w1,w2,w0,w19,w4,w3,w5],[90,5,4,8,50,3,220,54,42,9,86,131,21,1,101,231,2,55,10,40,116,85,0]),([w1,w2,w16,w0,w43,w4,w3,w5],[95,21,1,12,23,4,26,3,11,2,10,13,42,97,86,18,126,93,6,58,0]),([w1,w2,w10,w6,w0,w4,w3,w5],[99,10,156,16,1,2,5,85,7,88,14,3,4,110])]
noncomputable def stop_D8:=(BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BN (BL stop_G8x6) (BN (BL stop_G8x7) (BL stop_G8x8)))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LL stop_B stop_W stop_I7 stop_C8x3))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LL stop_B stop_W stop_I7 stop_C8x8)))))
noncomputable def stop_G9x0:=[([w7,w1,w2,w0,w4,w3,w5],[11,12,2,1,117,4,16,9,88,8,13,166,3,130,32,91,6,159,22,27,17,94,129,112,0]),([w30,w1,w2,w0,w4,w3,w5],[24,13,3,4,1,8,111,25,5,91,22,17,90,86,6,72,88,12,27,95,94,97,117,93,0]),([w1,w2,w16,w0,w4,w3,w5],[11,5,4,1,111,23,168,3,12,117,26,21,86,42,10,250,90,7,2,8,116,94,0])]
noncomputable def stop_G9x1:=[([w125,w1,w2,w0,w4,w3,w5],[88,94,8,7,3,6,2,99,5,11,104,85,9,103,116,86]),([w1,w95,w2,w0,w4,w3,w5],[94,91,30,40,42,4,99,5,11,2,6,104,85,12,9,93,129,135,86,117,111,0]),([w77,w1,w2,w0,w4,w3,w5],[125,94,2,8,5,3,6,90,7,24,9,104,88,86,85,0]),([w1,w21,w2,w0,w4,w3,w5],[88,7,6,8,91,14,117,12,10,9,2,4,93,144,3,37,111,0]),([w1,w96,w2,w0,w4,w3,w5],[88,29,7,91,16,111,12,5,3,11,4,2,1,9,90,6,35,17,95,135,117,112,129,0]),([w12,w1,w2,w0,w4,w3,w5],[9,4,2,6,1,85,12,10,11,117,135,8,26,125,3,90,101,204,112,5,31,24,33,40,116,94,129,0]),([w55,w1,w2,w0,w4,w3,w5],[90,3,4,8,9,1,7,10,12,2,217,11,125,252,17,251,30,86,72,111,116,94,0]),([w1,w2,w6,w0,w4,w3,w5],[3,4,2,8,135,5,16,1,91,14,195,221,7,12,6,17,113,151,183,94,88,119,129,112,0]),([w33,w1,w2,w0,w4,w3,w5],[88,29,6,91,32,135,12,8,3,5,2,1,90,7,11,17,4,157,112,129,93,0]),([w1,w2,w65,w0,w4,w3,w5],[94,47,30,2,117,24,8,5,104,3,6,99,65,88,9,119,125,86,111,129,0]),([w1,w2,w0,w61,w4,w3,w5],[94,47,53,25,8,111,7,3,4,5,85,104,9,88,125,6,119,117,129,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BL stop_G9x1))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1))
noncomputable def stop_G10x0:=[([w1,w2,w0,w4,w3,w5],[11,9,3,4,2,6,1,13,8,12,10,111,135,5,112,119,129,17,117,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (1224502933307936366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 22588092228238137479721548125428403822
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨2, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨7, by omega⟩ ⟨39, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨39, by omega⟩ ⟨47, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨2, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨7, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨39, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨47, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [10, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127733__k13

theorem PEqualNP.Outside.V_meta_127733__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1224502933307936366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1224502933307936366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127733__k13.Main.upper, PEqualNP.Outside.V_meta_127733__k13.LB.lower⟩
