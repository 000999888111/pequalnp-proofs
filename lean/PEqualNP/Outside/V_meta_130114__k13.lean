import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130114__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨63, by omega⟩) h_eq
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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x00000000aaaaaaaa
def w1 : Nat := 0x00000000eeeeeeee
def w2 : Nat := 0x00000000ffaaffaa
def w3 : Nat := 0x00000000ffccffcc
def w4 : Nat := 0x00000000ffffaaaa
def w5 : Nat := 0x0000cccc0000cccc
def w6 : Nat := 0x0000eeee0000eeee
def w7 : Nat := 0x0000f0f00000f0f0
def w8 : Nat := 0x00aa00aa00000000
def w9 : Nat := 0x00aa00aa00aa00aa
def w10 : Nat := 0x00f000f000f000f0
def w11 : Nat := 0x00ff00aa00ff00aa
def w12 : Nat := 0x00ff00ff00000000
def w13 : Nat := 0x00ff00ff00aa00aa
def w14 : Nat := 0x0a0a0a0a0a0a0a0a
def w15 : Nat := 0x0c0c0c0c0c0c0c0c
def w16 : Nat := 0x0ccc0ccc0ccc0ccc
def w17 : Nat := 0x0f000f000f000f00
def w18 : Nat := 0x0f00cfcc0f00cfcc
def w19 : Nat := 0x0ff00ff00ff00ff0
def w20 : Nat := 0x0fff0aaa0fff0aaa
def w21 : Nat := 0x1111111122222222
def w22 : Nat := 0x2222222222222222
def w23 : Nat := 0x22aa22aa22aa22aa
def w24 : Nat := 0x3030303030303030
def w25 : Nat := 0x3300330033003300
def w26 : Nat := 0x3333222233332222
def w27 : Nat := 0x3333333300000000
def w28 : Nat := 0x3333333322222222
def w29 : Nat := 0x33ff22aa33ff22aa
def w30 : Nat := 0x3c3c3c3c3c3c3c3c
def w31 : Nat := 0x3f003f003f003f00
def w32 : Nat := 0x3f3f2a2a3f3f2a2a
def w33 : Nat := 0x4444444444444444
def w34 : Nat := 0x44444444cccccccc
def w35 : Nat := 0x5050505050505050
def w36 : Nat := 0x5500550055005500
def w37 : Nat := 0x5544554455445544
def w38 : Nat := 0x55550000ffffaaaa
def w39 : Nat := 0x5555550055555500
def w40 : Nat := 0x55555500ffffffaa
def w41 : Nat := 0x5555555500000000
def w42 : Nat := 0x5555555544444444
def w43 : Nat := 0x5555555555005500
def w44 : Nat := 0x55555555aaaaaaaa
def w45 : Nat := 0x8888888888888888
def w46 : Nat := 0x88888888aaaaaaaa
def w47 : Nat := 0xaa00aa00aaaaaaaa
def w48 : Nat := 0xaa88aa88aa88aa88
def w49 : Nat := 0xaaaaaaaa00000000
def w50 : Nat := 0xaaaaaaaa88888888
def w51 : Nat := 0xaaaaaaaaaa00aa00
def w52 : Nat := 0xaaaaaaaaaaaaaaaa
def w53 : Nat := 0xaaffaaffaaaaaaaa
def w54 : Nat := 0xbbbbbbbbaaaaaaaa
def w55 : Nat := 0xc0c0c0c0c0c0c0c0
def w56 : Nat := 0xc0ccc0ccc0ccc0cc
def w57 : Nat := 0xcc00cc00cc00cc00
def w58 : Nat := 0xcccc0c0ccccc0c0c
def w59 : Nat := 0xcccccccc88888888
def w60 : Nat := 0xcccccccccccccccc
def w61 : Nat := 0xd0d0d0d0d0d0d0d0
def w62 : Nat := 0xdddddddd00000000
def w63 : Nat := 0xeaeaeaeaeaeaeaea
def w64 : Nat := 0xeeeeeeee00000000
def w65 : Nat := 0xeeeeeeeecccccccc
def w66 : Nat := 0xeeeeeeeeeeeeeeee
def w67 : Nat := 0xf000f000f000f000
def w68 : Nat := 0xf0f03030f0f03030
def w69 : Nat := 0xf0f0c0c0f0f0c0c0
def w70 : Nat := 0xf0f0f0f0f0f0f0f0
def w71 : Nat := 0xf3f3a2a2f3f3a2a2
def w72 : Nat := 0xfafafafafafafafa
def w73 : Nat := 0xfc00fc00fc00fc00
def w74 : Nat := 0xfcc0fcc0fcc0fcc0
def w75 : Nat := 0xfcccfcccfcccfccc
def w76 : Nat := 0xfcfcfcfcfcfcfcfc
def w77 : Nat := 0xff00ff0055005500
def w78 : Nat := 0xff00ff00ff00ff00
def w79 : Nat := 0xff00ff00ffaaffaa
def w80 : Nat := 0xff00ff00ffffffaa
def w81 : Nat := 0xff55ff00ffffffaa
def w82 : Nat := 0xff55ff5500000000
def w83 : Nat := 0xff55ff55ff00ff00
def w84 : Nat := 0xff55ff55ffaaffaa
def w85 : Nat := 0xffaaffaa00000000
def w86 : Nat := 0xffaaffaaffaaffaa
def w87 : Nat := 0xffc0ffc0ffc0ffc0
def w88 : Nat := 0xffccffcc00000000
def w89 : Nat := 0xffccffccffccffcc
def w90 : Nat := 0xfff0fff0fff0fff0
def w91 : Nat := 0xffff0000ffff0000
def w92 : Nat := 0xffff0000ffffaaaa
def w93 : Nat := 0xffff00aaffff00aa
def w94 : Nat := 0xffff2222ffff2222
def w95 : Nat := 0xffffaaaa00000000
def w96 : Nat := 0xffffaaaa55550000
def w97 : Nat := 0xffffaaaaffff0000
def w98 : Nat := 0xffffaaaaffffaaaa
def w99 : Nat := 0xffffccccffffcccc
def w100 : Nat := 0xffffff0055555500
def w101 : Nat := 0xffffff00ffffff00
def w102 : Nat := 0xffffff00ffffffaa
def w103 : Nat := 0xffffffaaffffffaa
def w104 : Nat := 0xffffffff00000000
def w105 : Nat := 0xffffffff00aa00aa
def w106 : Nat := 0xffffffff22222222
def w107 : Nat := 0xffffffffaaaaaaaa
def w108 : Nat := 0xffffffffcccccccc
def w109 : Nat := 0xffffffffff00ff00
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w52,w60],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x1a1a1a1a1a1a1a1a
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0xe8e8e8e8e8e8e8e8
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_Y : ∀ q ∈ s2_Z, SliceN true s2_R s2_T q := by
  intro q h; cases h
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,6,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (3,1)) (RL (6,2))) (RL (5,1))) (RN (RN (RL (3,2)) (RL (6,4))) (RL (5,4)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0 : List StP := [([w52,w60,w70],[4,2,6,1,5,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G3x0_ok : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
noncomputable def s2_D3 : BTree StP := (BL s2_G3x0)
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_G3x0_ok)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 0 rfl
def s3_T : Nat := 0x3e3e3e3e3e3e3e3e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s3_B s0_B s0_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0x0606060606060606
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x000000000000000f,3,[0,1]) := mkSlice (w := 0) s4_B s0_B s0_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x6e6e6e6e6e6e6e6e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x00000000000000f0,3,[0,1]) := mkSlice (w := 4) s5_B s0_B s0_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  intro q h; cases h
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,6,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP := [([w52,w60,w70],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G2x0_ok : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
noncomputable def s6_D2 : BTree StP := (BL s6_G2x0)
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_G2x0_ok)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 0 rfl
def s7_T : Nat := 0x036e036e036e036e
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x0000000000005555,4,[1,2,3]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000f0f,4,[0,1,3]),(0x000000000000f0f0,4,[0,1,3]),(0x00000000000000ff,4,[0,1,2]),(0x0000000000003333,3,[0,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s7_B s1_B s1_L rfl,phaseSlice (w := 1) (flip := true) s2_B s2_L rfl,mkSlice (w := 0) s7_B s3_B s3_L rfl,mkSlice (w := 4) s7_B s4_B s4_L rfl,mkSlice (w := 0) s7_B s5_B s5_L rfl,mkSlice (w := 0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (3,[]))) (RN (RL (4,[])) (RL (4,[(0,1,2)])))) (RN (RN (RL (2,[(1,0,2)])) (RL (5,[]))) (RL (3,[(2,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (3,[(1,1,2)]))) (RN (RL (2,[(2,0,2)])) (RL (3,[(2,1,2)])))) (RN (RN (RL (3,[(1,0,2)])) (RL (4,[(2,1,2)]))) (RL (2,[])))))
def s7_t : Tabs := (14,18,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (5,12))) (RL (5,7))) (RN (RL (2,10)) (RL (9,11)))) (RN (RN (RL (6,7)) (RL (8,0))) (RN (RL (2,0)) (RL (1,13))))) (RN (RN (RN (RN (RL (3,7)) (RL (6,14))) (RL (5,13))) (RN (RL (8,10)) (RL (1,7)))) (RN (RN (RL (8,12)) (RL (6,12))) (RN (RL (3,10)) (RL (3,11)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0 : List StP := [([w52,w60,0xf0c0f0c0f0c0f0c0,w78,w89],[1,3,5,6,2,4,8,12,7,11,30]),([0x0f0c0f0c0f0c0f0c,w52,w60,w78,w89],[1,4,2,3,5,8,12,6,14,15,31])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G4x0_ok : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_G4x0_ok)
noncomputable def s7_G5x0 : List StP := [([w60,w70,w78,w86],[7,4,6,2,1,3,9,17,8,5,20,23,21,22]),([w9,w60,w70,w78],[7,4,2,9,11,18,1,3,8,23,19,24,25]),([w52,w60,w70,w78,w89],[1,4,3,2,5,6,13,16,10,23,28,26,19,20,29,27,0]),([0x00cc00cc00cc00cc,w52,w60,w70,w78],[1,4,2,3,11,6,10,5,13,29,23,32,19,20,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_G5x0_ok)
noncomputable def s7_G6x0 : List StP := [([w52,w60,w70,w78],[1,7,4,2,5,10,9,3,6,19,20,26,27,23,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G6x0_ok : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := rfl
noncomputable def s7_D6 : BTree StP := (BL s7_G6x0)
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_G6x0_ok)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 0 rfl
def s8_T : Nat := 0x000f3efe000f3efe
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14),(4,0,16)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000055555555,7,[1,2,3,4]) := mkSlice (w := 0) s8_B s7_B s7_L rfl
theorem s8_L : LowN true s8_R s8_T 8 := lowProjected (k := 7) s8_B s8_slice (by decide)
def s9_T : Nat := 0x1818181818181818
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  intro q h; cases h
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,11,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (3,2)) (RL (3,6))) (RL (3,7))) (RN (RN (RL (3,1)) (RL (4,2))) (RL (3,5)))) (RN (RN (RN (RL (4,0)) (RL (4,1))) (RL (4,6))) (RN (RL (4,5)) (RL (3,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0 : List StP := [([w45,w66,w70],[2,5,8]),([w52,w60,0xf2f2f2f2f2f2f2f2],[10,1,3,2,5]),([w52,w60,w61],[6,3,1,9,2]),([w52,w60,0xf4f4f4f4f4f4f4f4],[11,3,1,2,5]),([w52,0xb0b0b0b0b0b0b0b0,w60],[1,4,5,2]),([w52,0xecececececececec,w70],[6,3,1,7,2]),([0x4c4c4c4c4c4c4c4c,w52,w70],[4,1,3,7,2]),([w52,0xc8c8c8c8c8c8c8c8,w70],[4,3,5,2,8]),([0x3232323232323232,w52,w70],[8,4,3,6]),([w14,w35,w60],[6,3,9]),([w60,w63,w70],[4,1,3,7,2]),([0x2a2a2a2a2a2a2a2a,w60,w70],[4,1,3,7,2]),([0xa8a8a8a8a8a8a8a8,w60,w70],[4,1,7,2,5]),([0x5454545454545454,w60,w70],[8,6,1,4]),([w15,w24,w52],[4,1,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G2x0_ok : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
noncomputable def s9_D2 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s9_G2x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I1 s9_G2x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s9_G3x0 : List StP := [([w45,w52,w60,w70],[2,5,1,3,6,4,0]),([w52,w60,w66,w70],[2,5,1,3,4,6,0]),([w22,w52,w60,w70],[5,2,4,3,6,1,8,0]),([w33,w52,w60,w70],[5,2,1,6,4,3,8,0]),([0xa0a0a0a0a0a0a0a0,w52,w60,w70],[3,6,4,5,9,2,1,0]),([w52,w60,w70,w72],[3,6,4,9,5,1,2,0]),([w14,w52,w60,w70],[6,3,1,5,2,4,0]),([w35,w52,w60,w70],[3,6,4,2,1,5,0]),([w52,w55,w60,w70],[1,4,6,5,7,2,3,0]),([w52,w60,w70,w76],[4,1,7,6,5,3,2,0]),([w15,w52,w60,w70],[4,1,3,5,2,6,0]),([w24,w52,w60,w70],[1,4,6,2,3,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G3x0_ok : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
noncomputable def s9_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s9_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I2 s9_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s9_G4x0 : List StP := [([w52,w60,w70],[4,1,6,3,2,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G4x0_ok : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
noncomputable def s9_D4 : BTree StP := (BL s9_G4x0)
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_G4x0_ok)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 0 rfl
def s10_T : Nat := 0x03c203c203c203c2
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x0000000000005555,5,[1,2,3]) := mkSlice (w := 0) s10_B s9_B s9_L rfl
theorem s10_L : LowN true s10_R s10_T 6 := lowProjected (k := 5) s10_B s10_slice (by decide)
def s11_T : Nat := 0x000a5554000a5554
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x0000000000ff00ff,6,[1,0,4,2]) := mkSlice (w := 0) s11_B s10_B s10_L rfl
theorem s11_L : LowN true s11_R s11_T 7 := lowProjected (k := 6) s11_B s11_slice (by decide)
def s12_T : Nat := 0xacacacacacacacac
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  intro q h; cases h
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,5,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D1 : BTree StP := BL []
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := levelEmpty
noncomputable def s12_G2x0 : List StP := [([w52,w60,w70],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G2x0_ok : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
noncomputable def s12_D2 : BTree StP := (BL s12_G2x0)
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_G2x0_ok)
theorem s12_L : LowN true s12_R s12_T 3 := lowSearchT s12_B s12_I2 0 rfl
def s13_T : Nat := 0x178a178a178a178a
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x000000000000cccc,4,[0,2,3]),(0x0000000000003333,3,[3,0,2]),(0x000000000000f0f0,5,[0,1,3]),(0x0000000000000f0f,4,[0,3,1]),(0x000000000000ff00,4,[0,1,2]),(0x000000000000aaaa,3,[3,2,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s13_B s1_B s1_L rfl,mkSlice (w := 0) s13_B s6_B s6_L rfl,mkSlice (w := 4) s13_B s9_B s9_L rfl,mkSlice (w := 0) s13_B s5_B s5_L rfl,phaseSlice (w := 8) (flip := true) s2_B s2_L rfl,phaseSlice (w := 1) (flip := true) s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (2,[(3,0,2)]))) (RL (4,[]))) (RN (RN (RL (2,[])) (RL (2,[(0,1,2)]))) (RL (2,[(0,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(2,0,1),(3,3,2)]))) (RL (2,[(3,0,1)]))) (RN (RL (3,[])) (RL (5,[])))))
def s13_t : Tabs := (11,21,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (10,2))) (RL (10,11))) (RN (RN (RL (10,14)) (RL (8,4))) (RL (7,6)))) (RN (RN (RN (RL (7,5)) (RL (7,2))) (RL (3,0))) (RN (RL (12,14)) (RL (8,2))))) (RN (RN (RN (RN (RL (1,5)) (RL (1,11))) (RL (12,13))) (RN (RL (3,11)) (RL (7,15)))) (RN (RN (RN (RL (8,0)) (RL (7,14))) (RL (9,13))) (RN (RL (9,11)) (RL (8,14)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP := [([w23,w36,w60,w70],[3,2,1,4,20,11,19,15,21,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G3x0_ok : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
noncomputable def s13_D3 : BTree StP := (BL s13_G3x0)
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_G3x0_ok)
noncomputable def s13_G4x0 : List StP := [([0x7700770077007700,w52,w60,w70,w78],[1,3,10,7,2,12,4,16]),([w52,0xbb00bb00bb00bb00,w60,w70,w78],[1,3,10,8,2,12,11,6]),([w36,w52,w57,w60,w70],[2,5,6,3,4,1,9,15,11,18,31,0]),([w23,w52,w60,w70,w78],[7,5,2,3,4,1,6,9,31,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
noncomputable def s13_D4 : BTree StP := (BL s13_G4x0)
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_G4x0_ok)
noncomputable def s13_G5x0 : List StP := [([w45,w52,w60,w70,w78],[2,4,14,5,7,1,10,3,23,22,24,25,26,0]),([w33,w52,w60,w70,w78],[2,5,6,17,3,1,8,10,14,7,23,22,27,26,0]),([0xaa00aa00aa00aa00,w52,w60,w70,w78],[3,2,8,5,1,4,13,12,7,6,17,26,28,23,22,29]),([w36,w52,w60,w70,w78],[3,2,5,7,1,6,13,4,26,30,29,23,22,0]),([w52,w57,w60,w70,w78],[1,5,2,9,3,4,8,23,32,22,29,26,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
noncomputable def s13_D5 : BTree StP := (BL s13_G5x0)
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_G5x0_ok)
noncomputable def s13_G6x0 : List StP := [([w52,w60,w70,w78],[1,4,8,6,9,5,2,7,3,24,22,26,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x0_ok : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
noncomputable def s13_D6 : BTree StP := (BL s13_G6x0)
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LL s13_B s13_W s13_I5 s13_G6x0_ok)
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchT s13_B s13_I6 0 rfl
def s14_T : Nat := 0x03ce03ce03ce03ce
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s14_B s3_B s3_L rfl
theorem s14_L : LowN true s14_R s14_T 5 := lowProjected (k := 4) s14_B s14_slice (by decide)
def s15_T : Nat := 0x3efe3efe3efe3efe
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s15_B s5_B s5_L rfl
theorem s15_L : LowN true s15_R s15_T 5 := lowProjected (k := 4) s15_B s15_slice (by decide)
def s16_T : Nat := 0x2828282828282828
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s16_B s0_B s0_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0xbcbcbcbcbcbcbcbc
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s17_B s0_B s0_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0xacc0acc0acc0acc0
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x0000000000005555,4,[1,2,3]),(0x000000000000aaaa,4,[1,2,3]),(0x000000000000cccc,4,[0,2,3]),(0x000000000000f0f0,3,[0,1,3]),(0x000000000000ff00,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s18_B s16_B s16_L rfl,mkSlice (w := 1) s18_B s2_B s2_L rfl,mkSlice (w := 2) s18_B s17_B s17_L rfl,mkSlice (w := 4) s18_B s12_B s12_L rfl,mkSlice (w := 8) s18_B s12_B s12_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s18_t : Tabs := (5,15,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (6,2)) (RL (6,3))) (RN (RL (6,14)) (RL (11,3)))) (RN (RN (RL (10,8)) (RL (10,14))) (RN (RL (10,2)) (RL (13,9))))) (RN (RN (RN (RL (6,4)) (RL (7,4))) (RN (RL (7,2)) (RL (13,5)))) (RN (RN (RL (6,5)) (RL (11,2))) (RL (13,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0 : List StP := [([w16,w52,w70,w78],[2,1,7,14,4,10,3,9,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G3x0_ok : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
noncomputable def s18_D3 : BTree StP := (BL s18_G3x0)
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_G3x0_ok)
noncomputable def s18_G4x0 : List StP := [([w52,w60,w67,w70,w78],[2,8,3,1,7,4,6,12,11,5,16,17,18,19,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G4x0_ok : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
noncomputable def s18_D4 : BTree StP := (BL s18_G4x0)
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_G4x0_ok)
noncomputable def s18_G5x0 : List StP := [([w52,w60,w70,w78],[2,1,5,3,15,8,13,17,18,16,19,20,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x0_ok : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
noncomputable def s18_D5 : BTree StP := (BL s18_G5x0)
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_G5x0_ok)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 0 rfl
def s19_T : Nat := 0x9898989898989898
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000000000f0,3,[0,1]) := phaseSlice (w := 4) (flip := true) s0_B s0_L rfl
theorem s19_L : LowN true s19_R s19_T 4 := lowProjected (k := 3) s19_B s19_slice (by decide)
def s20_T : Nat := 0x98fa98fa98fa98fa
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x0000000000003333,3,[2,0,3]),(0x000000000000ff00,4,[0,1,2]),(0x000000000000f0f0,4,[3,0,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s20_B s6_B s6_L rfl,mkSlice (w := 8) s20_B s19_B s19_L rfl,phaseSlice (w := 4) (flip := true) s16_B s16_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (1,[(3,0,2)]))))
def s20_t : Tabs := (4,19,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (5,9))) (RL (3,0))) (RN (RL (11,14)) (RL (4,2)))) (RN (RN (RN (RL (4,0)) (RL (12,8))) (RL (6,0))) (RN (RL (12,14)) (RL (4,13))))) (RN (RN (RN (RN (RL (1,9)) (RL (11,10))) (RL (3,2))) (RN (RL (11,9)) (RL (3,9)))) (RN (RN (RL (6,14)) (RL (6,2))) (RN (RL (1,2)) (RL (4,14)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0 : List StP := [([w52,w60,0xee00ee00ee00ee00,w70],[1,2,3,8,9,15,5,14,16,13,11,17]),([w52,w60,w61,w78],[1,3,4,2,8,9,5,13,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G3x0_ok : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
noncomputable def s20_D3 : BTree StP := (BL s20_G3x0)
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_G3x0_ok)
noncomputable def s20_G4x0 : List StP := [([w52,w60,w66,w70,w78],[3,2,4,12,10,8,6,1,5,7,21,0]),([w22,w52,w60,w70,w78],[3,4,2,7,10,1,6,9,5,11,22,0]),([w35,w52,w60,w78],[6,2,4,7,3,1,18,12,19,5,22,23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x0_ok : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
noncomputable def s20_D4 : BTree StP := (BL s20_G4x0)
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_G4x0_ok)
noncomputable def s20_G5x0 : List StP := [([w52,w60,w70,w78],[1,6,2,4,7,10,3,12,22,21,20,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x0_ok : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
noncomputable def s20_D5 : BTree StP := (BL s20_G5x0)
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_G5x0_ok)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 0 rfl
def s21_T : Nat := 0x0efe0efe0efe0efe
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s21_B s6_B s6_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0x033fc2ee033fc2ee
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10),(4,0,16)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x0000000055555555,7,[1,2,3,4]),(0x00000000f0f0f0f0,5,[0,1,3,4]),(0x0000000050505050,4,[1,3,4]),(0x0000000044444444,3,[4,3,2]),(0x0000000000ff00ff,5,[0,1,4,2]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x0000000055005500,5,[1,2,4]),(0x00000000aaaaaaaa,6,[4,3,1,2]),(0x0000000000f000f0,4,[0,1,4]),(0x000000000000ffff,6,[1,2,0,3]),(0x0000000055550000,4,[1,2,3]),(0x00000000aaaa0000,4,[1,2,3]),(0x000000000000aaaa,4,[3,1,2]),(0x0000000000000f0f,3,[0,1,3]),(0x000000000f0f0f0f,4,[0,4,1,3]),(0x0000000088888888,3,[4,3,2]),(0x00000000aa00aa00,4,[4,1,2]),(0x000000000000ff00,4,[1,2,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s22_B s13_B s13_L rfl,mkSlice (w := 4) s22_B s14_B s14_L rfl,mkSlice (w := 4) s22_B s1_B s1_L rfl,phaseSlice (w := 2) (flip := true) s12_B s12_L rfl,mkSlice (w := 0) s22_B s15_B s15_L rfl,mkSlice (w := 8) s22_B s10_B s10_L rfl,mkSlice (w := 8) s22_B s9_B s9_L rfl,phaseSlice (w := 1) (flip := true) s18_B s18_L rfl,mkSlice (w := 4) s22_B s3_B s3_L rfl,mkSlice (w := 0) s22_B s20_B s20_L rfl,phaseSlice (w := 16) (flip := true) s2_B s2_L rfl,phaseSlice (w := 17) (flip := true) s2_B s2_L rfl,phaseSlice (w := 1) (flip := true) s16_B s16_L rfl,mkSlice (w := 0) s22_B s6_B s6_L rfl,mkSlice (w := 0) s22_B s21_B s21_L rfl,phaseSlice (w := 3) (flip := true) s12_B s12_L rfl,phaseSlice (w := 9) (flip := true) s17_B s17_L rfl,mkSlice (w := 8) s22_B s19_B s19_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,1,3),(3,4,0)]))) (RL (9,[(3,0,2)]))) (RN (RL (0,[(0,0,2)])) (RL (4,[(0,1,3)])))) (RN (RN (RL (4,[(0,1,3),(1,0,1)])) (RL (0,[(3,0,3),(3,4,1)]))) (RN (RL (0,[(3,1,2)])) (RL (9,[(1,0,1)]))))) (RN (RN (RN (RL (0,[(0,0,1),(3,4,2)])) (RL (9,[(0,0,3)]))) (RN (RL (12,[])) (RL (0,[(0,0,1),(1,0,1),(3,4,5)])))) (RN (RN (RL (0,[(1,0,1),(0,4,2)])) (RL (9,[(0,1,3)]))) (RN (RL (9,[])) (RL (0,[(2,0,3),(3,4,1)])))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,1),(3,4,3)]))) (RN (RL (9,[(3,0,3),(1,0,2)])) (RL (5,[(0,1,2)])))) (RN (RN (RL (5,[(1,0,1),(2,4,3)])) (RL (9,[(3,1,3),(3,0,2)]))) (RN (RL (5,[(1,0,3)])) (RL (0,[(2,0,1),(0,4,3)]))))) (RN (RN (RN (RL (8,[(1,0,1)])) (RL (7,[(3,0,2),(3,4,3)]))) (RN (RL (7,[(0,1,3)])) (RL (5,[(2,1,3)])))) (RN (RN (RL (0,[(0,1,3),(3,4,0)])) (RL (14,[]))) (RN (RL (15,[])) (RL (0,[(1,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(2,2,3)]))) (RL (9,[(1,0,1),(0,4,3)]))) (RN (RL (7,[(0,1,2)])) (RL (5,[])))) (RN (RN (RL (7,[(0,2,3),(1,2,3),(0,5,1)])) (RL (0,[(3,0,3),(3,4,2)]))) (RN (RL (1,[(1,0,3)])) (RL (4,[(2,1,3)]))))) (RN (RN (RN (RL (0,[(0,0,1),(1,4,2)])) (RL (7,[(3,1,2)]))) (RN (RL (0,[(0,1,2),(0,4,0)])) (RL (7,[(1,0,2)])))) (RN (RN (RL (11,[])) (RL (0,[(0,1,3)]))) (RN (RL (0,[(3,0,3)])) (RL (0,[(0,1,2),(3,4,0)])))))) (RN (RN (RN (RN (RL (5,[(1,0,1)])) (RL (9,[(2,0,1)]))) (RN (RL (7,[])) (RL (8,[])))) (RN (RN (RL (0,[(3,1,2),(2,0,1)])) (RL (0,[(3,0,3),(0,1,3)]))) (RN (RL (9,[(0,0,1),(3,4,3)])) (RL (9,[(1,0,3)]))))) (RN (RN (RN (RL (10,[])) (RL (0,[(3,0,3),(1,4,1)]))) (RN (RL (0,[(2,0,1),(0,4,2)])) (RL (5,[(3,1,2)])))) (RN (RN (RL (0,[(3,0,1)])) (RL (5,[(0,1,2),(1,4,0)]))) (RN (RL (7,[(3,0,2)])) (RL (0,[(1,1,3),(2,4,0)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(1,0,1)])) (RL (5,[(2,2,3)]))) (RL (9,[(3,1,3)]))) (RN (RL (9,[(0,0,3),(1,0,2)])) (RL (4,[])))) (RN (RN (RL (7,[(0,2,3),(1,2,3)])) (RL (0,[(3,0,3),(3,4,1),(3,5,2)]))) (RN (RL (9,[(3,1,3),(1,0,2)])) (RL (9,[(3,0,1)]))))) (RN (RN (RN (RL (7,[(0,2,3),(3,4,1)])) (RL (9,[(0,0,3),(3,4,2)]))) (RN (RL (0,[(0,1,2)])) (RL (0,[(0,0,1),(1,0,1),(0,5,2)])))) (RN (RN (RL (0,[(0,0,1)])) (RL (7,[(3,0,3),(3,4,2)]))) (RN (RL (0,[(1,0,3)])) (RL (5,[(1,1,2)])))))) (RN (RN (RN (RN (RL (4,[(1,0,1)])) (RL (8,[(1,0,2)]))) (RN (RL (7,[(2,1,2)])) (RL (1,[(3,1,2)])))) (RN (RN (RL (0,[(2,0,1),(0,1,2)])) (RL (0,[(2,0,1),(1,4,3)]))) (RN (RL (4,[(1,0,2)])) (RL (9,[(2,0,3)]))))) (RN (RN (RN (RL (9,[(1,0,2)])) (RL (5,[(2,1,3),(1,0,3),(2,5,1)]))) (RN (RL (9,[(1,0,2),(0,1,3)])) (RL (0,[(0,0,1),(0,1,2)])))) (RN (RN (RL (0,[(2,0,3),(0,4,1)])) (RL (16,[]))) (RN (RL (5,[(2,1,3),(1,0,3)])) (RL (0,[(1,1,3),(0,4,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (17,[]))) (RL (9,[(2,0,1),(3,4,2)]))) (RN (RL (0,[(3,0,2)])) (RL (5,[(2,1,2)])))) (RN (RN (RL (7,[(0,2,3)])) (RL (9,[(3,0,2),(0,1,3)]))) (RN (RL (13,[])) (RL (9,[(0,0,1)]))))) (RN (RN (RN (RL (8,[(2,0,1)])) (RL (9,[(3,0,3)]))) (RN (RL (9,[(1,0,2),(0,1,3),(2,4,5)])) (RL (5,[(1,1,3)])))) (RN (RN (RL (7,[(2,2,3)])) (RL (5,[(2,2,3),(1,0,3)]))) (RN (RL (0,[(0,0,1),(3,4,3)])) (RL (0,[(3,1,2),(3,4,0)])))))) (RN (RN (RN (RN (RL (6,[(2,0,1)])) (RL (0,[(3,0,3),(0,1,3),(3,5,0)]))) (RN (RL (0,[(2,0,3)])) (RL (0,[(0,0,1),(1,0,1)])))) (RN (RN (RL (0,[(1,0,1)])) (RL (5,[(1,0,3),(2,4,2)]))) (RN (RL (14,[(1,0,1)])) (RL (0,[(1,0,3),(0,4,1)]))))) (RN (RN (RN (RL (1,[(2,0,1)])) (RL (0,[(2,1,3),(3,0,3)]))) (RN (RL (7,[(2,1,3)])) (RL (0,[(3,1,2),(0,0,1)])))) (RN (RN (RL (5,[(2,0,1)])) (RL (1,[]))) (RN (RL (5,[(1,0,3),(2,4,1)])) (RL (0,[(2,1,3),(1,4,0)])))))))))
def s22_t : Tabs := (132,90,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RN (RN (RL (2,10)) (RL (16,28))) (RL (16,8))) (RN (RN (RL (9,11)) (RL (1,23))) (RL (15,13)))) (RN (RN (RN (RL (14,10)) (RL (6,13))) (RL (16,22))) (RN (RN (RL (6,0)) (RL (9,23))) (RL (3,11))))) (RN (RN (RN (RN (RL (2,0)) (RL (21,23))) (RL (15,30))) (RN (RN (RL (18,0)) (RL (5,29))) (RL (5,23)))) (RN (RN (RN (RL (14,30)) (RL (16,12))) (RL (9,28))) (RN (RL (1,13)) (RL (2,26)))))) (RN (RN (RN (RN (RN (RL (5,13)) (RL (19,22))) (RL (5,22))) (RN (RN (RL (24,26)) (RL (3,26))) (RL (1,10)))) (RN (RN (RN (RL (7,22)) (RL (14,26))) (RL (20,4))) (RN (RL (14,12)) (RL (15,22))))) (RN (RN (RN (RN (RL (6,22)) (RL (2,8))) (RL (6,10))) (RN (RN (RL (18,26)) (RL (7,30))) (RL (25,26)))) (RN (RN (RN (RL (9,10)) (RL (24,10))) (RL (3,22))) (RN (RL (1,4)) (RL (14,28))))))) (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (18,10))) (RL (24,8))) (RN (RN (RL (14,13)) (RL (2,11))) (RL (17,22)))) (RN (RN (RN (RL (9,8)) (RL (9,29))) (RL (7,23))) (RN (RN (RL (9,0)) (RL (9,27))) (RL (5,11))))) (RN (RN (RN (RN (RL (18,22)) (RL (25,22))) (RL (9,26))) (RN (RN (RL (24,28)) (RL (6,8))) (RL (14,8)))) (RN (RN (RN (RL (5,4)) (RL (17,23))) (RL (15,11))) (RN (RL (2,4)) (RL (14,11)))))) (RN (RN (RN (RN (RN (RL (9,13)) (RL (19,23))) (RL (2,22))) (RN (RN (RL (21,22)) (RL (5,12))) (RL (1,11)))) (RN (RN (RN (RL (20,22)) (RL (15,10))) (RL (1,8))) (RN (RL (20,28)) (RL (20,0))))) (RN (RN (RN (RN (RL (16,0)) (RL (6,11))) (RL (16,4))) (RN (RN (RL (6,4)) (RL (9,12))) (RL (1,22)))) (RN (RN (RN (RL (5,0)) (RL (1,12))) (RL (6,12))) (RN (RL (14,22)) (RL (16,26)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D2 : BTree StP := BL []
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := levelEmpty
noncomputable def s22_G3x0 : List StP := [([w55,w66,w74,w91],[7,8,2,48,50,51,64]),([w6,w55,w73,w91],[9,41,51,64,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G3x0_ok : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
noncomputable def s22_D3 : BTree StP := (BL s22_G3x0)
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_G3x0_ok)
noncomputable def s22_G4x0 : List StP := [([w55,w66,w76,w87,w91],[7,8,2,1,48,70,6,31,5,26,51,0]),([w30,w55,w66,w78,w91],[1,7,2,15,8,9,5,40,25,70,50,26,32,107]),([w55,w66,w73,w91],[51,8,13,65,50,9,2,25,107,109,106,0]),([w26,w58,w60,w70,w78],[36,4,1,3,18,5,176]),([w60,w70,0xf333a222f333a222,w78,w91],[5,2,3,7,1,4,37,30,15,21,16,36]),([w30,w52,w60,w87,w91],[2,86,39,7,1,30,31,6,40,70,44,11,89,61]),([w52,w55,w60,w74,w91],[2,7,8,5,1,72,39,80,11,48,6,52,0]),([0x003c003c003c003c,w30,w52,w60,w91],[2,30,7,14,1,29,6,58,61,52,77,50,11,81])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x0_ok : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
noncomputable def s22_G4x1 : List StP := [([w60,w70,0xf333f222f333f222,w78,w91],[5,2,84,7,1,88,13,30,15,21,16,36]),([w26,0x3333f2f23333f2f2,w60,w70,w78],[36,4,1,3,5,24,2,18])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x1_ok : K true s22_T s22_t 3 s22_D3 s22_G4x1 = true := rfl
noncomputable def s22_G4x2 : List StP := [([w26,w60,w68,w70,w78],[1,3,2,14,5,35,24,9,25,36,162]),([w26,0x3f002f003f002f00,w60,w70,w91],[1,7,3,4,2,5,15,16,66,30,21,36,172]),([0x3333a2a23333a2a2,w58,w60,w70,w78],[36,4,1,3,2,11,18,24,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x2_ok : K true s22_T s22_t 3 s22_D3 s22_G4x2 = true := rfl
noncomputable def s22_G4x3 : List StP := [([w6,w31,w60,w70,w91],[15,12,3,6,4,2,26,7,33,8]),([w6,w55,w76,w78,w91],[1,2,8,9,6,15,5,26,7,41,40,33,0]),([w6,w60,w70,w73,w91],[18,1,9,12,23,2,16,7,3,40,8,0]),([w26,w31,w60,w70,w91],[1,7,3,4,2,5,15,16,66,30,21,36,99]),([w26,w56,w70,w78,w91],[7,3,6,4,2,5,18,26,38,71,21,32]),([0x3f332a223f332a22,w60,w70,w78,w91],[2,5,1,7,3,4,15,16,30,38,36,32,91])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x3_ok : K true s22_T s22_t 3 s22_D3 s22_G4x3 = true := rfl
noncomputable def s22_G4x4 : List StP := [([w17,w32,w60,w78,w91],[2,5,36,17,10,1,45,4,47,38,32,29]),([w15,w60,w68,w78,w98],[3,1,2,25,35,5,47,76,9,31,16]),([w17,w60,w68,w78,w98],[5,2,17,10,47,4,1,56,3,29,36]),([w18,w60,w70,w78,w98],[35,11,9,1,3,2,17,47,10,21,31])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x4_ok : K true s22_T s22_t 3 s22_D3 s22_G4x4 = true := rfl
noncomputable def s22_G4x5 : List StP := [([w5,w31,w60,w70,w98],[3,1,2,4,11,35,5,56,21,16,146,99]),([w5,w32,w60,w70,w78],[2,9,1,3,4,7,5,35,21,104]),([w5,w60,w70,w71,w78],[4,2,1,3,9,5,11,35,21,159]),([w5,w15,w26,w70,w78],[1,3,24,4,5,18,25,38,9,2,16,162]),([w5,w29,w60,w70,w78],[2,9,1,3,4,7,13,5,35,21]),([w5,w16,w70,w78,w98],[35,11,1,3,2,4,27,54,56,21,16]),([w5,w20,w60,w70,w78],[2,9,1,6,35,13,38,7,5,83,21,44]),([w5,w52,w55,w73,w91],[2,9,1,41,5,8,52,77,151])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x5_ok : K true s22_T s22_t 3 s22_D3 s22_G4x5 = true := rfl
noncomputable def s22_D4 : BTree StP := (BN (BN (BN (BN (BL s22_G4x0) (BL s22_G4x1)) (BL s22_G4x2)) (BN (BL s22_G4x3) (BL s22_G4x4))) (BL s22_G4x5))
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LN (LN (LN (LN (LL s22_B s22_W s22_I3 s22_G4x0_ok) (LL s22_B s22_W s22_I3 s22_G4x1_ok)) (LL s22_B s22_W s22_I3 s22_G4x2_ok)) (LN (LL s22_B s22_W s22_I3 s22_G4x3_ok) (LL s22_B s22_W s22_I3 s22_G4x4_ok))) (LL s22_B s22_W s22_I3 s22_G4x5_ok))
noncomputable def s22_G5x0 : List StP := [([w55,w60,w66,w70,w87,w91],[8,7,3,4,1,2,73,39,5,15,16,26,98,99,0]),([w31,w60,w66,w70,w91],[3,6,7,34,22,20,15,2,28,1,10,4,14,5,99,100,0]),([w31,w55,w60,w66,w70,w91],[8,7,3,1,2,4,26,33,20,6,5,15,16,101,102,103]),([w55,w66,w76,w78,w91],[8,13,1,10,9,22,6,15,28,24,50,103,108,106,0]),([w55,w60,w66,w67,w78,w91],[8,13,4,1,6,15,2,18,39,5,22,26,29,95,112,107]),([w17,w55,w60,w66,w78,w91],[7,29,8,4,15,2,10,9,1,74,18,6,5,32,107,113,97]),([w60,w66,w70,w73,w91],[8,28,1,13,9,18,2,6,20,14,5,95,92,96,0]),([w16,w60,w66,w70,w78,w91],[4,3,13,6,8,1,7,2,15,27,16,26,133]),([0x0eee0eee0eee0eee,w60,w70,w78,w91],[2,27,22,28,1,13,6,20,8,7,15,14,10,105,134]),([w56,w60,w66,w70,w78,w91],[4,3,8,7,6,2,18,1,19,15,51,16,26,32,137,99]),([w31,w60,w70,w91,w98],[5,3,6,12,1,4,11,2,23,14,17,10,7,145,100,144,146,0]),([w17,w55,w60,w78,w91,w98],[5,11,2,17,10,6,29,9,1,45,4,25,38,59,7,143,156,0]),([w60,w70,w73,w91,w98],[9,3,5,6,12,23,11,2,37,1,27,14,7,151,157,141,144]),([w16,w60,w70,w78,w91,w98],[4,3,6,1,37,2,11,27,5,18,16,7,129,0]),([w56,w60,w70,w78,w91,w98],[4,3,6,2,11,17,5,1,52,38,16,59,26,7,105,99,147,0]),([w31,w60,w63,w70,w91],[20,3,23,14,7,34,5,67,22,17,10,142,99]),([w17,w55,w60,w63,w78,w91],[7,5,17,2,10,8,29,62,1,74,4,18,6,67,32,185]),([w52,w55,w60,w76,w87,w91],[2,7,8,1,30,72,39,31,16,44,11,48,6,5,58,29,0]),([w30,w52,w60,w78,w91],[4,3,43,2,6,13,25,78,23,14,11,95,193,151,0]),([w30,w52,w55,w60,w78,w91],[2,7,1,4,30,8,16,40,25,58,32,151,193,195,0]),([w52,w55,w60,w73,w91],[8,65,9,6,2,13,5,1,25,151,196,187,186,0]),([w52,w55,w75,w78,w91],[46,19,42,2,6,5,10,13,15,25,95,142]),([w52,w55,w60,0xcfc0cfc0cfc0cfc0,w78,w91],[2,7,29,8,5,17,10,9,62,11,54,6,4,1,32,187]),([w16,0xaeeeaeeeaeeeaeee,w60,w70,w78,w91],[4,3,13,6,7,1,2,27,15,18,16,26,8,213]),([w56,w60,0xeaeeeaeeeaeeeaee,w70,w78,w91],[4,3,8,7,6,2,19,18,82,15,52,16,26,32,214,100])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x0_ok : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
noncomputable def s22_G5x1 : List StP := [([w60,w70,w71,w78,w91],[5,3,12,23,4,9,2,11,22,7,160,148,149,158,159,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x1_ok : K true s22_T s22_t 4 s22_D4 s22_G5x1 = true := rfl
noncomputable def s22_G5x2 : List StP := [([w20,w60,w70,w78,w91],[17,9,13,6,10,5,1,12,23,160,95,142,178,0]),([0x0fff0ccc0fff0ccc,w52,w60,w70,w78,w91],[2,27,4,6,12,3,13,1,7,18,11,129,91])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x2_ok : K true s22_T s22_t 4 s22_D4 s22_G5x2 = true := rfl
noncomputable def s22_G5x3 : List StP := [([w26,0xc0c0d0d0c0c0d0d0,w60,w70,w78,w91],[1,7,5,3,24,2,4,14,15,16,9,21,45,32,171,154,155,170,0]),([w26,0xcc00dd00cc00dd00,w60,w70,w78,w91],[7,4,6,5,27,13,2,9,10,12,3,26,1,21,173])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x3_ok : K true s22_T s22_t 4 s22_D4 s22_G5x3 = true := rfl
noncomputable def s22_G5x4 : List StP := [([w32,w60,w70,w78,w91],[14,24,19,7,3,1,9,22,10,13,142,148,149,150,0]),([w15,w26,w60,w70,w78,w91],[3,7,1,4,2,24,5,9,18,16,25,45,32,110,105,155,93,0]),([w29,w60,w70,w78,w91],[5,12,1,28,9,13,6,2,4,160,148,149,164,0]),([w60,w68,w70,w78,w98],[35,3,14,1,5,11,9,17,10,47,37,46,146,167,119,0]),([w17,w26,w60,w70,w78,w91],[7,2,5,10,6,3,4,1,15,31,25,48,21,29,32,175,95,105,139,0]),([w18,w52,w60,w70,w78,w91],[2,12,17,6,9,3,8,10,34,1,31,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x4_ok : K true s22_T s22_t 4 s22_D4 s22_G5x4 = true := rfl
noncomputable def s22_G5x5 : List StP := [([w26,w60,w70,0xf3f3f2f2f3f3f2f2,w78,w91],[1,7,3,24,5,14,4,18,31,2,21,9,45,32,169,155,170])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x5_ok : K true s22_T s22_t 4 s22_D4 s22_G5x5 = true := rfl
noncomputable def s22_G5x6 : List StP := [([w15,w52,w60,w68,w78,w91],[2,3,8,1,25,4,9,12,76,5,6,20,16,40,33,105,0]),([w17,w52,w60,w68,w78,w91],[2,5,34,17,6,10,12,3,4,1,9,75,31,29,36,85,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x6_ok : K true s22_T s22_t 4 s22_D4 s22_G5x6 = true := rfl
noncomputable def s22_G5x7 : List StP := [([w6,w55,w60,w70,w78,w91],[1,2,8,15,4,3,19,16,26,7,18,9,40,33,105,104,111,0]),([w6,w60,w70,w76,w78,w91],[3,2,8,18,14,43,1,12,26,7,9,15,4,33,111,0]),([w6,w15,w60,w70,w78,w91],[3,2,8,1,18,4,12,16,26,7,15,9,41,40,33,105,104]),([w6,w24,w60,w70,w78,w91],[1,2,8,3,14,43,15,19,26,7,18,4,9,41,33]),([w6,w57,w60,w70,w78,w91],[4,6,2,8,3,12,9,26,7,15,1,73,21,33,105,104,123]),([w6,w25,w60,w70,w78,w91],[9,2,8,10,4,34,6,12,7,15,3,1,51,21,126]),([w6,w60,w67,w70,w78,w91],[15,12,2,8,1,6,18,31,26,7,4,3,39,60,33,131,105]),([w6,w17,w60,w70,w78,w91],[15,12,2,8,10,34,6,31,7,4,1,3,29,60]),([w26,w55,w60,w70,w78,w91],[1,7,3,4,2,5,15,16,24,9,30,21,45,32,118,116,154,155,105,0]),([w26,w57,w60,w70,w78,w91],[7,4,6,13,2,9,3,5,12,26,27,1,71,21,165,123]),([w26,w60,w67,w70,w78,w91],[7,2,5,27,13,6,1,15,31,44,21,4,3,39,95,132,174,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x7_ok : K true s22_T s22_t 4 s22_D4 s22_G5x7 = true := rfl
noncomputable def s22_G5x8 : List StP := [([w58,w60,w70,w78,w98],[4,3,1,2,47,11,24,49,14,37,7,10,146,180,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x8_ok : K true s22_T s22_t 4 s22_D4 s22_G5x8 = true := rfl
noncomputable def s22_G5x9 : List StP := [([w5,w55,w60,w70,w78,w98],[1,2,3,11,4,38,5,35,9,21,16,146,151,116,152,0]),([w5,w15,w60,w70,w78,w98],[1,3,2,11,4,35,24,38,9,56,16,119,120,93,153,0]),([w5,w57,w60,w70,w78,w98],[9,2,4,11,37,3,35,5,38,1,21,6,26,123,153,152,0]),([w5,w60,w67,w70,w78,w98],[2,11,35,37,38,6,1,5,21,4,3,39,16,44,151,146,132,0]),([w5,w17,w60,w70,w78,w98],[2,11,35,38,10,6,3,5,87,4,1,21,29,16,105,139,0]),([w5,w31,w52,w60,w70,w91],[3,2,4,1,8,12,5,7,33,20,16,41,53,40,100,99,192,183,0]),([w5,w52,w55,w76,w78,w91],[2,1,9,8,6,4,30,5,58,16,41,33,151,0]),([w5,w52,w60,w70,w73,w91],[2,6,3,1,9,12,8,5,20,23,151,115,0]),([w5,w52,w70,w75,w78,w91],[2,6,1,9,12,8,27,19,5,48,20,33,151]),([w5,w16,w52,w70,w78,w91],[2,4,3,12,1,8,27,18,54,7,20,41,53,16,40,33,147,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x9_ok : K true s22_T s22_t 4 s22_D4 s22_G5x9 = true := rfl
noncomputable def s22_G5x10 : List StP := [([w5,w26,w60,w70,w78],[4,3,1,9,7,2,21,13,6,5,14,10,95,105,104,168,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x10_ok : K true s22_T s22_t 4 s22_D4 s22_G5x10 = true := rfl
noncomputable def s22_G5x11 : List StP := [([w7,w26,w60,w70,w78],[1,3,2,5,27,14,7,36,45,10,4,13,105,177,0]),([w31,w52,w60,w70,w91,w99],[2,1,4,6,3,7,12,66,20,11,79,5,8,100,99]),([w16,w52,w70,w78,w91,w99],[2,4,1,3,63,12,7,27,20,41,5,16,11,18,36,54,8]),([w52,w60,w70,0xf0ffc0ccf0ffc0cc,w78,w91],[2,12,17,7,4,6,3,28,34,11,129,91]),([w17,w52,w60,w69,w78,w91],[2,5,7,34,17,10,6,9,1,67,11,25,28,29]),([w52,w60,0xf000fcccf000fccc,w70,w78,w91],[2,27,1,13,6,8,12,9,23,18,31,44,37,19,129,91])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x11_ok : K true s22_T s22_t 4 s22_D4 s22_G5x11 = true := rfl
noncomputable def s22_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s22_G5x0) (BL s22_G5x1)) (BL [])) (BL s22_G5x2)) (BL s22_G5x3)) (BN (BL s22_G5x4) (BN (BL s22_G5x5) (BN (BL s22_G5x6) (BN (BL s22_G5x7) (BL s22_G5x8)))))) (BN (BN (BL []) (BN (BL []) (BN (BN (BL s22_G5x9) (BL s22_G5x10)) (BL [])))) (BL s22_G5x11)))
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LN (LN (LN (LN (LN (LN (LL s22_B s22_W s22_I4 s22_G5x0_ok) (LL s22_B s22_W s22_I4 s22_G5x1_ok)) levelEmpty) (LL s22_B s22_W s22_I4 s22_G5x2_ok)) (LL s22_B s22_W s22_I4 s22_G5x3_ok)) (LN (LL s22_B s22_W s22_I4 s22_G5x4_ok) (LN (LL s22_B s22_W s22_I4 s22_G5x5_ok) (LN (LL s22_B s22_W s22_I4 s22_G5x6_ok) (LN (LL s22_B s22_W s22_I4 s22_G5x7_ok) (LL s22_B s22_W s22_I4 s22_G5x8_ok)))))) (LN (LN levelEmpty (LN levelEmpty (LN (LN (LL s22_B s22_W s22_I4 s22_G5x9_ok) (LL s22_B s22_W s22_I4 s22_G5x10_ok)) levelEmpty))) (LL s22_B s22_W s22_I4 s22_G5x11_ok)))
noncomputable def s22_G6x0 : List StP := [([w55,w60,w66,w70,w78,w91],[1,8,13,28,4,2,15,22,55,10,94,95,103,97,104,105,110,0]),([w60,w66,w70,w76,w78,w91],[8,28,1,2,13,18,9,14,6,20,24,15,10,4,95,92,97,96,104,105,0]),([w15,w60,w66,w70,w78,w91],[3,8,13,1,4,10,18,20,22,28,9,24,50,103,116,117,104,93,95,118,0]),([w24,w60,w66,w70,w78,w91],[43,28,1,2,9,6,14,15,8,13,4,5,50,55,10,95,103,116,97,105,104,0]),([w57,w60,w66,w70,w78,w91],[13,4,8,3,9,10,20,22,28,1,5,6,103,97,124,125,122,105,0]),([w25,w60,w66,w70,w78,w91],[34,10,9,7,22,1,20,3,5,6,103,97,127,126,105,128,0]),([w60,w66,w67,w70,w78,w91],[13,8,15,10,6,1,18,20,5,3,103,135,97,136,132,95,105,0]),([w17,w60,w66,w70,w78,w91],[7,34,15,10,6,3,20,14,1,5,96,138,97,140,95,105,139,92,0]),([w55,w60,w70,w78,w91,w98],[3,19,14,11,1,4,5,37,24,9,30,22,10,7,142,110,143,141,144,147,105,151,0]),([w60,w70,w76,w78,w91,w98],[9,3,24,6,2,23,11,12,14,37,10,30,5,27,4,7,151,141,143,147,105,144,114,0]),([w15,w60,w70,w78,w91,w98],[3,27,12,1,4,2,37,5,9,25,22,7,160,161,118,116,105,151,0]),([w24,w60,w70,w78,w91,w98],[14,3,11,19,5,9,6,37,10,24,4,25,7,142,151,143,144,105,147]),([w57,w60,w70,w78,w91,w98],[4,5,12,3,9,37,6,10,1,7,160,143,125,163,0]),([w25,w60,w70,w78,w91,w98],[4,10,6,12,17,3,5,52,59,7,160,151,166,105]),([w60,w67,w70,w78,w91,w98],[27,12,6,1,37,10,4,3,39,7,160,142,135,151,143,179,0]),([w17,w60,w70,w78,w91,w98],[5,10,3,17,11,6,1,2,12,7,141,143,156,138,144,151,105,0]),([w55,w60,w63,w70,w78,w91],[8,3,13,14,1,5,17,4,10,18,62,30,142,116,184,103,151,0]),([w24,w52,w55,w60,w78,w91],[3,43,2,46,6,13,22,5,17,31,30,10,11,25,95,142,91,187]),([w52,w55,w60,w70,w87,w91],[14,7,3,8,1,5,17,22,10,11,48,39,30,142,101,191,184,190,99,0]),([w31,w52,w60,w70,w91],[57,42,34,17,4,6,12,2,3,23,99,188,192,183,145,0]),([w31,w52,w55,w60,w70,w91],[34,19,10,42,3,17,1,6,142,193,99,101,0]),([w52,w55,w60,w76,w78,w91],[8,2,3,9,6,13,22,30,23,4,5,151,193,194,0]),([w52,w55,w60,w67,w78,w91],[7,19,23,6,2,22,17,4,68,42,8,5,57,25,29,142,191,200,112,95,187,0]),([w17,w52,w55,w60,w78,w91],[2,7,34,5,65,17,6,22,10,4,29,68,42,19,9,1,25,187,202,191,186,156,95,0]),([w52,w60,w70,w73,w91],[57,42,5,46,8,49,2,12,23,3,6,115,188,186,157,95,0]),([w15,w24,w52,w60,w78,w91],[3,43,2,46,6,23,22,25,4,78,13,5,10,11,54,95,186,205,151,0]),([w52,w60,w70,w75,w78,w91],[8,2,46,57,27,6,13,18,14,11,4,95,212,188,93,129,151,183,147,105,0]),([w16,w52,w60,w70,w78,w91],[2,4,6,3,23,13,27,42,8,18,14,213,188,183,147,105,129,114,93,0]),([w52,w60,0xcfcccfcccfcccfcc,w70,w78,w91],[3,8,2,46,6,19,13,23,10,17,11,4,95,186,201,151,147,105]),([w52,w56,w60,w70,w78,w91],[2,6,4,28,7,19,8,17,11,191,214,188,186,147,105,129,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x0_ok : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
noncomputable def s22_G6x1 : List StP := [([0x3333303033333030,w52,w60,w70,w78,w91],[9,1,3,5,2,22,7,14,43,17,10,11,6,13,117,186,188,189,217])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x1_ok : K true s22_T s22_t 5 s22_D5 s22_G6x1 = true := rfl
noncomputable def s22_G6x2 : List StP := [([w6,w60,w70,w78,w91],[12,6,23,15,4,3,7,131,105,111,0]),([w26,w60,w70,w78,w91],[9,1,7,3,4,2,5,27,6,14,15,21,32,155,95,154,129,149,0]),([w52,w60,w68,w70,w78,w91],[5,1,3,9,2,12,8,17,14,10,117,183,204,211,114,189,188,0]),([w52,w58,w60,w70,w78,w91],[1,6,4,3,2,24,8,49,117,161,219,188,189,183,114,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x2_ok : K true s22_T s22_t 5 s22_D5 s22_G6x2 = true := rfl
noncomputable def s22_G6x3 : List StP := [([w7,w60,w70,w78,w98],[24,1,3,2,17,14,45,47,37,4,10,105,160,146,182,181,0]),([w52,w60,w70,w78,0xffff0c0cffff0c0c],[10,4,49,36,13,24,1,11,3,8,117,193,176]),([w52,w60,w69,w70,w78,w91],[5,1,28,2,12,7,4,8,17,11,13,117,183,210,95,93,188,189,0]),([w52,0xccccc0c0ccccc0c0,w60,w70,w78,w91],[1,6,4,5,2,7,3,23,8,17,11,13,117,186,216,188,189]),([w52,w60,0xccccfcfcccccfcfc,w70,w78,w91],[9,1,28,24,2,22,7,8,14,49,6,10,11,13,117,183,188,189,218,114,93])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x3_ok : K true s22_T s22_t 5 s22_D5 s22_G6x3 = true := rfl
noncomputable def s22_G6x4 : List StP := [([w5,w52,w55,w60,w70,w78,w91],[2,3,4,1,8,19,5,7,55,16,12,9,90,40,33,105,147,110,116,186,183,153,199,0]),([w5,w52,w60,w70,w76,w78,w91],[2,3,6,1,8,9,12,14,43,24,20,19,4,33,151,114,204,199,0]),([w5,w15,w52,w60,w70,w78,w91],[2,3,1,8,4,12,24,7,19,9,20,16,41,53,40,33,105,147,207,118,186,153,0]),([w5,w24,w52,w60,w70,w78,w91],[2,3,1,8,6,9,14,19,43,5,12,4,55,41,33,151,203,121]),([w5,w52,w57,w60,w70,w78,w91],[2,4,9,3,8,12,6,5,7,20,1,53,199,188,105,125,123,153,147,0]),([w5,w25,w52,w60,w70,w78,w91],[2,4,6,23,8,1,10,12,9,34,5,19,3,20,64,151,209,126]),([w5,w52,w60,w67,w70,w78,w91],[2,6,23,12,8,1,19,5,7,20,31,44,53,4,3,39,60,105,183,135,132,186,153,147,0]),([w5,w17,w52,w60,w70,w78,w91],[2,6,3,12,8,19,10,34,5,7,4,1,20,31,53,29,60,188,105,138,139,186,189,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x4_ok : K true s22_T s22_t 5 s22_D5 s22_G6x4 = true := rfl
noncomputable def s22_G6x5 : List StP := [([w5,w60,w70,w78,w98],[9,1,3,2,38,35,11,4,6,5,21,14,105,152,151,147,91,0]),([w52,w55,w60,w70,w78,w91,w99],[2,1,7,3,4,22,19,55,11,12,9,79,5,32,8,105,161,197,110,116,198,95,0]),([w15,w52,w60,w70,w78,w91,w99],[2,3,1,7,4,22,12,19,9,20,11,41,63,24,32,8,105,206,197,118,93]),([w52,w57,w60,w70,w78,w91,w99],[2,4,6,7,3,28,12,9,13,20,11,19,1,5,8,197,148,125,123,208,198,163]),([w52,w60,w67,w70,w78,w91,w99],[2,12,7,1,6,13,19,20,31,44,11,63,5,4,3,39,8,95,188,197,135,132,179,183,186,189,0]),([w17,w52,w60,w70,w78,w91,w99],[2,12,7,19,6,3,28,10,4,1,20,31,11,29,8,156,105,186,138,139,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x5_ok : K true s22_T s22_t 5 s22_D5 s22_G6x5 = true := rfl
noncomputable def s22_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s22_G6x0) (BL [])) (BL [])) (BL s22_G6x1)) (BL [])) (BL s22_G6x2)) (BN (BL s22_G6x3) (BN (BL []) (BN (BL s22_G6x4) (BL s22_G6x5)))))
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LN (LN (LN (LN (LN (LN (LL s22_B s22_W s22_I5 s22_G6x0_ok) levelEmpty) levelEmpty) (LL s22_B s22_W s22_I5 s22_G6x1_ok)) levelEmpty) (LL s22_B s22_W s22_I5 s22_G6x2_ok)) (LN (LL s22_B s22_W s22_I5 s22_G6x3_ok) (LN levelEmpty (LN (LL s22_B s22_W s22_I5 s22_G6x4_ok) (LL s22_B s22_W s22_I5 s22_G6x5_ok)))))
noncomputable def s22_G7x0 : List StP := [([w60,w66,w70,w78,w91],[4,3,8,13,6,2,15,20,1,28,14,5,129,97,104,117,91,0]),([w60,w70,w78,w91,w98],[5,4,3,12,1,11,6,2,14,59,7,129,147,143,0]),([w52,w55,w60,w70,w78,w91],[2,1,7,8,3,17,4,13,22,19,23,11,9,30,116,193,142,191,147,105,129,121,189,0]),([w52,w60,w70,w76,w78,w91],[10,8,1,49,9,42,3,12,23,30,5,4,6,193,114,203,121,95,189,105,0]),([w15,w52,w60,w70,w78,w91],[10,3,8,23,42,49,22,12,5,9,25,193,93,161,129,116,105,147,0]),([w24,w52,w60,w70,w78,w91],[2,1,7,3,43,46,17,6,13,14,19,8,23,4,11,25,121,193,142,201,147,105,116,95,0]),([w52,w57,w60,w70,w78,w91],[10,13,9,6,5,69,28,8,4,11,1,193,123,189,163,129,105,0]),([w25,w52,w60,w70,w78,w91],[10,34,9,42,4,1,69,5,6,3,193,126,189,166,105,95,0]),([w52,w60,w67,w70,w78,w91],[17,10,13,8,6,1,27,12,11,3,193,132,189,179,129,105,0]),([w17,w52,w60,w70,w78,w91],[10,17,34,42,6,28,12,4,1,29,188,186,139,156,105,189,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G7x0_ok : K true s22_T s22_t 6 s22_D6 s22_G7x0 = true := rfl
noncomputable def s22_G7x1 : List StP := [([0x0000ff000000ff00,w52,w60,w70,w78,w91],[6,5,2,4,1,13,7,11,61,222,117,193,221])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G7x1_ok : K true s22_T s22_t 6 s22_D6 s22_G7x1 = true := rfl
noncomputable def s22_G7x2 : List StP := [([w52,w60,w70,w78,w91,w99],[9,1,3,2,12,4,7,19,6,14,11,8,117,198,147,95,148,129,186,188,0]),([w5,w52,w60,w70,w78,w91],[4,3,1,2,9,69,8,19,6,7,14,105,199,147,130,129,186,188,117,0]),([w52,w60,w70,w78,w91,0xfffff0f0fffff0f0],[5,1,2,3,7,6,11,22,43,75,4,8,117,193,215,0]),([w7,w52,w60,w70,w78,w91],[3,24,2,17,1,68,8,22,14,105,193,220,147,183,117,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G7x2_ok : K true s22_T s22_t 6 s22_D6 s22_G7x2 = true := rfl
noncomputable def s22_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s22_G7x0) (BL [])) (BL [])) (BL s22_G7x1)) (BL [])) (BL [])) (BL s22_G7x2))
theorem s22_I7 : LevelNT true s22_T 7 s22_D7 := (LN (LN (LN (LN (LN (LN (LL s22_B s22_W s22_I6 s22_G7x0_ok) levelEmpty) levelEmpty) (LL s22_B s22_W s22_I6 s22_G7x1_ok)) levelEmpty) levelEmpty) (LL s22_B s22_W s22_I6 s22_G7x2_ok))
noncomputable def s22_G8x0 : List StP := [([w52,w60,w70,w78,w91],[2,5,9,1,7,3,8,12,6,4,23,15,14,11,91,189,147,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G8x0_ok : K true s22_T s22_t 7 s22_D7 s22_G8x0 = true := rfl
noncomputable def s22_D8 : BTree StP := (BL s22_G8x0)
theorem s22_I8 : LevelNT true s22_T 8 s22_D8 := (LL s22_B s22_W s22_I7 s22_G8x0_ok)
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchT s22_B s22_I8 0 rfl
def s23_T : Nat := 0x03c403c403c403c4
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x000000000000aaaa,5,[1,2,3]) := mkSlice (w := 1) s23_B s9_B s9_L rfl
theorem s23_L : LowN true s23_R s23_T 6 := lowProjected (k := 5) s23_B s23_slice (by decide)
def s24_T : Nat := 0xaee0aee0aee0aee0
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s24_B s16_B s16_L rfl
theorem s24_L : LowN true s24_R s24_T 5 := lowProjected (k := 4) s24_B s24_slice (by decide)
def s25_T : Nat := 0x03ee03ee03ee03ee
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s25_B s3_B s3_L rfl
theorem s25_L : LowN true s25_R s25_T 5 := lowProjected (k := 4) s25_B s25_slice (by decide)
def s26_T : Nat := 0x02ee02ee02ee02ee
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s26_B s6_B s6_L rfl
theorem s26_L : LowN true s26_R s26_T 4 := lowProjected (k := 3) s26_B s26_slice (by decide)
def s27_T : Nat := 0x000ff23a000ff23a
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,3,11),(4,0,16)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x0000000055555555,6,[1,2,3,4]),(0x00000000cccccccc,6,[0,2,3,4]),(0x00000000aaaaaaaa,5,[4,1,2,3]),(0x000000000000ffff,6,[2,3,0,1]),(0x0000000000ff00ff,5,[0,4,1,2]),(0x0000000033333333,5,[0,2,3,4]),(0x000000000f0f0f0f,4,[0,4,1,3]),(0x0000000000330033,4,[0,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_Y : ∀ q ∈ s27_Z, SliceN true s27_R s27_T q := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s27_B s23_B s23_L rfl,mkSlice (w := 2) s27_B s10_B s10_L rfl,phaseSlice (w := 1) (flip := true) s24_B s24_L rfl,mkSlice (w := 0) s27_B s20_B s20_L rfl,mkSlice (w := 0) s27_B s25_B s25_L rfl,mkSlice (w := 0) s27_B s25_B s25_L rfl,mkSlice (w := 0) s27_B s26_B s26_L rfl,mkSlice (w := 0) s27_B s3_B s3_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(2,1,2)]))) (RL (3,[]))) (RN (RL (3,[(3,0,2)])) (RL (3,[(1,0,1)])))) (RN (RN (RL (2,[])) (RL (4,[]))) (RN (RL (5,[(1,0,1)])) (RL (7,[]))))) (RN (RN (RN (RN (RL (1,[(1,0,1)])) (RL (3,[(2,0,1)]))) (RL (1,[]))) (RN (RL (4,[(1,0,3)])) (RL (1,[(1,1,2)])))) (RN (RN (RL (3,[(1,0,2)])) (RL (0,[(1,1,2)]))) (RN (RL (6,[])) (RL (0,[(2,1,2)]))))))
def s27_t : Tabs := (18,21,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RN (RN (RL (4,6)) (RL (15,11))) (RL (12,8))) (RN (RN (RL (4,20)) (RL (17,20))) (RL (3,6)))) (RN (RN (RN (RL (9,11)) (RL (5,20))) (RL (16,24))) (RN (RL (14,6)) (RL (14,11))))) (RN (RN (RN (RN (RL (9,8)) (RL (3,0))) (RL (16,0))) (RN (RL (9,25)) (RL (4,0)))) (RN (RN (RN (RL (1,0)) (RL (14,28))) (RL (3,2))) (RN (RL (3,11)) (RL (14,30)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s27_D4 : BTree StP := BL []
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := levelEmpty
noncomputable def s27_G5x0 : List StP := [([w60,w70,w72,w78,w90,w91],[3,5,4,10,1,2,7,18,20,9,15,13,6,8,28,23,27])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x0_ok : K true s27_T s27_t 4 s27_D4 s27_G5x0 = true := rfl
noncomputable def s27_D5 : BTree StP := (BL s27_G5x0)
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := (LL s27_B s27_W s27_I4 s27_G5x0_ok)
noncomputable def s27_G6x0 : List StP := [([w60,w70,w72,w78,w91],[3,11,7,5,21,1,4,15,6,14,2,10,23,25,24,27,26,29,0]),([w52,w60,w70,w78,w90,w91],[16,12,17,1,10,2,3,19,8,36,33,34,35,29,0]),([w10,w52,w60,w70,w78,w91],[4,3,6,1,5,9,11,8,17,16,12,2,7,29,39,32,37,38,24])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x0_ok : K true s27_T s27_t 5 s27_D5 s27_G6x0 = true := rfl
noncomputable def s27_D6 : BTree StP := (BL s27_G6x0)
theorem s27_I6 : LevelNT true s27_T 6 s27_D6 := (LL s27_B s27_W s27_I5 s27_G6x0_ok)
noncomputable def s27_G7x0 : List StP := [([w52,w60,w70,w78,w91],[4,14,5,11,6,7,1,2,3,9,13,31,22,30,32,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G7x0_ok : K true s27_T s27_t 6 s27_D6 s27_G7x0 = true := rfl
noncomputable def s27_D7 : BTree StP := (BL s27_G7x0)
theorem s27_I7 : LevelNT true s27_T 7 s27_D7 := (LL s27_B s27_W s27_I6 s27_G7x0_ok)
theorem s27_L : LowN true s27_R s27_T 8 := lowSearchT s27_B s27_I7 0 rfl
def s28_T : Nat := 0x0254025402540254
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x0000000000000f0f,5,[0,3,1]) := mkSlice (w := 0) s28_B s9_B s9_L rfl
theorem s28_L : LowN true s28_R s28_T 6 := lowProjected (k := 5) s28_B s28_slice (by decide)
def s29_T : Nat := 0xeee8eee8eee8eee8
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s29_B s2_B s2_L rfl
theorem s29_L : LowN true s29_R s29_T 5 := lowProjected (k := 4) s29_B s29_slice (by decide)
def s30_T : Nat := 0xeefaeefaeefaeefa
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s30_B s12_B s12_L rfl
theorem s30_L : LowN true s30_R s30_T 4 := lowProjected (k := 3) s30_B s30_slice (by decide)
def s31_T : Nat := 0x001a001a001a001a
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s31_B s1_B s1_L rfl
theorem s31_L : LowN true s31_R s31_T 5 := lowProjected (k := 4) s31_B s31_slice (by decide)
def s32_T : Nat := 0x000f345c000f345c
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x0000000055555555,7,[1,2,3,4]),(0x000000000000ffff,7,[2,3,0,1]),(0x0000000033333333,6,[0,2,3,4]),(0x00000000aaaaaaaa,6,[2,1,4,3]),(0x00000000cccccccc,5,[2,3,0,4]),(0x0000000000330033,4,[4,0,2]),(0x00000000f0f0f0f0,4,[4,1,0,3]),(0x00000000ff00ff00,5,[2,0,1,4]),(0x0000000000ff00ff,5,[1,4,0,2]),(0x000000000f0f0f0f,4,[1,4,0,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_Y : ∀ q ∈ s32_Z, SliceN true s32_R s32_T q := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s32_B s7_B s7_L rfl,mkSlice (w := 0) s32_B s13_B s13_L rfl,mkSlice (w := 0) s32_B s23_B s23_L rfl,mkSlice (w := 1) s32_B s28_B s28_L rfl,phaseSlice (w := 2) (flip := true) s29_B s29_L rfl,mkSlice (w := 0) s32_B s1_B s1_L rfl,phaseSlice (w := 4) (flip := true) s30_B s30_L rfl,mkSlice (w := 8) s32_B s31_B s31_L rfl,mkSlice (w := 0) s32_B s25_B s25_L rfl,mkSlice (w := 0) s32_B s26_B s26_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,1)]))) (RL (9,[]))) (RN (RN (RL (6,[])) (RL (1,[(3,0,1),(2,0,1)]))) (RL (1,[(2,1,3),(1,4,0)])))) (RN (RN (RN (RL (3,[])) (RL (1,[(0,0,1),(1,0,1),(3,4,5)]))) (RL (0,[(1,0,2)]))) (RN (RL (7,[])) (RL (2,[(2,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (1,[(0,0,1),(1,0,1)]))) (RL (3,[(2,0,1)]))) (RN (RL (0,[(2,1,2)])) (RL (1,[(2,1,3),(3,4,0)])))) (RN (RN (RN (RL (1,[(1,0,3)])) (RL (1,[(3,0,1)]))) (RL (0,[(3,0,2)]))) (RN (RL (8,[])) (RL (1,[(2,1,3)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(2,0,1)]))) (RL (2,[(3,1,2)]))) (RN (RN (RL (2,[(0,1,2)])) (RL (0,[(3,1,2)]))) (RL (0,[(3,0,2),(3,4,1)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(1,1,2)]))) (RL (1,[(1,1,3)]))) (RN (RL (0,[(3,0,1)])) (RL (1,[(1,0,1)]))))) (RN (RN (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(0,1,2),(1,1,2),(3,4,5)]))) (RL (2,[(1,1,2)]))) (RN (RL (3,[(2,0,3)])) (RL (1,[(2,0,1),(1,4,3)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(2,1,2),(1,4,0)]))) (RL (0,[(3,0,2),(1,4,1)]))) (RN (RL (1,[(2,0,3)])) (RL (0,[(0,1,2)])))))))
def s32_t : Tabs := (42,35,s32_C.map (mkCut true s32_Z),(RN (RN (RN (RN (RN (RN (RL (4,5)) (RL (6,20))) (RL (12,8))) (RN (RL (10,14)) (RL (13,9)))) (RN (RN (RL (10,26)) (RL (6,22))) (RN (RL (13,29)) (RL (3,15))))) (RN (RN (RN (RN (RL (10,11)) (RL (13,15))) (RL (16,0))) (RN (RL (16,24)) (RL (2,8)))) (RN (RN (RL (3,11)) (RL (3,5))) (RN (RL (3,7)) (RL (4,14)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (13,11))) (RL (4,8))) (RN (RL (13,28)) (RL (16,28)))) (RN (RN (RL (12,14)) (RL (12,28))) (RN (RL (2,14)) (RL (4,0))))) (RN (RN (RN (RL (6,14)) (RL (3,1))) (RN (RL (10,8)) (RL (2,30)))) (RN (RN (RL (4,20)) (RL (6,7))) (RN (RL (13,5)) (RL (6,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s32_D3 : BTree StP := BL []
theorem s32_I3 : LevelNT true s32_T 3 s32_D3 := levelEmpty
noncomputable def s32_G4x0 : List StP := [([0x0550055005500550,w19,w60,w70,w91],[2,14,8,18,22,12,4,33,28])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_G4x0_ok : K true s32_T s32_t 3 s32_D3 s32_G4x0 = true := rfl
noncomputable def s32_D4 : BTree StP := (BL s32_G4x0)
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := (LL s32_B s32_W s32_I3 s32_G4x0_ok)
noncomputable def s32_G5x0 : List StP := [([w19,w52,w60,w70,w91],[4,1,2,14,22,11,5,3,18,12,6,26,7,10,71,72,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_G5x0_ok : K true s32_T s32_t 4 s32_D4 s32_G5x0 = true := rfl
noncomputable def s32_D5 : BTree StP := (BL s32_G5x0)
theorem s32_I5 : LevelNT true s32_T 5 s32_D5 := (LL s32_B s32_W s32_I4 s32_G5x0_ok)
noncomputable def s32_G6x0 : List StP := [([w10,w52,w60,w70,w76,w78,w91],[3,5,1,8,6,11,7,9,19,15,4,10,34,2,17,14,45,41,46,47]),([w24,w52,w60,w70,w78,w90,w91],[24,21,4,2,19,16,1,9,8,12,6,17,3,10,15,5,7,53,49,54,55,52]),([w52,w60,w70,0xf3f0f3f0f3f0f3f0,w78,w91],[2,1,4,8,3,5,6,7,17,10,60,55,59,50]),([w52,0xc0f0c0f0c0f0c0f0,w60,w70,w78,w91],[3,2,4,8,1,11,5,17,10,41,61,62,64,50]),([w52,w60,w67,w70,w90,w91],[2,1,8,6,11,7,4,13,20,16,21,24,9,15,52,44,70,0]),([w52,0xccfcccfcccfcccfc,w70,w78,w91],[20,23,13,31,6,1,3,8,5,7,75,41,63,48]),([w10,w17,w52,w60,w70,w91],[3,2,5,1,8,4,11,7,14,16,26,13,12,20,29,6,15,48,76,50,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_G6x0_ok : K true s32_T s32_t 5 s32_D5 s32_G6x0 = true := rfl
noncomputable def s32_D6 : BTree StP := (BL s32_G6x0)
theorem s32_I6 : LevelNT true s32_T 6 s32_D6 := (LL s32_B s32_W s32_I5 s32_G6x0_ok)
noncomputable def s32_G7x0 : List StP := [([w52,w60,w70,w76,w78,w91],[11,19,1,13,16,6,3,9,23,2,41,39,42,43,38,40,44,48,0]),([w24,w52,w60,w70,w78,w91],[1,16,8,11,2,3,5,9,6,10,32,12,41,49,51,43,48,38,52,0]),([w52,w60,w70,w78,w89,w91],[3,9,5,13,1,12,4,35,7,27,2,16,43,56,57,48]),([w25,w52,w60,w70,w78,w91],[17,22,3,1,5,12,4,7,10,50,41,58,66,38,40,0]),([w52,w60,w67,w70,w78,w91],[3,13,2,5,6,1,11,9,4,18,43,67,68,40,69,0]),([w52,w60,w70,w78,w90,w91],[2,19,1,3,6,21,4,9,25,10,18,15,7,48,73,65,55,40,44,41,74,0]),([w10,w52,w60,w70,w78,w91],[1,8,2,3,5,6,11,9,25,15,4,7,10,14,48,46,69,64,38,41,68,52,0]),([w17,w52,w60,w70,w78,w91],[3,5,2,12,13,1,4,6,9,7,14,43,77,74,65,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_G7x0_ok : K true s32_T s32_t 6 s32_D6 s32_G7x0 = true := rfl
noncomputable def s32_D7 : BTree StP := (BL s32_G7x0)
theorem s32_I7 : LevelNT true s32_T 7 s32_D7 := (LL s32_B s32_W s32_I6 s32_G7x0_ok)
noncomputable def s32_G8x0 : List StP := [([w52,w60,w70,w78,w91],[2,1,30,4,8,5,11,3,6,9,10,36,37,38,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_G8x0_ok : K true s32_T s32_t 7 s32_D7 s32_G8x0 = true := rfl
noncomputable def s32_D8 : BTree StP := (BL s32_G8x0)
theorem s32_I8 : LevelNT true s32_T 8 s32_D8 := (LL s32_B s32_W s32_I7 s32_G8x0_ok)
theorem s32_L : LowN true s32_R s32_T 9 := lowSearchT s32_B s32_I8 0 rfl
def s33_T : Nat := 0x0ffe0ffe0ffe0ffe
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s33_B s3_B s3_L rfl
theorem s33_L : LowN true s33_R s33_T 5 := lowProjected (k := 4) s33_B s33_slice (by decide)
def s34_T : Nat := 0x000ffefe000ffefe
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x0000000000ff00ff,5,[0,1,2,4]) := mkSlice (w := 0) s34_B s33_B s33_L rfl
theorem s34_L : LowN true s34_R s34_T 6 := lowProjected (k := 5) s34_B s34_slice (by decide)
def s35_T : Nat := 0x000003ce000003ce
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x000000000000ffff,5,[0,1,2,3]) := mkSlice (w := 0) s35_B s14_B s14_L rfl
theorem s35_L : LowN true s35_R s35_T 6 := lowProjected (k := 5) s35_B s35_slice (by decide)
def s36_T : Nat := 0xeee6eee6eee6eee6
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x00000000000000ff,4,[2,0,1]) := mkSlice (w := 0) s36_B s17_B s17_L rfl
theorem s36_L : LowN true s36_R s36_T 5 := lowProjected (k := 4) s36_B s36_slice (by decide)
def s37_T : Nat := 0x003e003e003e003e
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_slice : SliceN true s37_R s37_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s37_B s3_B s3_L rfl
theorem s37_L : LowN true s37_R s37_T 5 := lowProjected (k := 4) s37_B s37_slice (by decide)
def s38_T : Nat := 0xeee6e8e0eee6e8e0
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11),(4,1,17)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_slice : SliceN true s38_R s38_T (0x000000000f0f0f0f,6,[3,4,0,1]) := mkSlice (w := 0) s38_B s18_B s18_L rfl
theorem s38_L : LowN true s38_R s38_T 7 := lowProjected (k := 6) s38_B s38_slice (by decide)
def s39_T : Nat := 0x000efefe000efefe
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,4,20)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_slice : SliceN true s39_R s39_T (0x0000000000ff00ff,4,[0,1,2,4]) := mkSlice (w := 0) s39_B s21_B s21_L rfl
theorem s39_L : LowN true s39_R s39_T 5 := lowProjected (k := 4) s39_B s39_slice (by decide)
def s40_T : Nat := 0xe8a8e8a8e8a8e8a8
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_slice : SliceN true s40_R s40_T (0x000000000000ff00,4,[0,1,2]) := mkSlice (w := 8) s40_B s2_B s2_L rfl
theorem s40_L : LowN true s40_R s40_T 5 := lowProjected (k := 4) s40_B s40_slice (by decide)
def stop_T : Nat := 0x010b010a57575752
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,8,[4,3,0,5,2]),(0xcccccccccccccccc,7,[0,4,2,3,5]),(0x0f0f0f0f0f0f0f0f,9,[4,0,5,1,3]),(0x00ff00ff00ff00ff,8,[4,1,0,5,2]),(0x00cc00cc00cc00cc,6,[4,0,5,2]),(0x0000ffff0000ffff,9,[1,3,0,5,2]),(0x1111111111111111,4,[3,4,2,5]),(0x0000aaaa0000aaaa,4,[2,3,1,5]),(0x00000000ffffffff,6,[3,4,2,1,0]),(0xffffffff00000000,6,[4,0,1,3,2]),(0xcccc0000cccc0000,5,[0,5,2,3]),(0x0000000033333333,5,[3,4,0,2]),(0x3333333300000000,5,[4,0,3,2]),(0x0000330000003300,4,[0,2,5]),(0xffff0000ffff0000,7,[0,5,2,3,1]),(0x5555555555555555,5,[3,4,2,1,5]),(0x0000cccc0000cccc,6,[0,2,3,5]),(0xff000000ff000000,5,[0,5,1,2]),(0x0000ff000000ff00,5,[0,5,1,2]),(0x0055005500550055,4,[4,2,1,5]),(0x0000555500005555,4,[3,2,1,5]),(0x0000000000ff00ff,5,[4,2,1,0]),(0x0000000000330033,4,[4,0,2]),(0x000000cc000000cc,5,[0,5,2]),(0x0000333300003333,7,[3,0,5,2]),(0xffff000000000000,4,[2,3,1,0]),(0x00000000000000ff,4,[2,1,0]),(0xaaaa0000aaaa0000,4,[2,3,1,5]),(0x000000ff000000ff,6,[1,0,5,2]),(0x0000ffff00000000,5,[0,1,3,2]),(0x0011001100110011,3,[4,2,5]),(0x000000000000ffff,5,[3,2,1,0]),(0x3333000033330000,5,[2,0,5,3]),(0x3300000033000000,4,[0,2,5]),(0x00ff000000ff0000,5,[2,1,0,5]),(0x0303030300000000,4,[4,0,3]),(0x00000f0000000f00,4,[0,1,5]),(0x0f0f00000f0f0000,6,[3,1,0,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s8_B s8_L rfl,mkSlice (w := 2) stop_B s11_B s11_L rfl,mkSlice (w := 0) stop_B s22_B s22_L rfl,mkSlice (w := 0) stop_B s27_B s27_L rfl,mkSlice (w := 2) stop_B s10_B s10_L rfl,mkSlice (w := 0) stop_B s32_B s32_L rfl,mkSlice (w := 0) stop_B s21_B s21_L rfl,phaseSlice (w := 1) (flip := true) s30_B s30_L rfl,mkSlice (w := 0) stop_B s34_B s34_L rfl,mkSlice (w := 32) stop_B s35_B s35_L rfl,phaseSlice (w := 18) (flip := true) s36_B s36_L rfl,mkSlice (w := 0) stop_B s33_B s33_L rfl,mkSlice (w := 32) stop_B s37_B s37_L rfl,phaseSlice (w := 8) (flip := true) s2_B s2_L rfl,phaseSlice (w := 16) (flip := true) s38_B s38_L rfl,mkSlice (w := 0) stop_B s39_B s39_L rfl,mkSlice (w := 2) stop_B s28_B s28_L rfl,phaseSlice (w := 24) (flip := true) s29_B s29_L rfl,phaseSlice (w := 8) (flip := true) s29_B s29_L rfl,mkSlice (w := 0) stop_B s26_B s26_L rfl,mkSlice (w := 0) stop_B s26_B s26_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 0) stop_B s3_B s3_L rfl,mkSlice (w := 2) stop_B s9_B s9_L rfl,mkSlice (w := 0) stop_B s7_B s7_L rfl,phaseSlice (w := 48) (flip := true) s30_B s30_L rfl,mkSlice (w := 0) stop_B s1_B s1_L rfl,phaseSlice (w := 17) (flip := true) s30_B s30_L rfl,mkSlice (w := 0) stop_B s23_B s23_L rfl,mkSlice (w := 32) stop_B s31_B s31_L rfl,mkSlice (w := 0) stop_B s6_B s6_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,phaseSlice (w := 16) (flip := true) s40_B s40_L rfl,phaseSlice (w := 24) (flip := true) s2_B s2_L rfl,phaseSlice (w := 16) (flip := true) s24_B s24_L rfl,mkSlice (w := 32) stop_B s3_B s3_L rfl,phaseSlice (w := 8) (flip := true) s2_B s2_L rfl,phaseSlice (w := 16) (flip := true) s18_B s18_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(1,1,2),(2,5,3)]))) (RL (0,[(3,1,2),(1,0,1),(1,5,3)]))) (RN (RN (RL (0,[(3,1,2),(3,5,3),(1,0,1),(1,7,2)])) (RL (2,[(1,2,4),(2,5,1)]))) (RL (5,[(3,2,3),(2,2,3),(1,6,1)])))) (RN (RN (RN (RL (5,[(3,2,3),(3,0,2)])) (RL (2,[(2,1,2),(3,1,2),(1,5,6),(1,5,0)]))) (RL (11,[(1,0,1),(1,4,2)]))) (RN (RL (2,[(2,2,4),(3,5,1),(1,0,4),(1,7,1)])) (RL (0,[(2,2,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (4,[(0,1,2),(1,1,2)])) (RL (37,[(3,0,3),(3,4,2)]))) (RL (2,[(2,1,4),(1,1,2)]))) (RN (RL (23,[(2,0,1)])) (RL (5,[(3,0,3)])))) (RN (RN (RN (RL (2,[(2,1,3),(1,0,1)])) (RL (3,[(3,1,2)]))) (RL (5,[(3,2,3),(1,2,3)]))) (RN (RL (5,[(3,1,2),(2,5,3)])) (RL (22,[])))))) (RN (RN (RN (RN (RN (RL (3,[(1,0,2)])) (RL (0,[(1,0,1),(3,1,3),(3,6,2)]))) (RL (5,[(0,1,3),(3,5,2)]))) (RN (RL (2,[(1,0,1),(1,1,4),(2,6,2)])) (RL (32,[])))) (RN (RN (RN (RL (14,[(2,0,1)])) (RL (2,[(2,2,4),(2,1,2)]))) (RL (5,[(2,2,3),(3,2,3)]))) (RN (RL (0,[(1,1,3),(1,5,2)])) (RL (2,[(0,1,2),(3,5,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (4,[(2,1,2)])) (RL (0,[(2,2,3),(3,5,1)]))) (RL (28,[(2,1,2)]))) (RN (RL (3,[(0,2,3),(1,2,3)])) (RL (2,[(2,2,4),(1,0,1)])))) (RN (RN (RN (RL (2,[(3,1,2),(2,1,3)])) (RL (2,[(2,2,3)]))) (RL (5,[(2,2,3),(3,5,1)]))) (RN (RL (2,[(2,1,4),(3,5,2),(1,5,0)])) (RL (0,[(1,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(1,1,3),(1,0,1)])) (RL (2,[(1,0,4),(1,1,2)]))) (RL (2,[(1,0,1),(2,1,4),(3,6,2)]))) (RN (RN (RL (2,[(1,1,4),(1,0,1)])) (RL (2,[(2,2,4),(3,5,1),(1,6,0)]))) (RL (5,[(1,0,1)])))) (RN (RN (RN (RL (5,[(1,2,3)])) (RL (4,[(2,1,2),(3,4,0)]))) (RL (2,[(0,1,2),(1,0,1)]))) (RN (RL (0,[(1,1,2),(1,5,0)])) (RL (3,[(0,2,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (2,[(2,1,2),(1,5,4),(1,5,0)]))) (RL (2,[(2,1,4),(1,1,2),(1,0,4),(2,7,1)]))) (RN (RL (3,[(1,2,3)])) (RL (2,[(1,0,1),(1,2,4)])))) (RN (RN (RN (RL (2,[(2,1,3),(1,1,2)])) (RL (2,[(1,3,4),(2,5,2),(3,6,1)]))) (RL (3,[(1,0,2),(3,5,3)]))) (RN (RL (2,[(2,1,2),(2,1,4),(1,6,0)])) (RL (2,[(0,1,2),(1,1,2),(3,5,6),(2,6,3)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (2,[(2,2,4),(1,1,2)]))) (RL (2,[(2,1,4),(0,1,2)]))) (RN (RL (2,[(0,1,2),(1,1,4),(1,1,2)])) (RL (5,[(1,0,3),(0,5,2)])))) (RN (RN (RN (RL (2,[(0,1,2),(2,1,3),(1,6,2)])) (RL (0,[(3,2,3),(1,0,1)]))) (RL (5,[(2,2,3),(1,2,3),(2,6,0)]))) (RN (RL (5,[(1,1,2),(3,5,3)])) (RL (2,[(1,1,2),(0,1,2),(1,6,0)]))))) (RN (RN (RN (RN (RL (2,[(1,1,3),(2,5,2)])) (RL (2,[(3,1,2),(2,1,2),(3,6,4)]))) (RL (2,[(1,0,1)]))) (RN (RL (26,[])) (RL (2,[(1,0,1),(2,5,2),(1,6,4)])))) (RN (RN (RN (RL (3,[(3,2,3)])) (RL (5,[(1,1,2),(3,1,3),(3,6,2)]))) (RL (2,[(3,1,2),(2,1,2),(1,0,1)]))) (RN (RL (28,[(0,1,2)])) (RL (3,[(1,2,3),(2,5,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (5,[(3,1,3),(1,2,3),(2,6,0)]))) (RL (0,[(1,1,3),(3,5,2)]))) (RN (RN (RL (5,[(3,1,2)])) (RL (0,[(3,1,3),(1,5,2)]))) (RL (1,[(3,0,1)])))) (RN (RN (RN (RL (14,[(0,0,1),(1,0,1)])) (RL (2,[(3,1,2),(2,1,2),(1,0,4)]))) (RL (2,[(0,1,2),(3,5,3),(1,0,1)]))) (RN (RL (2,[(2,2,4),(1,0,4),(1,6,1)])) (RL (9,[(1,1,2)]))))) (RN (RN (RN (RN (RL (2,[(1,1,3),(1,1,2)])) (RL (2,[(2,1,2),(1,5,4),(1,6,0)]))) (RL (5,[(1,2,3),(2,5,0)]))) (RN (RL (14,[(0,0,1)])) (RL (3,[(1,0,2),(0,5,3)])))) (RN (RN (RN (RL (2,[(0,1,2),(2,1,3)])) (RL (3,[(0,1,3),(3,5,2)]))) (RL (3,[(1,0,2),(1,2,3),(0,6,1)]))) (RN (RL (5,[(3,1,2),(0,2,3),(1,2,3)])) (RL (2,[(0,1,2),(1,1,2),(3,5,6)])))))) (RN (RN (RN (RN (RN (RL (2,[(1,0,1),(1,1,3),(2,6,2)])) (RL (2,[(1,0,4),(1,1,2),(2,6,4)]))) (RL (5,[(0,1,2)]))) (RN (RL (21,[])) (RL (4,[(1,0,1),(2,4,2)])))) (RN (RN (RN (RL (2,[(2,1,3),(1,5,2)])) (RL (2,[(3,1,2),(1,5,4)]))) (RL (5,[(1,2,3),(0,2,3),(3,6,5)]))) (RN (RL (2,[(1,1,4),(2,5,2)])) (RL (2,[(0,1,2)]))))) (RN (RN (RN (RN (RL (2,[(3,1,2),(1,1,3),(2,6,2)])) (RL (14,[(2,0,1),(3,5,3)]))) (RL (2,[(2,1,4),(1,0,4)]))) (RN (RL (3,[(0,2,3)])) (RL (2,[(1,0,1),(2,5,2),(0,5,2)])))) (RN (RN (RN (RL (2,[(1,1,4)])) (RL (2,[(2,2,4),(1,0,4),(2,6,1)]))) (RL (2,[(2,1,2),(3,5,4),(1,0,1)]))) (RN (RL (0,[(3,1,2),(0,5,3)])) (RL (2,[(2,1,2),(1,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(0,2,3),(1,0,2)])) (RL (5,[(2,1,2),(1,2,3),(2,6,1)]))) (RL (2,[(2,1,2),(1,0,4),(2,1,4),(3,7,2)]))) (RN (RL (5,[(1,1,2),(0,5,3)])) (RL (32,[(0,2,3)])))) (RN (RN (RN (RL (2,[(2,1,2),(2,1,3),(1,6,0)])) (RL (2,[(2,1,2),(1,0,4),(2,6,1)]))) (RL (2,[(0,1,2),(1,0,1),(3,5,6),(1,7,4)]))) (RN (RL (2,[(1,1,4),(0,5,2),(1,5,0)])) (RL (2,[(0,1,2),(1,5,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (0,[(2,2,3),(1,5,1)])) (RL (3,[(2,2,3),(3,5,0)]))) (RL (1,[(2,0,3)]))) (RN (RL (2,[(1,1,2),(1,0,4),(1,6,1)])) (RL (0,[(1,0,2),(3,1,3),(1,6,2)])))) (RN (RN (RN (RL (19,[])) (RL (2,[(1,2,3),(0,5,1)]))) (RL (2,[(1,0,1),(1,1,2),(0,5,2)]))) (RN (RL (5,[(3,1,2),(1,5,3)])) (RL (9,[(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (4,[(0,1,2)])) (RL (2,[(2,1,2)]))) (RL (2,[(0,1,2),(2,1,4),(1,0,4)]))) (RN (RL (0,[(1,0,1),(1,5,2)])) (RL (5,[(3,0,3),(1,5,2)])))) (RN (RN (RN (RL (2,[(1,0,1),(2,1,3),(3,6,2)])) (RL (0,[(0,1,3)]))) (RL (0,[(1,0,2),(2,5,1)]))) (RN (RL (0,[(3,1,2),(1,5,0)])) (RL (2,[(0,1,2),(1,1,2),(3,5,6),(1,5,0)]))))) (RN (RN (RN (RN (RL (5,[(3,0,2)])) (RL (0,[(2,2,3),(1,5,0),(3,1,6)]))) (RL (5,[(0,2,3),(1,5,0),(1,2,3)]))) (RN (RL (14,[(3,0,1)])) (RL (14,[(0,1,3)])))) (RN (RN (RN (RL (14,[(2,0,3),(3,5,1)])) (RL (2,[(1,2,4)]))) (RL (2,[(3,1,2),(1,0,1)]))) (RN (RL (0,[(1,0,2),(3,1,2),(1,6,3)])) (RL (2,[(1,1,2),(0,5,3)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (2,[(1,1,3)])) (RL (5,[(0,1,2),(1,2,3),(2,6,0)]))) (RL (5,[(1,1,3),(0,5,2)]))) (RN (RN (RL (2,[(2,1,4),(1,0,4),(1,6,1)])) (RL (0,[(3,1,3),(1,1,3)]))) (RL (2,[(1,0,1),(1,3,4),(0,6,1)])))) (RN (RN (RN (RL (9,[(2,0,1)])) (RL (5,[(2,2,3),(3,2,3),(1,5,6),(2,7,0)]))) (RL (5,[(0,2,3),(1,2,3),(3,5,0)]))) (RN (RL (14,[(2,1,3),(3,5,0)])) (RL (5,[(2,2,3),(0,2,3),(1,6,0)]))))) (RN (RN (RN (RN (RL (0,[(1,2,3)])) (RL (3,[(2,2,3),(1,5,0)]))) (RL (21,[(0,2,3)]))) (RN (RL (24,[(2,1,2),(1,4,0)])) (RL (34,[])))) (RN (RN (RN (RL (5,[(0,0,2),(1,2,3)])) (RL (5,[(2,2,3),(3,5,0)]))) (RL (0,[(1,0,2),(3,5,3)]))) (RN (RL (2,[(0,1,2),(1,1,2),(2,1,4),(1,7,0)])) (RL (2,[(0,1,2),(1,1,2),(3,5,6),(2,7,3)])))))) (RN (RN (RN (RN (RN (RL (5,[(0,2,3)])) (RL (0,[(3,1,3),(1,0,1)]))) (RL (0,[(3,1,2),(1,0,2)]))) (RN (RL (5,[(1,1,2),(2,5,3)])) (RL (2,[(1,0,1),(2,5,3),(2,5,2)])))) (RN (RN (RN (RL (2,[(3,1,2),(2,1,3),(1,6,0)])) (RL (2,[(3,1,2)]))) (RL (5,[(3,2,3),(0,2,3)]))) (RN (RL (5,[(1,1,2),(1,5,3)])) (RL (2,[(0,1,2),(3,5,3),(1,1,2)]))))) (RN (RN (RN (RN (RL (4,[(3,1,2)])) (RL (0,[(2,2,3),(3,5,1),(1,5,0)]))) (RL (2,[(2,1,4),(3,1,2)]))) (RN (RL (2,[(2,1,2),(1,1,4)])) (RL (0,[(1,0,2),(0,5,3)])))) (RN (RN (RN (RL (3,[])) (RL (2,[(1,0,4),(2,5,1)]))) (RL (31,[(1,0,3)]))) (RN (RL (5,[(3,1,3),(3,5,2)])) (RL (0,[(0,2,3),(1,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,0,1),(2,5,2)]))) (RL (2,[(2,1,2),(2,1,4),(3,6,2)]))) (RN (RL (2,[(1,1,4),(1,0,1),(2,6,4)])) (RL (2,[(1,0,1),(1,3,4),(0,6,2)])))) (RN (RN (RN (RL (14,[(1,0,1)])) (RL (2,[(2,1,2),(1,0,4),(3,5,6)]))) (RL (2,[(0,1,2),(1,0,1),(3,5,6)]))) (RN (RL (3,[(2,0,2)])) (RL (2,[(1,1,2),(0,1,2),(1,6,3)]))))) (RN (RN (RN (RN (RL (1,[(2,0,4)])) (RL (12,[(1,0,2)]))) (RL (21,[(2,0,3)]))) (RN (RL (0,[(3,1,3),(1,1,2)])) (RL (2,[(1,0,1),(1,2,4),(0,6,1)])))) (RN (RN (RN (RL (2,[(2,1,3),(2,1,2),(1,6,4)])) (RL (2,[(1,3,4),(2,5,2)]))) (RL (0,[(3,1,3),(1,0,2)]))) (RN (RL (2,[(3,1,2),(2,1,4),(1,6,0)])) (RL (2,[(0,1,2),(1,1,2),(0,6,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,2,3)])) (RL (0,[(1,2,3),(2,5,1)]))) (RL (2,[(0,1,2),(2,1,4),(1,1,2)]))) (RN (RL (21,[(1,0,3)])) (RL (5,[(1,0,3),(2,5,2)])))) (RN (RN (RN (RL (2,[(2,1,3),(3,5,2)])) (RL (2,[(1,3,4),(0,5,1)]))) (RL (5,[(0,2,3),(1,2,3),(2,6,0)]))) (RN (RL (0,[(3,1,2)])) (RL (0,[(0,2,3),(1,5,0),(3,1,6)]))))) (RN (RN (RN (RN (RL (2,[(2,1,3),(1,5,0)])) (RL (1,[(2,0,4),(1,5,1)]))) (RL (2,[(1,0,1),(0,1,2),(1,6,3)]))) (RN (RL (5,[(1,1,2),(3,2,3)])) (RL (0,[(1,0,2),(2,5,3),(3,6,1)])))) (RN (RN (RN (RL (2,[(1,1,4),(2,1,4),(3,6,2)])) (RL (2,[(2,2,4),(1,0,4)]))) (RL (2,[(2,1,2),(1,0,1),(2,6,4)]))) (RN (RL (2,[(2,1,4),(1,5,2)])) (RL (5,[(1,0,1),(1,2,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(1,0,2)])) (RL (2,[(1,1,2),(2,5,4),(2,5,3)]))) (RL (2,[(2,1,4),(3,5,2)]))) (RN (RN (RL (5,[(3,1,2),(2,1,2)])) (RL (2,[(2,2,4),(3,5,1)]))) (RL (2,[(1,0,1),(1,3,4),(2,6,1)])))) (RN (RN (RN (RL (11,[(1,1,2)])) (RL (0,[(2,2,3),(1,0,1)]))) (RL (2,[(0,1,2),(3,5,3),(1,0,1),(1,1,2)]))) (RN (RL (5,[(3,1,3),(2,1,2)])) (RL (1,[(0,0,4),(1,5,1)]))))) (RN (RN (RN (RN (RL (5,[(2,2,3),(1,2,3)])) (RL (2,[(1,0,4),(2,5,1),(2,1,2),(1,7,4)]))) (RL (2,[(2,1,4),(1,0,4),(1,1,2)]))) (RN (RL (5,[(0,2,3),(1,1,2)])) (RL (2,[(1,0,1),(2,5,2),(2,5,4)])))) (RN (RN (RN (RL (2,[(0,1,2),(2,1,3),(1,1,2)])) (RL (2,[(1,3,4),(2,5,2),(1,6,1)]))) (RL (3,[(1,0,2),(1,2,3),(2,6,1)]))) (RN (RL (5,[(3,1,2),(1,2,3)])) (RL (2,[(1,0,4),(0,1,2),(1,1,2),(3,6,7)])))))) (RN (RN (RN (RN (RN (RL (9,[(1,0,1)])) (RL (5,[(3,1,3),(1,2,3)]))) (RL (5,[(3,2,3),(0,1,2)]))) (RN (RL (2,[(0,1,2),(1,1,4)])) (RL (5,[(1,0,3)])))) (RN (RN (RN (RL (5,[(3,2,3)])) (RL (2,[(1,0,4),(3,1,2),(1,6,4)]))) (RL (2,[(0,1,2),(1,0,1),(1,1,2),(0,7,3)]))) (RN (RL (5,[(3,1,3),(1,5,2)])) (RL (2,[(0,1,2),(1,5,4)]))))) (RN (RN (RN (RN (RL (2,[(1,1,3),(0,5,2)])) (RL (3,[(2,2,3),(3,2,3),(1,5,6)]))) (RL (4,[(2,0,1)]))) (RN (RL (1,[(1,1,3),(1,5,0)])) (RL (1,[(1,0,1),(2,5,4),(1,6,3)])))) (RN (RN (RN (RL (2,[(2,1,4),(1,1,4)])) (RL (2,[(2,2,4),(1,0,4),(1,5,1)]))) (RL (16,[(0,0,3)]))) (RN (RL (2,[(1,0,4),(2,1,4),(0,6,2)])) (RL (2,[(3,1,2),(1,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[(1,0,2),(0,5,3)])) (RL (5,[(2,1,2),(0,1,3)]))) (RL (5,[(2,2,3),(3,1,2),(3,6,3)]))) (RN (RL (5,[(3,1,2),(0,5,3)])) (RL (5,[(1,0,1),(2,5,3)])))) (RN (RN (RN (RL (5,[(3,0,2),(0,5,3)])) (RL (2,[(2,2,4),(2,1,2),(1,0,4)]))) (RL (29,[]))) (RN (RL (0,[(1,1,2),(0,5,3)])) (RL (2,[(0,1,2),(1,1,2),(3,5,6),(1,5,3)]))))) (RN (RN (RN (RN (RL (2,[(1,1,3),(2,1,2),(1,6,4)])) (RL (2,[(1,0,4),(2,1,2),(1,6,4)]))) (RL (2,[(2,1,4),(2,1,2),(1,0,4)]))) (RN (RL (2,[(1,1,2),(1,1,4),(0,6,2)])) (RL (2,[(1,0,1),(2,2,4),(3,6,1)])))) (RN (RN (RN (RL (5,[(2,2,3),(3,0,2)])) (RL (2,[(2,2,3),(1,5,1)]))) (RL (2,[(2,1,2),(1,0,1)]))) (RN (RL (0,[(3,1,2),(1,5,0),(1,5,3)])) (RL (21,[(3,2,3)])))))) (RN (RN (RN (RN (RN (RL (2,[(1,1,3),(0,1,2),(1,1,2)])) (RL (36,[]))) (RL (14,[(2,0,3)]))) (RN (RL (5,[(2,1,2)])) (RL (5,[(3,0,3),(3,5,2)])))) (RN (RN (RN (RL (0,[(2,2,3),(3,2,3)])) (RL (3,[(0,1,3)]))) (RL (2,[(2,1,2),(1,0,1),(1,1,2)]))) (RN (RL (2,[(0,1,2),(2,1,4),(1,6,0)])) (RL (2,[(0,1,2),(1,1,2)]))))) (RN (RN (RN (RN (RL (2,[(0,1,2),(2,1,3),(1,6,0)])) (RL (9,[(2,0,3)]))) (RL (2,[(0,1,2),(1,5,3),(1,0,1),(3,5,7)]))) (RN (RL (2,[(1,1,4),(2,2,4),(3,6,1)])) (RL (2,[(0,1,2),(1,5,3),(2,1,2),(1,7,4)])))) (RN (RN (RN (RL (15,[(1,0,1)])) (RL (2,[(1,2,4),(0,5,1)]))) (RL (2,[(3,1,2),(1,0,1),(0,6,2)]))) (RN (RL (2,[(2,1,4),(1,0,4),(1,5,2)])) (RL (2,[(1,0,4),(1,1,2),(0,6,3)])))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (2,[(1,0,4),(1,1,2),(2,6,3)]))) (RL (1,[(2,0,3),(1,1,3)]))) (RN (RN (RL (0,[(3,1,2),(1,0,1),(1,6,2)])) (RL (2,[(2,2,4),(1,2,4)]))) (RL (2,[(1,3,4),(1,0,1)])))) (RN (RN (RN (RL (2,[(0,1,2),(1,1,2),(2,1,3),(1,7,0)])) (RL (2,[(2,1,2),(3,1,2),(1,5,6)]))) (RL (29,[(1,0,1)]))) (RN (RL (0,[(3,1,3),(3,5,2),(1,0,1),(1,7,2)])) (RL (2,[(0,1,2),(2,1,2),(1,6,0)]))))) (RN (RN (RN (RN (RL (5,[(1,0,2),(0,2,3),(1,2,3)])) (RL (2,[(3,1,2),(2,1,2),(1,6,4)]))) (RL (5,[(1,2,3),(0,5,0)]))) (RN (RL (2,[(0,1,2),(1,0,4),(1,6,1),(3,5,7)])) (RL (2,[(1,0,1),(2,5,4)])))) (RN (RN (RN (RL (5,[(0,0,2)])) (RL (3,[(0,1,3),(1,5,2)]))) (RL (30,[]))) (RN (RL (5,[(3,2,3),(3,1,2)])) (RL (2,[(0,1,2),(1,1,2),(3,5,6),(0,7,3)])))))) (RN (RN (RN (RN (RN (RL (8,[(1,1,4)])) (RL (2,[(2,2,4),(1,0,4),(1,1,2)]))) (RL (28,[(3,1,2)]))) (RN (RL (5,[(2,2,3),(1,5,1)])) (RL (1,[(1,0,1),(2,5,4)])))) (RN (RN (RN (RL (16,[(2,0,3)])) (RL (5,[(2,2,3),(3,1,3)]))) (RL (2,[(3,1,2),(0,1,2),(1,0,1)]))) (RN (RL (2,[(1,2,4),(1,5,1)])) (RL (14,[(0,0,1),(3,5,4)]))))) (RN (RN (RN (RN (RL (2,[(1,1,3),(3,1,2)])) (RL (2,[(2,1,2),(3,5,4)]))) (RL (2,[(2,1,2),(2,1,4),(1,0,4),(2,7,1)]))) (RN (RL (1,[(1,0,3)])) (RL (5,[(3,1,3)])))) (RN (RN (RN (RL (2,[])) (RL (2,[(1,0,4)]))) (RL (2,[(2,1,2),(1,5,4),(1,0,1),(3,5,7)]))) (RN (RL (0,[(3,1,2),(3,5,3),(1,5,0)])) (RL (2,[(0,1,2),(1,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[(1,0,1)])) (RL (2,[(1,1,2),(1,0,4),(2,6,1)]))) (RL (0,[(1,0,2),(3,1,2),(3,6,3)]))) (RN (RN (RL (0,[(1,1,2),(1,0,2),(2,6,1)])) (RL (2,[(2,2,4)]))) (RL (5,[(1,0,1),(0,5,3)])))) (RN (RN (RN (RL (0,[(1,0,2),(1,2,3)])) (RL (0,[(2,2,3),(1,0,1),(3,5,6)]))) (RL (5,[(2,2,3),(0,2,3)]))) (RN (RL (2,[(1,1,4),(1,5,0)])) (RL (2,[(0,1,2),(1,5,3)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (2,[(2,1,2),(3,1,2),(1,5,6),(1,5,4)]))) (RL (8,[(1,0,1),(2,5,4)]))) (RN (RL (5,[(1,2,3),(2,2,3),(1,6,1)])) (RL (5,[(1,1,3)])))) (RN (RN (RN (RL (2,[(2,1,3),(2,1,2)])) (RL (3,[(2,1,3),(3,5,2)]))) (RL (1,[(1,0,1),(2,5,3)]))) (RN (RL (5,[(2,2,3),(3,1,2)])) (RL (5,[(1,2,3),(2,5,0),(0,2,3),(3,7,5)])))))) (RN (RN (RN (RN (RN (RL (5,[(2,2,3),(1,0,2)])) (RL (0,[(3,1,3)]))) (RL (5,[(0,2,3),(3,1,2)]))) (RN (RL (3,[(2,2,3),(1,2,3)])) (RL (2,[(1,0,1),(1,2,3),(2,6,1)])))) (RN (RN (RN (RL (0,[(3,2,3)])) (RL (2,[(1,3,4)]))) (RL (2,[(0,1,2),(1,1,2),(1,0,1),(2,7,4)]))) (RN (RL (0,[(1,1,2),(3,5,3)])) (RL (2,[(0,1,2),(1,5,0),(3,4,6)]))))) (RN (RN (RN (RN (RL (2,[(2,1,3)])) (RL (2,[(2,1,2),(1,5,0)]))) (RL (2,[(2,1,2),(0,1,2),(1,0,1)]))) (RN (RL (2,[(3,1,2),(1,1,4)])) (RL (14,[(2,1,3)])))) (RN (RN (RN (RL (5,[(1,1,2),(3,1,2),(3,6,3)])) (RL (2,[(2,2,4),(3,5,1),(1,0,4),(3,6,7)]))) (RL (31,[]))) (RN (RL (0,[(3,1,2),(1,5,3)])) (RL (2,[(1,3,4),(1,1,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[(1,0,2)])) (RL (5,[(0,1,3),(1,2,3),(2,6,0)]))) (RL (0,[(3,1,2),(3,5,3)]))) (RN (RN (RL (5,[(1,1,2)])) (RL (2,[(2,2,4),(1,5,1)]))) (RL (5,[(1,0,1),(0,5,2)])))) (RN (RN (RN (RL (16,[(0,0,3),(1,0,3)])) (RL (2,[(2,1,2),(1,3,4)]))) (RL (24,[(2,1,2)]))) (RN (RL (0,[(3,1,3),(1,0,1),(1,6,2)])) (RL (0,[(0,2,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (4,[(1,1,2)])) (RL (14,[(2,0,1),(1,5,3)]))) (RL (5,[(3,1,2),(1,2,3),(0,6,0)]))) (RN (RL (5,[(2,1,2),(0,2,3)])) (RL (3,[(1,0,2),(2,5,3)])))) (RN (RN (RN (RL (5,[(0,2,3),(3,0,2)])) (RL (5,[(3,2,3),(3,5,0)]))) (RL (2,[(1,0,1),(1,1,2),(2,6,3)]))) (RN (RL (2,[(1,1,2),(2,1,4),(1,6,0)])) (RL (3,[(0,2,3),(1,2,3),(3,5,6)])))))) (RN (RN (RN (RN (RN (RL (5,[(1,0,2),(2,5,3)])) (RL (5,[(1,2,3),(2,5,1)]))) (RL (5,[(0,1,2),(1,2,3)]))) (RN (RL (5,[(2,2,3),(1,1,2)])) (RL (2,[(1,0,1),(1,2,3)])))) (RN (RN (RN (RL (5,[(3,0,2),(1,5,3)])) (RL (0,[(1,0,1),(3,2,3),(1,6,1)]))) (RL (2,[(0,1,2),(1,0,1),(1,1,2),(3,5,7)]))) (RN (RL (0,[(1,1,2),(2,5,3)])) (RL (0,[(0,2,3),(1,5,1)]))))) (RN (RN (RN (RN (RL (0,[(0,2,3)])) (RL (2,[(2,1,2),(3,1,2),(1,5,6),(3,5,4)]))) (RL (0,[(3,1,2),(1,0,1),(2,6,2)]))) (RN (RL (5,[(3,1,3),(1,1,2)])) (RL (2,[(1,0,1),(2,5,2),(1,6,4),(0,5,2)])))) (RN (RN (RN (RL (0,[(3,1,2),(1,1,2)])) (RL (0,[(3,1,3),(1,0,1),(2,6,2)]))) (RL (0,[(2,2,3),(1,0,2),(3,5,6)]))) (RN (RL (8,[(1,0,1)])) (RL (2,[(2,1,2),(1,0,4),(1,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[(2,2,3)])) (RL (2,[(1,0,4),(2,5,1),(1,1,2),(2,7,4)]))) (RL (3,[(2,2,3),(3,2,3)]))) (RN (RL (2,[(1,0,1),(1,1,4),(0,6,2)])) (RL (2,[(1,0,1),(1,3,4),(2,6,2)])))) (RN (RN (RN (RL (17,[])) (RL (1,[(3,3,4),(1,1,3)]))) (RL (5,[(1,1,2),(2,2,3),(1,6,1)]))) (RN (RL (2,[(1,1,4),(2,5,2),(1,5,0)])) (RL (0,[(0,2,3),(1,2,3),(3,5,6)]))))) (RN (RN (RN (RN (RL (1,[(2,0,4),(1,5,3)])) (RL (0,[(1,0,1),(2,2,3),(1,6,1)]))) (RL (2,[(2,1,4),(2,1,2)]))) (RN (RL (3,[(1,0,2),(1,2,3)])) (RL (2,[(1,0,1),(2,2,4),(1,6,1)])))) (RN (RN (RN (RL (8,[(1,0,4)])) (RL (2,[(1,2,3),(2,5,1)]))) (RL (2,[(1,0,1),(1,1,2),(2,5,2)]))) (RN (RL (2,[(2,1,4),(1,5,0),(1,5,2)])) (RL (2,[(0,1,2),(1,0,4),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,0,4),(1,0,4)])) (RL (2,[(2,1,2),(1,5,4)]))) (RL (0,[(3,1,2),(1,0,1)]))) (RN (RL (2,[(0,1,2),(1,0,4),(1,6,1)])) (RL (2,[(1,0,1),(2,2,3),(3,6,1)])))) (RN (RN (RN (RL (0,[(3,2,3),(1,0,2)])) (RL (2,[(1,3,4),(0,5,2)]))) (RL (2,[(1,0,1),(1,1,2)]))) (RN (RL (2,[(2,1,4),(1,5,0)])) (RL (2,[(3,1,2),(0,1,2)]))))) (RN (RN (RN (RN (RL (15,[])) (RL (2,[(2,1,2),(1,5,0),(3,4,6)]))) (RL (5,[(0,2,3),(3,5,0)]))) (RN (RL (2,[(3,1,2),(1,1,4),(2,6,2)])) (RL (2,[(2,1,2),(0,1,2)])))) (RN (RN (RN (RL (8,[(1,0,1),(1,5,4)])) (RL (0,[(1,1,3),(0,5,2)]))) (RL (2,[(3,1,2),(1,0,1),(2,6,4)]))) (RN (RL (2,[(0,1,2),(2,1,4),(1,6,2)])) (RL (3,[(1,2,3),(0,5,1)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (3,[(1,1,2)])) (RL (2,[(1,0,4),(1,1,2),(2,6,3),(2,6,4)]))) (RL (2,[(1,2,4),(3,5,1)]))) (RN (RN (RL (5,[])) (RL (5,[(3,1,3),(1,1,3)]))) (RL (5,[(1,0,1),(3,5,2)])))) (RN (RN (RN (RL (12,[(1,0,1)])) (RL (2,[(3,1,2),(2,1,2)]))) (RL (2,[(0,1,2),(1,0,1),(1,1,2),(1,5,3)]))) (RN (RL (2,[(2,2,4),(1,1,4)])) (RL (2,[(2,1,2),(0,1,2),(1,6,3)]))))) (RN (RN (RN (RN (RL (1,[(1,0,4)])) (RL (0,[(2,2,3),(1,5,1),(1,6,0)]))) (RL (5,[(3,1,2),(1,2,3),(2,6,0)]))) (RN (RL (16,[(2,0,3),(1,4,2)])) (RL (2,[(1,0,1),(2,5,4),(0,5,2)])))) (RN (RN (RN (RL (5,[(3,2,3),(0,0,2)])) (RL (2,[(1,3,4),(0,5,2),(2,1,6)]))) (RL (2,[(1,0,1),(1,1,2),(0,6,3)]))) (RN (RL (27,[])) (RL (5,[(0,2,3),(1,2,3),(3,5,6),(2,7,0)])))))) (RN (RN (RN (RN (RN (RL (5,[(1,0,3),(3,5,2)])) (RL (0,[(1,0,1),(1,2,3),(2,6,1)]))) (RL (2,[(2,1,4),(1,0,1)]))) (RN (RL (3,[(2,2,3),(1,0,2)])) (RL (33,[])))) (RN (RN (RN (RL (0,[(1,0,2),(1,5,3)])) (RL (0,[(3,2,3),(1,5,1)]))) (RL (2,[(0,1,2),(1,0,1),(1,1,2)]))) (RN (RL (5,[(1,1,3),(2,5,2)])) (RL (2,[(0,1,2),(1,1,2),(3,5,6),(3,5,3)]))))) (RN (RN (RN (RN (RL (1,[(0,0,4)])) (RL (2,[(2,1,2),(3,5,4),(1,5,0)]))) (RL (2,[(3,1,2),(2,1,4),(1,0,4)]))) (RN (RL (5,[(1,1,2),(1,2,3)])) (RL (2,[(1,0,1),(0,5,2)])))) (RN (RN (RN (RL (0,[(1,1,2)])) (RL (2,[(2,2,4),(3,5,1),(1,0,4),(2,7,1)]))) (RL (0,[(1,0,2),(2,2,3),(3,6,1)]))) (RN (RL (2,[(2,1,4),(0,5,2)])) (RL (2,[(1,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (14,[(0,0,3)]))) (RL (0,[(1,0,1),(3,1,2),(3,6,3)]))) (RN (RL (20,[])) (RL (2,[(1,3,4),(0,5,2),(1,0,1),(3,6,7)])))) (RN (RN (RN (RL (16,[(1,0,3)])) (RL (1,[(1,1,3),(2,5,0)]))) (RL (5,[(2,2,3),(0,2,3),(1,5,1)]))) (RN (RL (3,[(2,0,2),(0,2,3)])) (RL (5,[(3,2,3),(0,2,3),(1,6,0)]))))) (RN (RN (RN (RN (RL (2,[(2,1,2),(1,1,3)])) (RL (2,[(2,1,2),(1,5,4),(1,6,0),(3,5,7)]))) (RL (5,[(2,2,3),(3,1,2),(2,1,2)]))) (RN (RL (25,[])) (RL (2,[(1,0,1),(1,2,4),(2,6,1)])))) (RN (RN (RN (RL (18,[])) (RL (2,[(1,2,3)]))) (RL (5,[(1,2,3),(0,5,1)]))) (RN (RL (3,[(1,0,2),(1,5,3)])) (RL (2,[(0,1,2),(1,1,2),(2,6,3)])))))) (RN (RN (RN (RN (RN (RL (2,[(1,1,3),(0,1,2)])) (RL (2,[(1,1,2),(2,5,4)]))) (RL (2,[(0,1,2),(2,1,4),(1,0,4),(1,1,2)]))) (RN (RL (2,[(0,1,2),(1,1,2),(1,0,4),(1,7,1)])) (RL (2,[(1,0,1),(2,2,3),(1,6,1)])))) (RN (RN (RN (RL (5,[(3,0,2),(3,5,3)])) (RL (2,[(1,3,4),(2,5,1)]))) (RL (2,[(0,1,2),(1,0,1),(2,6,4)]))) (RN (RL (2,[(2,1,4)])) (RL (4,[(0,1,2),(1,4,0)]))))) (RN (RN (RN (RN (RL (3,[(3,1,2),(1,5,0)])) (RL (2,[(3,1,2),(2,1,2),(1,6,0)]))) (RL (5,[(0,2,3),(1,5,0)]))) (RN (RL (2,[(3,1,2),(1,0,4),(1,6,1)])) (RL (2,[(1,0,1),(2,5,2),(3,6,4)])))) (RN (RN (RN (RL (0,[(1,1,2),(3,1,2),(3,6,3)])) (RL (0,[(1,1,3)]))) (RL (5,[(3,1,3),(0,2,3)]))) (RN (RL (2,[(1,0,1),(2,1,4),(1,6,2)])) (RL (2,[(1,1,2),(1,3,4),(0,6,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(1,0,1)])) (RL (5,[(1,2,3),(2,5,1),(2,5,0)]))) (RL (5,[(3,1,2),(3,5,3)]))) (RN (RN (RL (0,[(1,1,2),(1,0,2)])) (RL (0,[(3,1,3),(3,5,2),(1,6,0)]))) (RL (5,[(1,0,1),(2,5,2)])))) (RN (RN (RN (RL (2,[(1,1,2),(2,1,3),(1,6,0)])) (RL (2,[(2,1,2),(1,0,4)]))) (RL (24,[(2,1,2),(1,1,2)]))) (RN (RL (2,[(1,0,4),(1,5,1)])) (RL (2,[(2,1,2),(0,1,2),(1,6,0)]))))) (RN (RN (RN (RN (RL (2,[(1,1,2),(1,1,3),(0,6,2)])) (RL (5,[(2,1,2),(2,2,3),(1,6,1)]))) (RL (28,[(1,1,2)]))) (RN (RL (2,[(1,1,4),(1,1,2)])) (RL (0,[(1,0,2),(1,1,3)])))) (RN (RN (RN (RL (5,[(0,2,3),(3,0,2),(1,2,3)])) (RL (3,[(2,1,3),(1,5,2)]))) (RL (2,[(1,1,2),(1,0,1),(2,6,4)]))) (RN (RL (1,[(2,0,3),(1,5,1)])) (RL (2,[(0,1,2),(1,1,2),(3,5,6),(0,6,3)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(3,1,3),(3,5,2)]))) (RL (5,[(0,2,3),(2,5,1)]))) (RN (RL (3,[(2,2,3)])) (RL (2,[(1,0,1),(1,2,3),(0,6,1)])))) (RN (RN (RN (RL (2,[(1,0,1),(2,1,3),(1,6,2)])) (RL (2,[(3,1,2),(1,0,4)]))) (RL (2,[(0,1,2),(1,0,1),(1,1,2),(2,7,3)]))) (RN (RL (2,[(1,1,4),(3,5,2)])) (RL (2,[(0,1,2),(1,5,0)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(3,2,3),(2,2,3),(3,6,1)]))) (RL (2,[(2,1,4),(1,0,4),(2,6,1)]))) (RN (RL (2,[(2,1,2),(1,0,4),(1,6,1)])) (RL (2,[(1,0,1),(2,5,2)])))) (RN (RN (RN (RL (5,[(2,1,2),(3,1,2),(3,6,3)])) (RL (2,[(1,0,4),(2,2,4),(3,6,1)]))) (RL (2,[(2,1,2),(1,0,1),(3,5,6)]))) (RN (RL (0,[(1,0,1),(3,1,2),(0,6,3)])) (RL (2,[(3,1,2),(1,1,2),(2,6,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(1,0,1),(1,1,3),(0,6,2)])) (RL (14,[(1,0,1),(2,5,3)]))) (RL (2,[(1,0,4),(2,1,4),(3,6,2)]))) (RN (RL (3,[(1,0,2),(0,2,3)])) (RL (2,[(1,0,1),(2,5,3)])))) (RN (RN (RN (RL (5,[(3,0,2),(1,2,3)])) (RL (1,[(3,3,4)]))) (RL (29,[(3,1,2)]))) (RN (RL (2,[(1,1,4),(0,5,2)])) (RL (2,[(0,1,2),(3,5,3)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (4,[(2,1,2),(1,4,0)]))) (RL (3,[(2,2,3),(2,0,2)]))) (RN (RL (5,[(0,2,3),(1,2,3)])) (RL (0,[(1,0,2),(3,1,3),(3,6,2)])))) (RN (RN (RN (RL (1,[(3,0,4)])) (RL (2,[(2,2,3),(3,5,1)]))) (RL (2,[(1,0,1),(2,1,2),(1,6,4)]))) (RN (RL (3,[(3,2,3),(1,0,2)])) (RL (8,[(3,3,4)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (5,[(2,1,2),(3,1,3),(3,6,2)]))) (RL (28,[]))) (RN (RL (22,[(1,0,1)])) (RL (2,[(2,2,3),(1,0,1)])))) (RN (RN (RN (RL (2,[(2,1,2),(2,1,3),(3,6,2)])) (RL (2,[(1,3,4),(0,5,2),(1,1,6)]))) (RL (2,[(3,1,2),(1,0,1),(1,1,2)]))) (RN (RL (5,[(1,1,3),(3,5,2)])) (RL (35,[]))))) (RN (RN (RN (RN (RL (5,[(3,0,2),(2,5,3)])) (RL (5,[(2,2,3),(3,2,3),(1,5,6)]))) (RL (2,[(0,1,2),(1,5,3),(1,0,1),(3,5,7),(1,8,4)]))) (RN (RL (0,[(1,1,2),(3,1,3),(3,6,2)])) (RL (2,[(0,1,2),(2,1,2),(1,6,4)])))) (RN (RN (RN (RL (2,[(2,1,4),(3,5,2),(1,0,4),(1,7,1)])) (RL (0,[(1,1,3),(2,5,2)]))) (RL (2,[(3,1,2),(1,0,1),(2,6,2)]))) (RN (RL (5,[(3,1,2),(2,1,2),(1,2,3)])) (RL (0,[(1,0,1),(1,2,3)])))))))))))
def stop_t : Tabs := (650,153,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (8,0)) (RL (16,37))) (RL (10,0))) (RN (RL (9,11)) (RL (4,52)))) (RN (RN (RN (RL (40,32)) (RL (35,58))) (RL (35,39))) (RN (RL (51,50)) (RL (22,39))))) (RN (RN (RN (RN (RL (6,2)) (RL (24,0))) (RL (18,0))) (RN (RL (35,43)) (RL (33,7)))) (RN (RN (RN (RL (9,5)) (RL (56,43))) (RL (51,59))) (RN (RL (6,39)) (RL (1,52)))))) (RN (RN (RN (RN (RN (RL (4,36)) (RL (18,34))) (RL (20,53))) (RN (RL (17,21)) (RL (40,36)))) (RN (RN (RN (RL (35,50)) (RL (48,57))) (RL (9,57))) (RN (RL (51,43)) (RL (49,3))))) (RN (RN (RN (RN (RL (1,5)) (RL (28,5))) (RL (24,41))) (RN (RL (4,38)) (RL (8,3)))) (RN (RN (RL (18,3)) (RL (28,13))) (RN (RL (18,19)) (RL (10,34))))))) (RN (RN (RN (RN (RN (RN (RL (40,42)) (RL (17,3))) (RL (16,2))) (RN (RL (18,50)) (RL (9,3)))) (RN (RN (RN (RL (17,5)) (RL (48,42))) (RL (4,44))) (RN (RL (33,5)) (RL (33,19))))) (RN (RN (RN (RN (RL (33,37)) (RL (25,27))) (RL (8,34))) (RN (RL (35,34)) (RL (51,42)))) (RN (RN (RL (40,41)) (RL (26,3))) (RN (RL (4,7)) (RL (6,0)))))) (RN (RN (RN (RN (RN (RL (9,41)) (RL (22,7))) (RL (33,57))) (RN (RL (20,37)) (RL (6,37)))) (RN (RN (RN (RL (4,2)) (RL (51,11))) (RL (40,11))) (RN (RL (10,3)) (RL (56,57))))) (RN (RN (RN (RN (RL (18,2)) (RL (33,36))) (RL (17,57))) (RN (RL (6,7)) (RL (20,21)))) (RN (RN (RL (1,0)) (RL (35,37))) (RN (RL (26,27)) (RL (14,7)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,3)) (RL (16,39))) (RL (12,5))) (RN (RL (17,19)) (RL (8,32)))) (RN (RN (RN (RL (10,42)) (RL (48,34))) (RL (1,11))) (RN (RL (25,57)) (RL (24,11))))) (RN (RN (RN (RN (RL (33,41)) (RL (24,3))) (RL (8,11))) (RN (RL (6,38)) (RL (51,19)))) (RN (RN (RL (49,57)) (RL (9,32))) (RN (RL (33,34)) (RL (1,57)))))) (RN (RN (RN (RN (RN (RL (48,32)) (RL (20,50))) (RL (16,32))) (RN (RL (8,41)) (RL (6,15)))) (RN (RN (RN (RL (49,41)) (RL (49,19))) (RL (20,52))) (RN (RL (26,11)) (RL (49,43))))) (RN (RN (RN (RN (RL (10,2)) (RL (33,21))) (RL (4,39))) (RN (RL (1,41)) (RL (16,50)))) (RN (RN (RL (10,11)) (RL (33,50))) (RN (RL (1,19)) (RL (12,42))))))) (RN (RN (RN (RN (RN (RN (RL (16,0)) (RL (18,11))) (RL (16,34))) (RN (RL (48,50)) (RL (33,43)))) (RN (RN (RN (RL (33,32)) (RL (48,52))) (RL (8,2))) (RN (RL (33,3)) (RL (48,41))))) (RN (RN (RN (RN (RL (9,13)) (RL (26,42))) (RL (16,3))) (RN (RL (20,5)) (RL (4,34)))) (RN (RN (RL (40,44)) (RL (26,19))) (RN (RL (8,42)) (RL (6,36)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (22,53))) (RL (35,42))) (RN (RL (56,41)) (RL (20,39)))) (RN (RN (RN (RL (1,32)) (RL (51,58))) (RL (8,43))) (RN (RL (12,44)) (RL (1,42))))) (RN (RN (RN (RN (RL (35,3)) (RL (35,19))) (RL (25,41))) (RN (RL (12,13)) (RL (22,37)))) (RN (RN (RL (4,37)) (RL (51,3))) (RN (RL (4,13)) (RL (16,19))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0 : List StP := [([w52,w65,w70,w81,w104],[11,58,10,3,5,66,13,18,8,2,474,473,280,317]),([w21,w44,w49,w70,w78,w98],[13,1,8,4,24,10,5,2,82,52,75,45,39,129,32,25,221]),([w21,w44,w52,w70,w79,w91],[32,13,1,4,8,17,2,45,46,120,62,58,68,38,39,19,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w44,w65,w70,w78,w98,w107],[2,13,17,4,8,1,24,10,7,52,5,23,73,39,25,224]),([w21,w49,w70,w78,w98,w107],[13,1,8,10,4,24,7,2,82,5,105,52,58,39,25]),([w28,w44,w49,w70,w78,w98],[2,13,1,45,10,8,4,24,104,5,7,75,130,78,25,221]),([w21,w44,w52,w70,w78,w98],[13,1,8,39,4,2,3,52,45,10,5,75,24,25]),([w21,w44,w52,w70,w78,w91],[32,13,1,4,24,8,2,45,5,82,62,75,68,38,39,25,19,22]),([0x3311331133223322,w44,w52,w70,w78,w91],[45,2,32,13,4,65,24,8,5,82,62,46,85,38,39,25,19,118]),([w21,w41,w52,w70,w79,w91],[2,13,1,4,3,8,17,60,109,62,58,108,68,59,39,19,117]),([w21,w44,w52,w70,w77,w91],[32,13,17,4,24,8,1,5,2,62,68,45,38,39,101,19,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([0x3311330033333322,w49,w52,w70,w81,w104],[13,11,2,65,100,66,5,109,8,1,60,20,46,201,317,489]),([w11,w44,w60,w70,w78,w107],[2,13,7,38,24,1,8,4,33,90,10,52,5,23,88,12]),([w11,w28,w49,w70,w78,w107],[13,33,24,16,7,8,2,45,12,74,10,59,5,51,88]),([w21,w44,w70,w78,w98,w104],[13,1,4,39,8,2,3,76,10,44,138,59,52,25,121,32]),([w21,w44,w52,w70,w78,w101],[32,13,2,45,60,38,33,12,24,5,8,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w40,w52,w60,w70,w81,w104],[20,2,8,55,5,18,13,1,23,10,100,316,317]),([w21,w44,w70,w78,w98,w107],[13,1,8,4,24,17,7,45,25,10,224]),([w44,w52,0xf4f4f4f4f8f8f8f8,w78,w91],[108,32,8,1,4,7,33,26,24,6,69,34,17,134,38,633,164,634]),([w44,w52,w60,w70,w84,w101],[32,2,13,17,24,8,4,7,60,5,78,38,23,22,118,99,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w21,w44,w52,w70,w78,w97],[39,13,1,24,4,8,2,45,10,5,82,62,75,68,25,19]),([w21,w44,w52,w70,w78,w92],[32,13,1,8,4,2,3,45,5,58,75,68,38,39,25,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BL stop_G5x3))) (BL [])) (BL [])) (BL stop_G5x4))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x2_ok) (LL stop_B stop_W stop_I4 stop_G5x3_ok))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x4_ok))
noncomputable def stop_G6x0 : List StP := [([w49,w60,w70,w78,w103,w107],[2,13,9,10,24,5,30,7,16,41,15,51,20,38,25,1,308,165,309]),([w9,w44,w60,w70,w78,w91,w107],[2,13,4,7,1,8,16,33,38,24,32,5,23,88,12,77,381]),([w49,w52,w60,w70,w81,w104],[11,2,10,5,9,3,13,46,14,474,486,488,316,487,338,0]),([w44,w60,w70,w78,w98,w107],[9,14,15,12,2,16,39,7,10,17,3,113,77,221,495,165,0]),([w44,w49,w60,w70,w78,w98,w107],[2,8,1,4,13,10,24,17,11,23,84,73,25,221,220,224,0]),([w11,w49,w60,w70,w78,w107],[33,11,9,1,30,7,16,24,2,10,38,12,90,313,499,222,0]),([w44,w52,w60,w70,w78,w98,w104],[2,8,1,4,3,13,10,6,17,39,11,21,29,7,5,23,25,494,160,161]),([w41,w52,w60,w70,w79,w98,w104],[2,13,1,3,28,10,4,6,17,21,5,91,55,46,39,23,65,8]),([w44,w52,w65,w70,w78,w91,w107],[2,13,17,6,8,10,4,24,52,1,87,23,67,25,19,22,178,0]),([w21,w44,w49,w52,w70,w78,w91],[13,1,4,24,11,2,45,10,8,82,62,59,75,68,25,19,22,185,637,0]),([w13,w44,w52,w60,w70,w78,w91],[7,38,33,8,4,16,24,2,13,6,12,88,77,23,1,381]),([w13,w28,w52,w70,w101,w104],[33,53,74,8,1,60,20,11,6,16,2,3,22,7,12,669,445,165,668,670,671]),([w47,w52,w60,w70,w102,w104],[5,3,2,8,46,13,20,22,1,53,43,9,14,42,10,11,17,698,279,697]),([w0,w21,w44,w52,w70,w78,w91],[8,1,4,13,3,2,32,45,52,24,5,62,58,75,68,38,39,25,19,22,732,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w9,w28,w49,w70,w78,w91,w107],[13,4,33,16,1,8,7,2,24,59,5,51,88,12,74,68,381]),([w28,w49,w70,w78,w98,w107],[8,1,4,16,10,11,2,7,3,12,60,76,5,20,104,221,497,165,220,0]),([w28,w49,w52,w70,w78,w98,w104],[2,13,1,10,3,8,11,45,76,4,21,7,59,25,68,227,161,498,500]),([w21,w49,w52,w70,w78,w91,w107],[13,1,4,8,10,2,24,52,7,87,82,62,5,58,105,115,59,25,19,22,68,45,0]),([w28,w44,w52,w70,w78,w91],[110,3,8,1,4,12,7,78,17,24,6,2,88,104,19,22,165,642,615,381,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w40,w52,w60,w70,w78,w104],[2,12,5,9,10,18,20,15,3,48,313,315,314,299,280,165,0]),([w47,w52,w60,w70,w103,w104],[3,8,5,46,13,2,1,10,72,14,41,9,42,17,11,338,346,347,348]),([w0,w52,w60,w70,w82,w101],[3,8,1,2,32,5,22,16,27,13,28,9,151,42,14,17,31,7,57,280,422,399,421]),([w0,w9,w39,w60,w70,w104],[3,8,2,20,5,18,64,1,13,28,9,14,17,30,102,90,72,43,32,280,459,458,451,409]),([w52,w65,w70,w78,w98,w104,w107],[3,8,1,10,2,13,52,4,6,58,94,29,23,25,105,5,470,166,161]),([w13,w49,w60,w70,w78,w98,w107],[33,8,4,7,16,13,2,24,1,56,10,5,51,20,77,23,73,60,12,83,165]),([w44,w60,w70,w78,w98,w104],[17,9,12,2,6,21,39,10,3,54,77,224,495,308,176,0]),([w44,w52,w60,0xddddddddeeeeeeee,w70,w78,w91],[32,8,1,4,24,2,42,13,14,15,124,5,125,133,57,38,39,9,25,19,22,0]),([w21,w44,w52,w60,w70,w78,w91],[32,8,1,4,24,13,17,6,5,2,42,45,103,78,38,39,23,123,84,65,67,73,25,19,22,615]),([w44,w52,w60,w70,w78,w101],[9,12,15,2,7,38,42,57,22,3,6,634,165,640,280,0]),([w39,w52,w60,w70,w79,w104],[2,13,10,46,36,4,20,28,18,9,5,15,6,43,41,55,704,452,705,457,703]),([w0,w21,w41,w52,w70,w78,w91],[2,13,1,4,3,8,60,52,45,38,59,117,62,58,68,32,39,25,19,22,0]),([w39,w47,w52,w60,w70,w104],[2,13,46,3,28,18,1,10,20,14,17,9,72,31,41,43,781,280,705,451,348]),([0x55ff550055555500,w47,w52,w60,w70,w104],[2,13,46,3,28,18,1,20,10,107,14,17,41,9,22,787,451,705,700,786,697])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w9,w49,w60,w70,w101,w107],[33,8,1,24,7,16,11,53,5,30,9,14,31,38,381,280,437]),([w11,w28,w52,w70,w78,w104,w107],[13,33,4,1,8,16,21,6,17,27,10,7,74,12,51,45,447,0]),([w21,w44,w52,w70,w78,w91],[32,8,1,4,12,3,45,34,24,26,17,6,52,69,37,60,110,38,5,636,615,637,0]),([w44,w52,w60,w70,w78,w84,w91],[32,2,13,4,24,17,7,8,6,60,46,5,78,38,39,23,99,67,25,19,1,615,0]),([0x0055005500aa00aa,w44,w52,w60,w70,w78,w91],[32,33,8,4,24,1,13,6,2,7,5,17,60,83,78,38,39,23,67,12,19,22]),([w28,w44,w49,w52,w70,w78,w91],[2,13,1,4,45,24,10,8,11,5,87,75,78,25,381,185,643,0]),([w41,w44,w52,w60,w70,w79,w91],[2,13,1,4,32,46,3,28,17,6,8,5,55,38,39,23,65,67,19,22,195,0]),([w52,w60,w70,w79,w100,w104],[2,13,18,5,20,4,22,3,28,27,9,15,6,43,32,53,1,262,709,710,646])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w49,w60,w70,w78,w93,w107],[1,9,7,33,16,11,24,5,30,2,12,14,15,38,381,215,380,382]),([w9,w39,w60,w70,w104,w107],[33,8,90,1,28,20,64,16,17,3,2,43,13,9,102,72,14,5,165,450,452,327,453]),([w44,w52,w60,w70,w78,w98],[5,8,1,3,7,12,4,2,17,42,6,24,23,165,164,495,293,0]),([w13,w28,w52,w70,w78,w98,w104],[33,8,60,16,13,1,114,4,2,21,6,10,93,7,74,12,126,165]),([w21,w44,w52,w70,w78,w91,w104],[13,4,1,3,2,8,6,17,10,32,11,58,59,52,45,25,19,22,637,154,0]),([w13,w39,w52,w60,w70,w104],[10,33,8,7,1,64,20,3,56,6,13,16,28,2,9,41,14,102,30,679,677,681,678,288,352,680]),([w47,w52,w60,w70,w101,w104,w107],[3,8,1,2,13,7,17,22,20,10,72,23,25,11,5,399,682,202]),([w44,w52,w60,w70,w77,w91],[5,32,2,8,1,4,16,37,3,26,38,17,6,69,28,18,35,34,23,185,719,215,720,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w52,w60,w70,w82,w103,w104],[3,28,27,17,9,10,16,66,2,14,55,13,31,41,46,279,281,278,280,273,282]),([w49,w65,w70,w78,w98,w107],[11,10,42,15,1,8,2,18,12,3,7,58,112,24,224,477,308,475,0]),([w11,w52,w59,w70,w78,w104,w107],[13,4,1,2,21,16,8,7,27,33,6,17,10,48,95,12,51,5,313,445]),([w41,w52,w60,w70,w80,w98,w104],[2,13,1,3,28,10,6,17,46,21,5,29,23,65,8,538,279]),([w44,w52,w59,w70,w78,w91],[86,8,1,3,4,7,32,12,34,17,38,16,39,95,165,615,381,641,0]),([w21,w44,w70,w78,w91,w104],[6,12,3,11,1,4,32,74,24,17,37,34,128,26,31,69,648,636,615]),([w41,w52,w60,w70,w79,w102,w104],[2,13,22,4,3,28,6,55,46,8,20,5,32,23,147,73,1,96,261,700,279,452]),([w47,w52,w53,w60,w70,w101,w104],[3,8,2,1,18,13,7,6,116,22,10,107,21,20,23,25,56,587])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w38,w52,w65,w70,w78,w104],[13,1,9,2,6,10,44,58,15,25,475,308,472,0]),([w34,w49,w70,w78,w98,w107],[13,1,9,33,10,3,52,5,42,51,20,39,25,221,308,480,481]),([w44,w49,w60,w70,w78,w98],[11,10,2,42,17,24,12,18,9,3,39,112,77,32,224,495,308,488,0]),([w49,w59,w70,w78,w98,w107],[81,1,41,8,2,24,3,7,52,20,39,45,25,313,496,165]),([w52,w65,w70,w79,w91,w104],[2,13,18,4,66,1,5,58,36,11,26,37,35,92,15,6,262,600]),([w44,w52,w65,w70,w78,w91],[5,103,2,8,1,4,24,18,26,12,3,6,136,9,15,37,35,34,17,302,616,215,615,0]),([w34,w44,w52,w70,w78,w91],[5,2,24,13,1,4,9,7,69,3,35,26,15,12,37,17,6,38,34,615,621,215,302,0]),([w21,w44,w52,w70,w78,w91,w107],[13,1,4,8,17,6,24,87,58,10,25,19,22,178,0]),([w44,w52,w60,w70,w79,w91],[46,2,13,4,32,42,1,9,6,36,37,26,79,69,17,262,185,707,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w9,w39,w52,w60,w70,w104,w105],[33,8,3,13,16,1,17,64,2,20,30,101,23,51,280,327,273,409]),([w52,w60,w70,w79,w96,w104],[36,11,21,10,66,4,2,5,9,13,18,14,15,70,524,523,176,487]),([0x4444444488888888,w44,w52,w70,w78,w91],[12,4,1,8,3,7,38,34,86,69,37,26,6,45,17,634,635,164,0]),([w21,w41,w44,w52,w70,w78,w91],[13,4,1,2,3,8,6,17,28,32,7,45,24,52,59,38,39,19,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([0x00330022ffffaaaa,w52,w60,w70,w78,w104],[2,13,86,41,18,4,43,3,44,1,9,12,11,15,10,6,54,293,549,550]),([w52,w60,w70,w80,w95,w104],[36,11,21,10,66,2,9,6,5,13,18,14,46,279,591,176,592,487])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w49,w60,w70,w78,w94,w107],[9,14,16,15,11,10,5,12,7,30,57,221,223,219,215,222]),([w44,w52,w60,w70,w78,w97],[5,39,2,8,1,4,80,24,12,3,10,37,17,6,77,34,42,23,178,630,494,302,0]),([w44,w52,w60,w70,w78,w92],[85,12,2,42,9,1,4,32,3,26,6,69,17,262,185,730,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BL [])) (BL stop_G6x8)) (BL stop_G6x9))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LL stop_B stop_W stop_I5 stop_G6x9_ok))
noncomputable def stop_G7x0 : List StP := [([w52,w60,w70,w78,w98,w104,w106],[12,40,7,4,8,135,1,3,6,10,11,47,163,241,177,227,215,239,240]),([w22,w52,w60,w70,w78,w98,w104,w107],[8,1,10,3,13,16,4,7,6,21,40,2,153,43,29,23,65,67,25,51,5,247,252,215,161]),([w52,w60,w70,w82,w86,w91,w104],[8,3,27,17,6,2,55,13,10,16,9,14,28,31,41,15,231,263,276,274,275,215,277,0]),([w9,w52,w60,w70,w103,w104],[2,8,5,16,48,3,1,11,10,27,64,23,14,17,261,284,163,283,288,280,165,0]),([w11,w52,w60,w70,w86,w104],[35,36,8,33,10,48,15,7,11,1,27,23,17,261,292,163,291,293,165]),([w41,w52,w60,w70,w78,w93,w104],[3,28,1,6,48,2,13,7,30,71,9,17,15,16,21,5,38,14,308,388,384,385,374,389,379,215]),([w52,w60,w70,w78,w82,w93,w104],[2,13,29,16,3,28,27,1,4,17,6,9,15,261,394,393,395,215,385,384,0]),([w9,w41,w52,w60,w70,w78,w93,w104],[33,8,4,7,1,13,16,2,3,28,30,17,6,29,71,27,5,64,54,38,23,165,327]),([w8,w52,w60,w70,w101,w104],[11,3,27,1,47,22,5,9,2,53,7,20,16,25,338,400,182,396,401,261]),([w52,w60,w70,w78,w98,w104,w105],[8,3,21,93,1,33,11,10,16,4,6,9,14,30,15,231,405,215,406,161,390,226,240]),([w9,w52,w60,w70,w78,w98,w104,w107],[33,8,7,13,1,3,4,2,16,6,40,17,21,10,116,27,54,23,12,51,5,431,393,215,428,163,165]),([w9,w49,w52,w60,w70,w101,w104],[11,2,1,5,18,22,48,3,9,12,14,53,27,7,30,64,280,302,438,402,158,439,440,433,441,0]),([w11,w49,w52,w60,w70,w78,w104],[11,33,35,30,4,15,5,1,9,10,21,7,48,14,12,98,308,293,501,163,502,261,0]),([w52,w60,w70,w78,w89,w98,w104,w107],[8,4,3,14,12,41,7,33,21,6,15,20,9,84,2,51,1,5,313,161,507]),([w52,w53,w60,w70,w78,w98,w104],[3,8,1,18,2,10,12,7,4,21,6,9,15,11,14,583,327,171,368,582,161,167]),([w4,w52,w60,w70,0xff00ff0000005500,w98,w104],[2,13,10,5,18,21,44,3,6,28,14,9,4,40,20,293,597,598,596,163,299,575]),([0x00ff00aa00ff0000,w52,w60,w70,w78,w104],[61,34,37,35,3,9,7,31,4,1,15,10,5,14,261,627,531,628,629,296,610]),([w13,w49,w52,w60,w70,w78,w91,w107],[33,8,4,1,7,24,13,16,6,2,5,20,51,87,30,23,56,60,12,381,382,0]),([w44,w52,w60,w70,w78,w91,w104],[17,6,9,2,12,26,3,15,19,178,494,638,302,195,155,0]),([w12,w52,w60,w70,w101,w104,w107],[36,11,1,9,20,6,22,2,43,53,16,18,338,325,683,684,158,305,0]),([w41,w52,w60,w70,w79,w91,w104],[3,28,6,17,66,92,46,9,36,37,26,2,14,15,5,263,699,538,195,199,198,261,305,423,0]),([w41,w44,w52,w60,w70,w78,w91],[3,28,17,4,50,9,32,16,14,6,34,24,39,19,22,165,731,178,302,0]),([w47,w52,w60,w70,w101,w104],[3,8,1,5,2,7,22,20,12,107,17,10,23,11,785,202,399,458,682,348,305,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w9,w52,w59,w70,w78,w91,w104,w107],[8,4,33,7,1,13,16,27,2,6,20,3,40,48,95,12,51,5,381,443,444,164,445]),([w0,w9,w52,w60,w70,w101,w104],[2,13,1,5,18,22,27,3,12,17,7,38,23,11,280,456,202,302,441,440,167,439,384,458,0]),([w52,w59,w70,w78,w98,w104,w107],[8,1,3,7,4,2,12,40,21,20,44,95,16,5,165,176,509,227,446,510,201,0]),([w28,w52,w70,w78,w98,w104],[7,12,45,3,2,1,10,8,76,4,59,163,511,177,176,446,165,0]),([w0,w41,w52,w60,w70,w78,w98,w104],[3,8,2,1,13,10,28,4,6,17,29,7,21,5,23,393,492,490,171,176,0]),([w52,w54,w60,w70,w78,w98,w104],[7,12,42,8,2,1,10,6,40,4,84,11,163,565,227,566,171,167]),([w52,w60,w70,w80,w98,w104],[9,42,21,3,1,44,2,10,46,11,55,36,557,594,299,293,176,0]),([w28,w49,w52,w70,w78,w91,w104],[12,6,10,74,3,45,8,1,20,11,7,76,19,22,182,649,645,500,188,498,177,0]),([w52,w60,w70,w79,w102,w104],[9,42,20,3,66,2,22,4,46,11,36,15,1,6,201,702,262,646,700,0]),([w52,w60,w70,w79,w101,w104],[8,20,5,2,36,30,22,4,11,7,23,1,6,261,712,202,711,302,396,646,0]),([w0,w52,w60,w70,w78,w102,w104],[12,2,18,5,22,4,20,9,3,27,15,6,30,7,43,32,53,1,262,702,646,234,713,701,700,522]),([w12,w52,w53,w60,w70,w101,w104],[36,11,1,9,49,6,18,7,3,20,2,22,53,16,14,25,338,784,684,743,396,261,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w52,w60,w62,w70,w78,w98,w104],[12,3,8,41,6,21,1,7,2,81,31,163,171,246,177,215,226,245]),([w22,w41,w52,w60,w70,w78,w98,w104],[8,1,16,3,10,13,28,4,7,6,17,29,44,2,21,5,76,47,113,23,65,67,227,253,161]),([w52,w60,w70,w78,w82,w98,w104],[8,3,40,17,6,2,29,13,16,9,28,31,14,15,231,171,418,393,419,226,417,215,161,0]),([w9,w41,w52,w60,w70,w78,w98,w104],[33,8,7,1,3,13,28,4,2,16,6,17,54,29,10,40,5,132,30,77,23,327,432,165]),([w9,w39,w52,w60,w70,w104],[33,8,5,16,3,10,64,2,13,1,28,17,23,465,441,464,338,463,170,280,165,0]),([w49,w52,w60,w70,w78,w98,w104,w107],[2,13,1,10,3,8,11,4,6,21,7,29,23,25,5,227,192,329,176,171,166,0]),([w43,w52,w60,w70,w78,w98,w104],[3,28,10,6,7,2,13,17,18,44,29,9,15,54,41,98,308,581,365,176,160,161]),([w52,w65,w70,w78,w91,w104,w107],[12,4,1,26,2,8,52,94,31,19,5,191,606,612,470,613,207,0]),([w44,w52,w60,w70,w78,w91,w107],[8,1,4,3,50,12,16,34,24,17,32,23,165,185,638,381,639,0]),([w44,w49,w52,w60,w70,w78,w91,w107],[2,8,1,4,13,10,6,17,11,24,87,23,84,25,185,381,178,494,0]),([w44,w60,w70,w78,w91,w104],[47,32,26,6,15,3,17,9,12,19,178,638,302,494,0]),([w28,w52,w70,w78,w101,w104,w107],[8,3,16,2,43,53,4,12,7,6,27,22,11,24,59,1,45,381,667,658,646,665,0]),([w47,w52,w60,w70,w78,w91,w104,w107],[3,8,1,4,2,13,7,20,17,6,10,72,21,23,67,25,19,11,5,194,323,228,689,202,0]),([w0,w52,w60,w70,w79,w102,w104],[13,2,15,20,27,9,18,5,55,46,32,1,708,262,702,325,700,0]),([w0,w52,w60,w70,w79,w101,w104],[2,13,18,5,4,20,22,3,27,12,6,30,7,32,23,262,712,202,646,299,711,458,0]),([0x00ff000000ff00aa,w52,w60,w70,w78,w104],[48,33,5,29,4,12,35,7,3,2,1,9,13,22,10,14,727,700,377,713,726,728,308,209]),([w0,w41,w44,w52,w60,w70,w78,w91],[3,8,1,4,2,13,17,6,28,38,39,23,381,302,729,195,248,0]),([w0,w52,w53,w60,w70,w78,w91,w104],[3,8,1,4,2,13,10,18,6,20,7,21,23,67,25,19,56,22,194,261,322,231,192]),([w47,w52,w53,w60,w70,w78,w91,w104],[3,8,1,4,18,2,13,7,20,10,6,23,56,46,231,261,697,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w49,w52,w60,w70,w78,w103,w104],[11,3,9,10,5,48,6,30,18,15,2,21,7,31,41,25,1,308,311,318,163,310,303,261,280,319,165,0]),([w0,w12,w52,w60,w70,w86,w91,w104],[3,8,4,11,2,10,1,27,18,13,55,46,72,100,71,5,20,40,38,23,65,67,19,83,140,325,322,334,231,335]),([w0,w52,w60,w70,w78,w103,w104],[12,2,4,10,9,18,27,5,21,41,15,30,7,20,38,1,325,262,337,310,336,261,170,338]),([w52,w60,w70,w78,w85,w103,w104],[3,11,27,9,5,2,4,30,15,10,31,42,1,308,261,358,297,303,357,165,310,336,300]),([w2,w52,w60,w70,w78,w103,w104],[12,2,21,5,48,35,9,4,3,15,11,10,20,17,6,262,261,359,170,310,336,294]),([w52,w60,w70,w78,w93,w104,w107],[8,1,3,7,4,27,2,16,21,6,71,9,14,12,11,30,15,5,381,383,163,374,327,215,308,0]),([w52,w60,w70,w78,w93,w104,w105],[2,13,21,48,16,9,1,4,3,71,33,6,11,15,261,391,327,392,215,385,379]),([w9,w52,w60,w70,w78,w93,w104,w107],[33,8,4,7,13,1,16,2,27,17,6,21,71,3,149,40,30,23,12,51,5,165,393,215,374,163]),([w49,w60,w70,w78,w98,w104,w107],[11,3,1,9,6,10,44,29,2,40,21,15,20,7,14,25,5,308,176,493,192,0]),([w0,w41,w60,w70,w78,w98,w104],[3,28,1,6,2,13,54,40,21,9,15,10,44,31,7,5,14,308,176,530,492,0]),([w0,w11,w52,w60,w70,w78,w104],[2,13,35,1,27,5,3,4,9,17,30,7,21,15,10,6,38,14,12,11,293,301,532,261,308,502,515,384]),([w0,w12,w52,w60,w70,w78,w98,w104],[3,8,2,1,11,4,40,6,21,13,36,18,29,7,10,5,20,77,23,25,83,327,261,533,325]),([w42,w52,w60,w70,w78,w98,w104],[7,12,42,9,2,3,1,4,10,14,44,163,563,176,564,240,172]),([w28,w49,w52,w70,w78,w91,w107],[8,1,3,16,4,7,24,10,11,12,2,5,59,60,45,381,185,645,500,0]),([w49,w52,w60,w70,w78,w101,w107],[8,16,4,3,18,7,5,24,9,15,20,51,22,53,12,1,381,302,647,186,0]),([w0,w52,w60,w70,w78,w101,w107],[3,8,12,22,4,2,5,18,7,20,16,27,43,9,53,15,24,32,646,655,165,280,329,490]),([w13,w52,w60,w70,w101,w104,w107],[8,2,16,27,22,1,3,11,6,7,43,24,30,23,18,381,686,191,646,201,0]),([w0,w41,w52,w60,w70,w78,w101],[2,13,18,5,22,4,3,28,7,32,16,38,9,6,15,20,57,53,1,262,734,302,490,0]),([w0,w52,w60,w70,w78,w100,w104],[12,2,18,22,5,4,20,3,28,27,9,15,6,31,16,43,32,53,1,262,740,646,234,522,738,739,0]),([w0,w39,w52,w60,w70,w78,w104],[3,28,10,2,13,18,5,20,9,7,21,4,15,43,41,338,262,742,741,676,167,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w52,w60,w66,w70,w79,w91,w104],[9,15,42,43,14,79,127,11,26,91,3,19,6,201,164,199,200]),([w1,w41,w52,w60,w70,w78,w91],[28,4,50,3,17,32,61,37,2,6,42,14,15,20,22,165,204,206,205]),([w22,w52,w60,w70,w79,w91,w104],[13,46,3,1,4,55,42,26,37,79,92,36,6,2,43,23,11,262,198,260,261,231,199,195,263]),([w52,w60,w70,w78,w85,w98,w104],[3,10,11,40,6,2,9,14,5,29,15,35,31,25,7,171,297,295,167,294,165,160,161]),([w2,w52,w60,w70,w78,w98,w104],[2,13,54,10,4,3,9,93,5,17,35,15,7,30,41,25,83,176,301,298,172,300,160,161,299,165]),([w12,w52,w60,w70,w86,w91,w104,w107],[2,11,4,8,1,6,27,10,3,46,72,100,16,20,40,55,23,65,67,19,18,325,305,263,324,158]),([w52,w60,w70,w78,w103,w104,w107],[8,3,10,7,4,27,2,16,6,21,9,15,11,20,30,41,25,1,5,165,326,327,325,310,163,261,0]),([w47,w52,w60,w70,w86,w91,w104],[36,8,5,79,2,4,37,26,152,1,9,42,41,20,14,15,11,17,6,261,344,215,263,334,345,0]),([w52,w65,w70,w78,w98,w104],[12,5,1,10,52,3,2,8,94,44,31,4,11,6,163,468,177,469,215,171,0]),([w41,w60,w70,w78,w98,w104,w107],[3,28,6,1,9,2,40,21,13,15,44,29,10,14,39,308,176,505,329]),([w11,w52,w60,w70,w78,w104,w107],[33,8,4,1,11,27,7,21,16,2,6,17,3,15,9,14,12,513,327,293,308,165,502,163,384,0]),([w12,w52,w60,w70,w78,w98,w104,w107],[2,13,4,1,40,6,36,11,8,21,7,16,20,29,23,84,73,25,18,325,301,171,516,163]),([w52,w60,w70,w79,w98,w104],[8,5,3,21,141,1,2,10,46,9,14,15,42,13,55,231,521,221,164,261,0]),([w0,w52,w60,w70,w77,w98,w104],[3,8,2,1,5,13,10,4,40,35,21,9,14,15,28,16,39,176,526,338,301,163,525,299,215]),([w11,w41,w52,w60,w70,w78,w98,w104],[33,8,7,1,3,13,28,17,54,2,10,16,21,30,23,308,293,389,342]),([w50,w52,w60,w70,w78,w98,w104],[12,5,16,1,3,10,8,11,44,4,6,36,163,561,166,542,176,173,240,562]),([w46,w52,w60,w70,w78,w98,w104],[12,5,16,8,1,41,3,2,40,4,6,11,163,567,542,171,232,226,167,568]),([w51,w52,w60,w70,w78,w98,w104],[2,13,1,5,7,10,3,9,44,4,12,33,15,42,6,54,29,31,14,11,215,580,297,377,176,160,161,240,412]),([w47,w52,w60,w70,w78,w98,w104],[3,8,1,5,2,7,12,21,4,9,15,42,6,29,145,20,14,11,17,215,584,301,296,585,171,161,299,226,396,348,0]),([w49,w52,w65,w70,w78,w91,w107],[13,1,4,26,3,42,24,8,52,34,35,11,150,37,6,58,7,25,178,612,302,215,470,0]),([w44,w52,w60,w70,w78,w91],[32,34,26,5,37,17,4,3,35,9,7,57,38,14,12,6,39,15,638,494,634,215,165,0]),([w44,w49,w52,w60,w70,w78,w91],[11,10,15,2,42,24,18,17,12,3,9,6,32,19,22,178,494,638,302,215,0]),([w28,w41,w52,w70,w78,w91,w104],[28,6,50,3,17,2,59,45,76,78,19,22,165,204,649,657]),([w13,w28,w52,w70,w78,w91,w104],[12,6,74,60,33,4,37,1,3,34,8,16,114,191,672,673,195,165,0]),([w39,w52,w60,w70,w78,w104,w107],[3,28,4,9,10,7,6,20,16,21,15,43,41,5,338,165,675,676,464,226,0]),([w0,w12,w52,w60,w70,w101,w104],[36,11,1,20,9,2,22,6,43,13,7,53,5,338,325,744,322,743,684,595,305])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w52,w60,w64,w70,w78,w98,w104],[12,10,8,5,2,21,14,86,31,11,163,171,169,166,167,168,165]),([w1,w52,w60,w70,w78,w98,w104],[12,2,8,14,29,15,3,10,5,47,163,176,174,165,172,175]),([w0,w52,w60,w62,w70,w78,w91],[12,4,38,5,1,35,7,3,69,34,37,50,26,16,43,18,202,215,194,249]),([w41,w52,w60,w70,w78,w103,w104],[3,28,6,10,9,48,7,15,16,21,5,30,31,38,41,1,308,165,341,336,310,261,170]),([w2,w41,w52,w60,w70,w78,w91],[3,28,17,4,50,34,37,32,30,16,5,35,9,41,18,39,15,22,165,343,195,302]),([w12,w52,w60,w70,w103,w104],[21,36,11,9,66,2,1,6,18,46,10,31,14,261,350,163,351,279,325,352,0]),([w0,w52,w60,w70,w78,w82,w91],[2,13,1,4,5,18,32,16,3,27,28,9,14,15,17,6,31,7,96,57,39,19,215,424,420,261,194,415,423,0]),([w9,w28,w52,w70,w78,w91,w104,w107],[8,4,33,7,13,1,16,27,6,2,20,3,40,74,12,51,45,381,446,204,447,0]),([w9,w41,w52,w60,w70,w101,w104],[33,8,1,7,22,48,2,13,3,28,16,30,53,17,9,14,5,64,38,302,461,427,322,165,379,411,439,440,280]),([w34,w49,w52,w70,w78,w98,w104],[3,11,9,1,2,10,5,6,44,29,35,15,14,7,31,25,308,478,479,471,469,166,215,0]),([w28,w52,w70,w78,w98,w104,w107],[8,1,3,16,4,12,2,21,40,10,7,6,20,76,45,165,176,511,227,512,0]),([w0,w41,w52,w60,w70,w78,w98],[2,13,10,35,7,3,28,16,9,5,18,14,29,21,32,293,165,530,492,0]),([w11,w41,w52,w60,w70,w78,w104],[3,28,6,30,7,2,13,1,48,16,9,15,17,21,5,38,14,308,535,165,384,389,515,502,293]),([w52,w60,w70,w78,w88,w91,w107],[81,1,3,89,15,24,5,7,49,86,34,37,50,6,31,25,42,507,661,185,155]),([w13,w52,w60,w70,w101,w104],[20,2,13,16,56,30,22,1,3,9,6,11,261,686,191,685,302,646,0]),([w0,w41,w52,w60,w70,w77,w91],[3,8,4,34,1,37,38,16,5,35,69,9,106,15,26,46,20,18,28,57,14,302,215,722,721,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w49,w60,w66,w70,w78,w91,w107],[4,8,1,5,7,26,50,11,14,37,57,87,25,186,185,184,187,178]),([w49,w52,w60,w70,w78,w91,w106],[12,4,10,5,24,35,7,3,61,14,37,50,26,51,16,36,182,215,195,242]),([w49,w60,w70,w78,w86,w91,w107],[4,9,50,36,26,30,11,16,24,5,41,20,38,15,25,19,1,70,165,302,306,183,0]),([w52,w60,w70,w78,w85,w91,w107],[8,1,3,4,50,34,24,16,5,119,35,26,9,14,12,11,31,15,19,18,165,328,330,194,186]),([w49,w52,w60,w70,w78,w91,w105],[11,10,2,4,5,18,24,16,63,9,14,33,15,26,35,106,34,12,37,6,20,7,215,407,330,403,195]),([w52,w60,w70,w82,w101,w104],[3,27,28,1,47,17,2,22,16,9,13,5,338,425,204,421,426,0]),([w9,w52,w60,w70,w82,w101,w104],[3,28,27,1,2,13,16,30,9,22,17,338,261,425,421,204,280,384,0]),([w49,w52,w65,w70,w78,w98,w104],[11,10,2,35,12,1,5,94,52,29,31,15,308,293,468,166,0]),([w41,w49,w52,w60,w70,w78,w98],[3,28,1,11,2,6,10,5,18,7,16,44,29,9,15,35,31,14,308,491,490,329,492]),([w49,w52,w60,w70,w78,w98,w107],[11,10,2,35,7,9,14,16,5,12,3,21,24,29,18,293,165,493,192,0]),([w0,w52,w60,w70,w78,w98,w107],[2,13,10,35,7,9,14,16,5,12,3,20,39,18,293,165,504,329]),([w0,w52,w60,w70,w79,w98,w104],[13,2,10,35,9,36,18,91,46,20,39,221,293,521,262,522,0]),([w48,w52,w60,w70,w78,w98,w104],[3,12,5,7,9,1,33,41,31,313,540,541,543]),([w37,w52,w60,w70,w78,w98,w104],[3,14,42,9,7,15,29,2,31,25,313,165,544]),([w49,w52,w60,w70,w79,w91,w104],[2,13,18,1,4,66,5,26,36,92,35,11,9,15,37,6,46,14,262,601,485,195,198,199,231,0]),([w0,w52,w65,w70,w78,w91,w104],[12,4,2,1,26,8,52,94,103,19,202,606,604,605,215,177,0]),([w52,w59,w70,w78,w101,w104,w107],[8,3,16,2,20,22,4,81,7,27,6,24,31,12,1,5,381,664,663,665,646,446,201]),([w47,w52,w60,w70,w79,w91,w104],[5,36,2,8,4,79,37,49,1,20,9,42,10,14,11,17,696,231,263,198,199,697,323,0]),([w52,w60,w70,w83,w101,w104],[3,27,12,18,22,47,4,9,16,2,56,17,338,752,204,751,261]),([0x00220022aaaaaaaa,w52,w60,w70,w78,w91,w104],[2,13,41,4,5,18,27,3,49,15,89,9,34,37,35,1,10,7,25,215,194,765,766,764,209,157]),([0xaaaaaaaa00220022,w52,w60,w70,w78,w91,w104],[13,10,33,4,5,36,18,48,61,26,12,37,7,35,215,195,770,205,771,471,209]),([w12,w39,w52,w60,w70,w104],[36,20,11,1,6,47,9,10,2,46,18,55,28,338,782,464,783,335,0]),([w12,w47,w52,w60,w70,w101,w104],[36,11,1,49,2,18,9,12,7,6,20,22,338,785,202,682,261,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w52,w60,w64,w70,w78,w91,w107],[8,4,1,50,24,49,14,5,51,42,25,19,22,70,165,191,193,194]),([w22,w49,w60,w70,w78,w91,w107],[12,7,4,1,5,26,61,24,37,8,50,14,6,2,51,57,186,178,256,257,185,0]),([w49,w52,w60,w70,w78,w93,w104],[11,3,1,9,2,71,48,5,6,30,35,15,21,7,14,12,308,376,163,215,374,378,0]),([w0,w52,w60,w70,w78,w93,w104],[3,8,1,4,2,27,5,13,71,35,21,9,14,15,12,18,6,30,7,38,11,215,386,261,170,385,374,384,308,303,387]),([w9,w52,w60,w70,w101,w104,w105],[2,13,48,16,27,1,9,3,33,17,22,30,11,53,64,14,261,408,302,410,280,411,322,390,0]),([w9,w49,w60,w70,w78,w91,w107],[11,14,15,42,7,33,30,24,16,9,12,6,2,10,80,38,19,90,164,382,302,436,0]),([w9,w52,w60,w70,w101,w104,w107],[8,2,16,22,1,3,11,7,27,17,53,9,14,5,381,448,302,384,191,439,280,158,0]),([w0,w49,w60,w70,w78,w98,w104],[3,11,1,2,10,9,6,44,54,40,21,15,31,20,39,14,25,308,467,176,329,167]),([w38,w49,w52,w60,w70,w78,w104],[3,11,1,54,6,44,9,2,10,12,15,14,308,488,484,479,235,490,0]),([w49,w60,w70,w78,w98,w107],[2,13,1,10,18,3,9,7,16,15,11,14,12,29,39,5,493,313,488,293,222,221,0]),([w11,w52,w60,w70,w78,w98,w104,w107],[33,8,7,13,1,40,21,16,2,17,4,27,29,23,12,51,293,228,226,514,502,163]),([w13,w52,w60,w70,w78,w98,w104,w107],[33,8,4,7,40,13,1,6,21,16,2,20,54,23,73,12,51,18,165,517,201,0]),([w0,w52,w60,w70,w78,w96,w104],[3,11,1,40,4,18,2,9,15,12,21,10,5,14,70,338,262,529,527,528,329,0]),([w52,w60,w70,w78,w88,w98,w104],[81,1,44,8,41,21,15,5,3,2,31,25,6,507,177,548,0]),([w3,w52,w60,w70,w78,w98,w104],[3,12,10,9,14,33,5,29,15,31,21,313,551,177,176,165,215,552]),([w34,w49,w52,w70,w78,w91,w107],[13,1,4,3,26,9,24,34,7,52,5,42,51,80,25,19,185,302,620,476,215,0]),([w49,w52,w59,w70,w78,w91,w107],[3,26,81,5,4,50,34,12,16,56,20,24,31,45,19,70,165,164,644,381,0]),([w0,w41,w52,w60,w70,w79,w91],[2,13,18,4,1,5,32,36,46,6,37,26,79,35,69,55,16,28,17,23,262,185,699,0]),([w0,w44,w52,w60,w70,w78,w91],[12,2,18,1,4,32,5,9,6,38,24,3,17,39,67,19,22,262,729,185,731,0]),([w52,w60,w70,w78,0xffeeffeeaaaaaaaa,w91,w104],[86,8,1,3,4,34,7,27,49,26,9,12,36,15,16,19,165,761,194,763,443,762,209]),([w52,0xaaaaaaaaffeeffee,w60,w70,w78,w91,w104],[86,3,8,17,4,34,7,48,14,61,15,9,12,16,19,22,165,768,195,769,767,762]),([w47,w52,w60,w70,w78,0xffffaa00ffffaaaa,w104],[8,5,3,2,20,7,1,13,4,23,11,6,231,802,713,700,396,171,801,228,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w4,w26,w52,w60,w70,w78,w104],[43,13,10,15,42,3,44,18,14,11,2,557,293,558,556]),([w4,w52,w60,w70,w78,w95,w104],[3,11,21,1,44,9,4,10,2,6,12,15,70,14,146,97,308,176,590,555,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w52,w60,w70,w78,w95,w98,w107],[8,1,3,7,16,5,18,2,9,12,14,40,24,29,4,51,6,35,70,165,293,518,329]),([w4,w52,w60,w70,w78,w98,w107],[2,13,10,7,5,18,3,16,12,21,4,40,20,29,23,6,97,221,293,519,329,228]),([w4,w41,w52,w60,w70,w78,w98],[3,28,17,7,9,2,16,5,18,14,35,39,29,13,4,21,6,97,32,165,293,537]),([w4,w11,w52,w60,w70,w78,w104],[2,13,21,5,44,18,6,1,9,3,10,97,11,293,231,576,575,171,502,515,555]),([w4,w52,w60,w70,w80,w98,w104],[13,2,10,29,5,9,18,36,21,20,221,293,594,595,575,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w26,w52,w60,w70,w78,w98,w104,w107],[8,1,10,3,13,16,21,15,40,7,2,4,43,29,23,65,73,25,51,293,508,233,161]),([w26,w41,w52,w60,w70,w78,w98,w104],[8,1,16,3,10,13,29,28,15,44,7,17,2,4,21,47,23,65,73,293,237,218,161]),([w41,w52,w60,w70,w78,w95,w98],[3,28,1,11,2,7,5,10,18,4,44,29,9,16,15,31,14,308,536,329,490,492]),([w4,w41,w52,w60,w70,w78,w98,w104],[3,8,2,1,13,10,28,29,6,17,4,7,21,5,23,490,318,393,176,171,0]),([w11,w52,w60,w70,w78,w95,w104],[11,2,30,18,5,1,9,21,36,48,10,293,572,231,573,515,502])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w52,w60,w70,w78,w94,w104,w107],[13,10,40,7,1,3,8,4,62,6,11,25,229,225,191,215,224,227,0]),([w52,w60,w70,w78,w97,w104,w107],[10,11,3,40,9,14,4,34,21,12,15,5,531,176,626,302,607,177]),([w0,w41,w52,w60,w70,w78,w92],[3,28,17,85,9,35,69,2,96,14,29,13,7,5,18,57,38,381,488,725,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w49,w52,w60,w70,w78,w92,w104],[11,3,1,2,26,9,6,12,44,29,15,35,85,5,14,308,603,483,602,177,195]),([w0,w52,w60,w70,w78,w97,w104],[10,11,3,34,40,9,4,21,12,14,80,15,531,176,609,231,610,607,608,234]),([w52,w65,w70,w78,w97,w104],[3,30,12,6,5,34,1,10,9,115,31,37,61,302,614,469,215,607,608]),([w52,w60,w70,w79,w92,w104],[9,91,14,15,3,2,26,13,20,5,122,185,231,706,299])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w49,w52,w60,w70,w78,w94,w104],[11,10,8,5,14,47,35,43,7,25,224,182,216,215,160,217,0]),([w0,w52,w60,w70,w78,w94,w104],[13,10,62,35,3,40,1,4,12,18,11,47,7,43,57,6,235,215,230,231,213,233,224,234]),([w34,w52,w70,w78,w97,w104],[3,40,12,6,47,1,10,34,5,9,80,37,302,618,607,471,619]),([w49,w52,w60,w70,w78,w97,w107],[1,8,3,80,35,144,2,24,9,14,5,12,21,142,7,4,18,381,531,626,215,329,0]),([w52,w60,w70,w77,w92,w104],[44,3,2,4,8,1,27,13,5,26,96,23,14,101,717,700,195,713,522,716,718])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w41,w52,w60,w70,w78,w94,w104],[28,13,7,14,6,30,10,43,62,3,17,5,57,16,224,204,236,233,237,218,215]),([w41,w52,w60,w70,w78,w92,w104],[3,28,1,6,2,13,85,54,26,17,44,9,15,20,5,14,96,308,725,490,192,724,602,342])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BL stop_G7x8)) (BN (BL stop_G7x9) (BL stop_G7x10))) (BN (BL stop_G7x11) (BN (BL []) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BL stop_G7x14)))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)))) (LL stop_B stop_W stop_I6 stop_G7x8_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LL stop_B stop_W stop_I6 stop_G7x10_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x11_ok) (LN levelEmpty (LN (LN (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LL stop_B stop_W stop_I6 stop_G7x13_ok)) (LL stop_B stop_W stop_I6 stop_G7x14_ok)))))
noncomputable def stop_G8x0 : List StP := [([w52,w60,w66,w70,w78,w91,w104,w107],[8,4,1,50,43,6,14,11,26,21,47,3,25,19,5,165,191,190,188,178,195,179,0]),([w41,w52,w60,w66,w70,w78,w91,w104],[28,4,17,50,6,14,43,5,47,29,57,3,19,22,165,204,178,203,154,0]),([w52,w60,w70,w78,w91,w104,w106],[8,30,4,1,3,12,7,26,29,36,19,158,195,238,239,188,240,0]),([w22,w52,w60,w70,w78,w91,w104,w107],[12,4,7,1,26,8,3,6,49,11,2,36,19,191,233,258,178,188,215,0]),([w52,w60,w70,w78,w86,w91,w104,w107],[8,36,4,26,50,27,2,6,41,11,40,23,25,19,1,5,165,322,321,191,302,269,195,188,158,261,226,303,0]),([w41,w52,w60,w70,w78,w86,w91,w104],[36,28,6,26,9,48,63,7,41,16,27,5,38,15,19,1,165,302,339,261,268,331,269,340,243,265,0]),([w12,w52,w60,w70,w86,w91,w104],[36,4,66,56,10,2,11,1,9,79,6,27,72,91,19,83,261,349,158,324,263,299,231,195,0]),([w52,w60,w70,w78,w103,w104],[3,8,5,7,2,48,21,10,4,12,31,23,41,15,11,1,6,353,170,209,163,310,312,0]),([w52,w60,w70,w78,w86,w103,w104],[8,5,36,48,2,10,7,4,27,11,23,15,6,261,355,163,354,170,356,262,165,0]),([w52,w60,w70,w78,w91,w104,0xffffffffffaaffaa],[8,2,20,16,4,30,17,3,13,9,41,56,31,22,1,5,231,195,363,191,362,364,365,154,155]),([w52,w60,w70,w78,w91,w104,w105],[48,8,1,4,33,63,3,16,9,15,12,26,14,19,5,195,322,404,390,403,191,240,0]),([w9,w52,w60,w70,w78,w91,w104,w105],[34,37,63,106,4,27,9,1,3,33,6,11,10,261,404,322,403,191,302,215,390,231,0]),([w9,w52,w60,w70,w78,w91,w104,w107],[33,8,4,7,1,37,27,3,34,16,6,17,11,10,40,23,14,12,322,384,442,302,191,215,372,188,165,195,158,0]),([w52,w60,w70,w78,w98,w104,w107],[3,8,1,10,2,4,7,12,21,16,6,40,9,14,15,29,51,5,503,221,165,327,226,160,231,161,240,325,167,0]),([w11,w52,w60,w70,w78,w104],[33,7,12,30,35,4,3,9,11,2,1,6,21,10,14,17,170,571,502,163,261,572,286,209,0]),([w12,w52,w60,w70,w78,w98,w104],[21,36,11,9,18,4,44,2,1,7,6,10,31,3,231,586,163,516,170,171,587,0]),([w52,w60,w70,w78,w89,w91,w104,w107],[9,15,43,14,3,37,89,49,33,2,12,5,634,185,189,659,660,0]),([w39,w52,w60,w70,w78,w104],[3,28,18,2,10,47,7,20,9,4,30,13,6,64,41,441,780,464,676,338,209,285,0]),([w52,w53,w60,w70,w78,w91,w104],[3,12,34,56,4,26,9,14,6,49,7,19,11,322,368,799,191,798,194,167,0]),([w12,w47,w52,w60,w70,w78,w91,w104],[36,11,50,49,4,2,56,1,9,37,6,20,18,17,261,800,305,202,194,689,231,368,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w27,w52,w60,w70,w78,w98,w104],[11,40,18,1,6,8,10,29,2,16,3,4,31,25,163,569,177,160,171,221,570,0]),([w49,w52,w60,w70,w78,w101,w104],[3,11,30,22,4,5,9,2,18,31,12,20,7,24,53,1,338,651,182,652,158,167,650,209,441,0]),([w52,w59,w70,w78,w91,w104,w107],[8,1,4,2,20,3,12,26,7,27,21,24,31,95,131,19,5,195,662,443,188,663,165,243,446,201,0]),([w28,w52,w70,w78,w91,w104],[7,12,20,6,26,59,1,45,3,2,4,8,76,19,11,158,446,666,195,0]),([w0,w41,w52,w60,w70,w78,w91,w104],[3,28,6,1,34,37,26,17,7,5,23,302,195,733,490,178,0]),([w0,w52,w60,w70,w78,w101,w104],[3,8,2,4,27,18,12,5,22,43,7,32,23,53,1,737,305,202,302,646,736,234,458,441,209,226,167,0]),([w52,w54,w60,w70,w78,w91,w104],[8,4,14,7,27,37,35,26,2,40,3,25,185,158,776,566,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w52,w60,w62,w70,w78,w91,w104],[6,43,81,41,3,2,8,1,29,7,25,19,22,158,194,244,245,243,226,0]),([w22,w41,w52,w60,w70,w78,w91,w104],[28,6,17,37,7,30,26,61,3,2,5,57,36,204,178,266,218,188,215,0]),([0x0055005500000000,w52,w60,w70,w78,w91,w104],[2,13,31,16,36,6,148,1,56,26,20,17,5,23,14,231,194,369,204,371,368,370]),([w52,w60,w70,w78,w82,w91,w104],[3,27,28,17,6,47,34,16,9,37,29,14,5,194,274,416,417,415,204,226,0]),([w9,w52,w60,w70,w78,w82,w91,w104],[3,27,28,6,16,34,37,63,1,9,15,17,261,302,416,415,204,215,390,417,384,231,0]),([w9,w41,w52,w60,w70,w78,w91,w104],[3,28,6,34,37,7,48,1,63,16,17,9,10,5,38,14,15,302,460,379,322,243,265,165,454,372,215,0]),([w9,w52,w60,w70,w101,w104],[33,8,1,5,16,48,22,2,3,11,17,27,64,23,12,462,158,261,441,439,286,0]),([w41,w52,w60,w70,w78,w98,w104],[2,13,1,3,28,7,10,6,54,15,17,16,9,14,21,5,39,313,534,165,240,231,160,161,170,226,172,0]),([w11,w52,w60,w70,w78,w98,w104],[29,2,8,5,3,44,7,21,11,10,1,30,23,137,231,571,572,163,502,293,286,209,0]),([w52,w60,w70,w78,w98,w104,w109],[8,44,2,18,3,17,7,4,21,41,11,6,31,23,98,1,231,578,163,577,308,176,170,579,0]),([w49,w52,w60,w70,w78,w91,w104,w107],[11,3,6,1,9,26,15,2,7,25,19,5,302,329,178,632,195,188,0]),([w13,w52,w60,w70,w78,w91,w104],[34,37,20,16,4,56,63,6,3,1,9,14,261,693,191,195,692,322,302,231,0]),([w52,w60,w70,w78,w83,w91,w104],[3,61,16,37,6,9,56,34,31,17,15,1,261,302,750,749,204,231,0]),([w43,w52,w60,w70,w78,w91,w104],[3,28,6,26,7,18,34,17,47,31,9,37,30,29,41,98,302,365,794,204,793,195,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w52,w60,w70,w78,w98,w104,w108],[12,18,1,44,4,3,10,16,8,21,11,31,2,6,163,559,177,160,224,176,560,0]),([w49,w60,w70,w78,w91,w104,w107],[1,49,11,27,4,9,14,15,31,47,7,25,19,22,5,302,195,632,329,0]),([w0,w41,w60,w70,w78,w91,w104],[3,28,1,34,49,47,27,9,31,55,4,29,7,5,14,15,19,22,302,195,490,733,0]),([w0,w12,w52,w60,w70,w78,w91,w104],[3,8,4,1,27,49,36,12,2,9,7,11,6,14,15,19,195,194,746,747,305,231,322,745,691,196,180,0]),([w42,w52,w60,w70,w78,w91,w104],[6,7,9,14,48,42,12,26,2,3,44,19,178,158,775,564,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w22,w49,w52,w60,w70,w78,w91,w104],[11,10,6,30,5,14,8,2,43,7,29,25,19,22,182,178,255,254,215,154,177,0]),([w52,w60,w70,w78,w85,w91,w104],[3,10,27,11,6,47,9,34,5,14,29,25,19,22,7,194,334,294,361,182,360,167,209,0]),([w2,w52,w60,w70,w78,w91,w104],[30,2,13,4,3,9,15,42,7,17,54,41,25,19,22,83,195,305,300,366,367,202,172,299,209,0]),([w8,w52,w60,w70,w78,w91,w104],[11,61,34,35,4,3,9,1,7,31,20,10,16,14,19,261,194,397,182,398,396,155,154,209,334,231,0]),([0x0000000000aa00aa,w52,w60,w70,w78,w91,w104],[2,13,20,5,4,30,9,1,3,26,31,16,7,14,231,195,413,202,414,412,299,209,377]),([w9,w49,w52,w60,w70,w78,w91,w104],[11,33,6,1,5,63,34,18,9,10,27,7,48,14,15,12,19,302,215,435,434,158,231,372,207,205,0]),([w49,w52,w60,w70,w78,w98,w104],[2,13,1,10,3,5,9,35,54,11,14,15,12,18,6,7,31,482,313,293,167,160,318,161,170,231,172,240,164,262,0]),([w0,w52,w60,w70,w78,w98,w104],[3,8,1,2,10,18,12,40,15,21,35,9,14,7,20,5,39,520,507,221,293,172,170,234,160,161,231,167,226,0]),([w52,w65,w70,w78,w91,w104],[12,34,3,26,1,4,52,5,47,58,6,8,29,19,11,158,469,611,194,0]),([w52,w60,w70,w78,0xffaaffaaff00ff00,w91,w104],[35,61,34,37,9,3,7,31,4,10,5,15,1,22,261,302,624,623,182,231,209,285]),([w41,w60,w70,w78,w91,w104,w107],[3,28,1,4,49,9,27,15,31,47,24,14,19,22,32,302,195,656,506]),([w12,w52,w60,w70,w78,w91,w104,w107],[2,13,4,27,1,49,9,36,14,11,6,15,25,19,18,195,194,690,322,688,691,158,189,188,305,0]),([w52,w60,w70,w79,w91,w104],[66,36,26,79,2,14,37,42,4,9,92,20,15,695,299,185,201,305,0]),([w52,w60,w70,w78,w79,w91,w104],[36,35,8,20,4,63,2,7,11,23,19,1,6,261,695,305,202,198,302,299,231,195,209,0]),([w0,w52,w60,w70,w77,w91,w104],[2,13,4,1,20,3,9,49,5,26,15,31,16,32,14,101,19,195,522,715,305,202,714,334,299,0]),([w50,w52,w60,w70,w78,w91,w104],[11,5,26,16,14,111,6,3,2,8,25,19,178,158,562,774,209,0]),([w46,w52,w60,w70,w78,w91,w104],[12,5,119,41,16,8,1,4,3,2,19,22,185,158,568,777,209,0]),([w51,w52,w60,w70,w78,w91,w104],[33,12,35,7,26,61,14,9,4,31,3,15,30,5,19,302,412,792,791,182,195,209,0]),([w47,w52,w60,w70,w78,w91,w104],[3,12,34,7,4,9,17,42,49,6,72,14,19,11,305,396,800,194,689,202,299,209,226,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w49,w52,w60,w66,w70,w78,w91,w104],[11,10,37,18,4,47,61,2,26,35,43,7,3,99,25,164,182,178,181,179,180,177,0]),([w0,w52,w60,w66,w70,w78,w91,w104],[12,14,18,4,43,37,26,49,47,2,7,57,3,35,164,202,185,197,177,159,178,154,0]),([w52,w60,w64,w70,w78,w91,w104],[11,43,10,6,14,8,29,5,25,19,22,158,194,168,208,207,167,209,0]),([w1,w52,w60,w70,w78,w91,w104],[12,30,4,2,14,3,8,26,15,29,5,19,158,195,175,210,180,172,0]),([w0,w22,w52,w60,w70,w78,w91,w104],[12,10,4,5,35,49,14,47,7,2,57,19,11,22,6,202,215,264,259,180,195,178,177,233,0]),([w49,w52,w60,w70,w78,w86,w91,w104],[11,2,18,10,4,48,5,9,63,41,15,27,7,25,19,1,22,70,262,320,302,304,158,269,231,305,205,207,0]),([w0,w52,w60,w70,w78,w86,w91,w104],[12,2,18,10,4,27,5,3,9,15,6,7,72,40,38,41,19,11,1,22,262,303,332,302,202,231,269,268,333,180,195,0]),([w52,w60,w70,w78,w85,w86,w91,w104],[36,27,11,9,6,5,63,3,2,10,42,1,22,261,302,361,231,334,360,182,303,165,300,294,0]),([w2,w52,w60,w70,w78,w86,w91,w104],[36,8,63,35,4,27,2,10,37,5,9,11,17,22,261,366,305,231,302,367,202,165,300,0]),([w52,w60,w70,w78,w93,w104],[3,7,12,48,2,35,21,1,9,71,4,11,14,6,170,375,209,163,374,286,0]),([w9,w52,w60,w70,w78,w93,w104],[2,13,16,63,5,1,3,4,27,9,71,11,6,261,375,163,170,374,215,286,0]),([w0,w9,w52,w60,w70,w78,w91,w104],[2,13,1,4,5,18,27,3,9,15,6,7,10,40,38,14,12,19,11,17,215,305,387,455,302,202,231,195,372,384,180,0]),([w34,w49,w52,w70,w78,w91,w104],[3,11,26,14,34,9,35,4,20,7,29,24,25,19,302,471,617,207,469,180,0]),([w28,w52,w70,w78,w91,w104,w107],[8,1,4,43,16,12,26,3,2,27,7,21,24,59,19,45,185,666,446,658,443,165,0]),([w0,w41,w52,w60,w70,w78,w91],[3,8,1,4,34,5,18,37,26,50,16,28,17,6,57,38,9,14,39,15,733,490,634,185,262,165,0]),([w0,w52,w60,w70,w78,w89,w91,w104],[12,18,20,15,3,14,49,139,89,37,7,9,2,507,185,735,634,261,177,196]),([w12,w52,w60,w70,w91,w104,w109],[20,11,36,6,2,9,17,7,10,18,302,231,795,158,796,797]),([w12,w52,w53,w60,w70,w78,w91,w104],[36,11,50,49,9,4,18,1,2,6,3,20,10,19,261,799,322,191,194,798,396,231,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w52,w60,w66,w70,w78,w98,w104],[8,5,7,1,11,10,2,4,29,21,47,3,25,6,163,162,177,160,164,165,159,0]),([w22,w52,w60,w70,w78,w98,w104],[7,12,5,1,10,3,8,29,21,4,2,47,11,6,163,250,177,160,215,251,214,0]),([w9,w52,w60,w70,w86,w91,w104],[36,37,35,63,2,4,16,9,27,10,5,1,71,11,17,6,261,272,158,271,215,165,231,0]),([w52,w60,w70,w78,w86,w98,w104],[8,5,36,93,4,2,10,7,40,11,3,30,23,1,6,231,290,163,289,170,287,262,165,0]),([w9,w52,w60,w70,w78,w98,w104],[2,8,5,16,3,1,93,4,11,40,10,30,23,6,231,429,163,428,170,215,430,286,0]),([w52,w60,w70,w78,w89,w98,w104],[8,5,44,14,3,33,41,7,4,21,15,12,31,11,1,6,177,539,170,313,546,507,0]),([w49,w52,w65,w70,w78,w91,w104],[11,3,26,1,34,8,61,35,4,31,58,52,24,15,25,19,302,469,611,207,215,205,0]),([w41,w49,w52,w60,w70,w78,w91],[3,26,28,17,6,11,34,50,24,32,52,29,23,19,178,302,492,631,329,490,0]),([w49,w52,w60,w70,w78,w91,w107],[2,13,1,4,26,3,50,9,16,18,11,14,15,12,5,19,70,632,329,634,185,165,215,0]),([w0,w52,w60,w70,w78,w91,w107],[9,14,15,43,3,12,2,26,50,16,27,5,18,24,21,32,19,185,654,192,307,329,165,215,490,0]),([w0,w52,w60,w70,w79,w91,w104],[13,14,15,43,3,2,9,26,5,27,55,46,21,32,19,18,185,695,299,262,305,0]),([w41,w52,w60,w70,w78,w101,w104],[3,28,30,7,22,4,2,6,13,31,9,16,20,5,32,53,1,338,753,204,754,226,268,0]),([w48,w52,w60,w70,w78,w91,w104],[5,1,36,89,33,12,7,111,9,6,47,19,634,756,543,155,209,0]),([w37,w52,w60,w70,w78,w91,w104],[5,2,10,15,9,3,14,12,35,7,47,44,19,22,634,757,545,155,0]),([w12,w52,w60,w70,w101,w104],[31,2,13,1,36,56,22,20,6,11,9,7,55,25,788,158,441,595,399,684,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w0,w49,w60,w70,w78,w91,w104],[12,1,34,49,27,30,9,14,31,4,29,24,143,32,15,19,22,302,195,483,599]),([w0,w49,w52,w60,w70,w78,w91,w104],[3,11,6,1,34,26,12,23,19,302,215,599,483,178,195,329,180,490,0]),([w41,w52,w60,w70,w78,w91,w104,w107],[3,28,6,17,15,9,1,19,22,165,302,178,656,506,329,195,490,0]),([w52,w60,w70,w78,w101,w104,w107],[3,8,4,2,27,7,12,6,22,11,20,24,23,53,1,5,674,322,191,449,302,665,228,646,650,158,226,167,0]),([w13,w52,w60,w70,w78,w91,w104,w107],[33,8,4,27,1,49,34,37,7,6,3,9,24,30,14,12,18,195,322,693,687,191,188,165,201,302,0]),([w0,w52,w60,w70,w78,w79,w91,w104],[12,2,20,15,27,18,3,30,7,21,32,23,19,262,185,299,695,305,231,0]),([w52,w60,w70,w78,w88,w91,w104],[3,41,43,81,6,8,1,34,29,5,25,19,53,42,194,758,547,759,760,209,0]),([w3,w52,w60,w70,w78,w91,w104],[30,3,12,10,15,5,14,33,9,42,29,24,19,22,70,634,772,552,195,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w26,w52,w60,w70,w78,w98,w104],[14,8,5,7,54,11,10,21,2,4,3,47,15,73,25,163,554,553,293,214,0]),([w52,w60,w70,w78,w95,w98,w104],[3,8,1,10,2,44,5,21,4,11,36,15,23,25,6,589,177,293,231,588,574,172,209,167,325,171,0]),([w4,w52,w60,w70,w78,w98,w104],[3,8,1,2,44,21,5,12,18,10,4,23,593,209,221,231,575,177,167,293,160,172,170,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w52,w60,w70,w78,w94,w104],[7,12,44,4,5,30,1,3,62,8,10,43,11,6,158,209,212,214,0]),([w52,w60,w70,w78,w97,w104],[3,47,5,1,2,8,10,80,4,12,30,21,23,15,11,6,625,209,177,607,610,231,172,194,0]),([w49,w52,w60,w70,w78,w97,w104],[11,10,30,9,3,6,1,34,5,21,80,61,24,25,178,302,625,172,318,0]),([w52,w60,w70,w78,w92,w104],[44,3,1,5,2,8,10,4,85,12,20,23,15,11,6,723,209,177,231,602,700,167,195,0]),([w0,w52,w60,w70,w78,w92,w104],[2,13,1,49,4,26,3,5,9,27,12,29,85,32,18,488,185,723,262,167,231,700,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BN (BL stop_G8x6) (BL stop_G8x7)))) (BL [])) (BL stop_G8x8)) (BL stop_G8x9))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok))) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LL stop_B stop_W stop_I7 stop_G8x5_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x6_ok) (LL stop_B stop_W stop_I7 stop_G8x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x8_ok)) (LL stop_B stop_W stop_I7 stop_G8x9_ok))
noncomputable def stop_G9x0 : List StP := [([w52,w60,w70,w78,w91,w104,w107],[3,8,1,4,26,34,50,49,12,16,27,9,14,24,31,15,19,51,6,5,653,226,185,322,154,155,240,167,0]),([w41,w52,w60,w70,w78,w91,w104],[2,13,1,4,3,26,28,50,30,17,16,6,9,14,15,20,5,29,32,19,748,240,634,154,155,268,226,172,0]),([w52,w60,w70,w78,w91,w104,w108],[12,31,4,1,18,26,3,20,8,16,11,6,29,36,2,19,158,773,560,154,178,195,0]),([w27,w52,w60,w70,w78,w91,w104],[20,11,6,1,18,26,2,47,8,4,16,3,29,84,25,19,158,778,570,154,194,185,0]),([w52,w60,w70,w78,w101,w104],[31,3,8,5,2,7,30,4,12,22,20,6,23,53,11,1,779,268,158,650,441,209,285,0]),([w52,w60,w70,w78,w91,w104,w109],[31,3,8,4,34,30,56,12,50,26,17,29,23,41,19,1,6,790,579,268,195,158,789,302,0]),([w12,w52,w60,w70,w78,w91,w104],[31,2,13,4,36,20,56,6,1,11,9,7,14,10,55,29,25,19,803,587,268,158,691,194,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w52,w60,w66,w70,w78,w91,w104],[8,4,5,1,30,26,2,7,12,43,6,29,3,99,19,11,158,156,159,154,0]),([w22,w52,w60,w70,w78,w91,w104],[7,12,26,14,35,4,3,47,43,11,2,8,29,19,6,158,214,211,154,0]),([w52,w60,w70,w78,w86,w91,w104],[3,8,4,5,7,48,2,36,12,26,27,6,54,23,41,19,11,1,270,287,268,158,269,261,0]),([w9,w52,w60,w70,w78,w91,w104],[33,8,4,5,16,48,3,34,37,1,27,17,6,10,54,23,14,12,11,373,286,268,158,372,261,0]),([w52,w60,w70,w78,w98,w104],[3,8,1,5,2,7,10,44,4,12,54,21,9,14,15,42,6,11,466,160,170,285,209,0]),([w49,w52,w60,w70,w78,w91,w104],[2,13,1,4,26,3,5,30,9,18,11,14,15,12,6,20,7,29,24,19,622,172,634,154,155,268,167,240,0]),([w0,w52,w60,w70,w78,w91,w104],[3,8,1,4,34,26,5,49,12,18,27,9,14,31,7,32,15,19,70,694,167,185,305,154,155,172,268,226,0]),([w52,w60,w70,w78,w89,w91,w104],[31,8,4,5,7,89,3,14,12,33,20,6,29,19,11,1,155,268,755,546,634,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BL stop_G9x1)) (BL [])) (BL [])) (BL []))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LL stop_B stop_W stop_I8 stop_G9x1_ok)) levelEmpty) levelEmpty) levelEmpty)
noncomputable def stop_G10x0 : List StP := [([w52,w60,w70,w78,w91,w104],[31,3,8,1,4,5,34,26,7,30,12,35,20,9,14,29,15,19,11,6,267,285,154,268,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (18371589111001163949 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xfef4fef5a8a8a8ad
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨0, by decide⟩
    let r1 : Row := ⟨1, by decide⟩
    let r2 : Row := ⟨3, by decide⟩
    let r3 : Row := ⟨35, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.or, [0,5]⟩,⟨.or, [1,2]⟩,⟨.and, [7,6]⟩,⟨.or, [2,3]⟩,⟨.or, [0,9]⟩,⟨.or, [10,4]⟩,⟨.not, [11]⟩,⟨.or, [8,12]⟩,⟨.and, [0,5]⟩,⟨.or, [13,14]⟩,⟨.not, [14]⟩,⟨.or, [16,9]⟩,⟨.and, [17,15]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_130114__k13

theorem PEqualNP.Outside.V_meta_130114__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18371589111001163949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18371589111001163949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130114__k13.LB.upper, PEqualNP.Outside.V_meta_130114__k13.LB.lower⟩
