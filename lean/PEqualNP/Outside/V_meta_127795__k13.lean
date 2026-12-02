import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127795__k13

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
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xcccccccccccccccccccccccccccccccc
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w7:=0xffffccccffffccccffffccccffffcccc
def w8:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w9:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w10:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w11:=0xffffff00ffffff00ffffff00ffffff00
def w12:=0xf000f000f000f000f000f000f000f00
def w13:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w14:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w15:=0xff00ff0000000000ff00ff0000000000
def w16:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w17:=0xaaaa0000aaaa0000aaaa0000aaaa
def w18:=0xff00ff0000000000ff00ff00000000
def w19:=0xcccccccc00000000cccccccc
def w20:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w21:=0xff000000ff000000ff000000ff00
def w22:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w23:=0xf0f00000f0f00000f0f00000f0f00000
def w24:=0xff000000ff000000ff000000ff000000
def w25:=0xff000f00ff000f00ff000f00ff000f00
def w26:=0x22222222222222222222222222222222
def w27:=0xf500f500f500f500f500f500f500f500
def w28:=0xffff00ffffff0000ffff00ffffff0000
def w29:=0xff00ff0000000000ff00ff00
def w30:=0xf0f00000f0f00000f0f00000f0f0
def w31:=0x30303030303030303030303030303030
def w32:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w33:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w34:=0xf00ff000f00ff000f00ff000f00ff00
def w35:=0xf0f00000f0f00000f0f00000f0f0000
def w36:=0x55555500555555005555550055555500
def w37:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w38:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w39:=0xfff0fff000000000fff0fff0
def w40:=0xcc00cccccccccc00cc00cccccccccc
def w41:=0x3030300030303000303030003030300
def w42:=0xf000f000f000f000f000f000f000f000
def w43:=0xff55cc44ff55cc44ff55cc44ff55cc44
def w44:=0xffffffffff00ff00ffffffffff00ff00
def w45:=0xa000a000a000a000a000a000a000a00
def w46:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w47:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w48:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w49:=0xcccccccc00000000cccccccc00000000
def w50:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w51:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w52:=0x33333300333333003333330033333300
def w53:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w54:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w55:=0xff005500ff005500ff005500ff005500
def w56:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w57:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w58:=0x88888888888888888888888888888888
def w59:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w60:=0xf000ff00f000ff00f000ff00f000ff00
def w61:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w62:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w63:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w64:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w65:=0xff33ff3300000000ff33ff3300000000
def w66:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w67:=0xaaa0aa00aaa0aa00aaa0aa00aaa0aa
def w68:=0xff000000ff000000ff000000ff0000
def w69:=0xff00cc00ff00cc00ff00cc00ff00cc
def w70:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w71:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w72:=0xf00afaa0f00afaa0f00afaa0f00afaa
def w73:=0x33303330333033303330333033303330
def w74:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w75:=0xaa000a00aa000a00aa000a00aa000a00
def w76:=0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0
def w77:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w78:=0xff00ff0033003300ff00ff0033003300
def w79:=0xff00ff00ffccffccff00ff00ffccffcc
def w80:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w81:=0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w82:=0xffff00aaffff00aaffff00aaffff00aa
def w83:=0xffffffff00cc00ccffffffff00cc00cc
def w84:=0xc000c000c000c000c000c000c000c
def w85:=0xffff0000ffff0000ffff0000ffff00
def w86:=0xfaf00aa0faf00aa0faf00aa0faf00aa
def w87:=0x33003300330033003300330033003300
def w88:=0x54545454545454545454545454545454
def w89:=0x55505550555055505550555055505550
def w90:=0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w91:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w92:=0xecececececececececececececececec
def w93:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w94:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w95:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w96:=0xff550000ff550000ff550000ff550000
def w97:=0xfff0fff000000000fff0fff000000000
def w98:=0xfff0fff033303330fff0fff033303330
def w99:=0xffff0a0affff0a0affff0a0affff0a0a
def w100:=0xffffffff000c000cffffffff000c000c
def w101:=0xaa000000aa000000aa000000aa
def w102:=0xfcfc0000fcfc0000fcfc0000fcfc
def w103:=0xaaf0fa00aaf0fa00aaf0fa00aaf0fa
def w104:=0xcc00cc0000000000cc00cc00000000
def w105:=0xf000f000f000f000f000f000f000f0
def w106:=0xf000f0fff0fff000f000f0fff0fff0
def w107:=0xff00ffff00ff0000ff00ffff00ff00
def w108:=0xff00fffff0fff000ff00fffff0fff0
def w109:=0xa00aa000a00aa000a00aa000a00aa00
def w110:=0xa0a0a000a0a0a000a0a0a000a0a0a00
def w111:=0xa0aff0a0a0aff0a0a0aff0a0a0aff0a
def w112:=0x33ff33ff0000000033ff33ff00000000
def w113:=0x44444444444444444444444444444444
def w114:=0x5500f5005500f5005500f5005500f500
def w115:=0x5500ff005500ff005500ff005500ff00
def w116:=0x5f005f005f005f005f005f005f005f00
def w117:=0xa0aa00aaa0aa00aaa0aa00aaa0aa00aa
def w118:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w119:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w120:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w121:=0xcc00cc0000000000cc00cc0000000000
def w122:=0xcc00cc00cccccccccc00cc00cccccccc
def w123:=0xcccccccc00cc00cccccccccc00cc00cc
def w124:=0xcececececececececececececececece
def w125:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w126:=0xeceeeceeeceeeceeeceeeceeeceeecee
def w127:=0xf0fa00aaf0fa00aaf0fa00aaf0fa00aa
def w128:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w129:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w130:=0xf3f3f3f0f3f3f3f0f3f3f3f0f3f3f3f0
def w131:=0xf5005500f5005500f5005500f5005500
def w132:=0xf5f5f500f5f5f500f5f5f500f5f5f500
def w133:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w134:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w135:=0xff0f0f00ff0f0f00ff0f0f00ff0f0f00
def w136:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w137:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w138:=0xfff0fcf0fff0fcf0fff0fcf0fff0fcf0
def w139:=0xfff0fff0f3f0f3f0fff0fff0f3f0f3f0
def w140:=0xffff000cffff000cffff000cffff000c
def w141:=0xfffffffffff0fff0fffffffffff0fff0
def w142:=0xcc00cc0000000000cc00cc
def w143:=0xcc00cc0000000000cc00cc00
def w144:=0xccc0ccc000000000ccc0ccc0
def w145:=0xfcf0fcf000000000fcf0fcf0
def w146:=0xfc000000fc000000fc000000fc
def w147:=0xa0a00000a0a00000a0a00000a0a
def w148:=0xf0000000f0000000f0000000f00
def w149:=0xcc000000cccc0000cc000000cccc
def w150:=0xfff00000fff00000fff00000fff0
def w151:=0xa000a000a000a000a000a000a000a
def w152:=0xc000ccccccccc000c000ccccccccc
def w153:=0xf000f00000000000f000f00000000
def w154:=0x880088008800880088008800880088
def w155:=0x2020202020202020202020202020202
def w156:=0x3000300030003000300030003000300
def w157:=0x8080808080808080808080808080808
def w158:=0xa0a000a0a0a000a0a0a000a0a0a000a
def w159:=0xaaa00aa0aaa00aa0aaa00aa0aaa00aa
def w160:=0xf0005000f0005000f0005000f000500
def w161:=0xf000c000f000c000f000c000f000c00
def w162:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w163:=0xfaa0faa0faa0faa0faa0faa0faa0faa
def w164:=0x20202020202020202020202020202020
def w165:=0x22002200220022002200220022002200
def w166:=0x30003000300030003000300030003000
def w167:=0x33003300ff00ff0033003300ff00ff00
def w168:=0x33303330fff0fff033303330fff0fff0
def w169:=0x50f050f050f050f050f050f050f050f0
def w170:=0x5f0055005f0055005f0055005f005500
def w171:=0x5f554c445f554c445f554c445f554c44
def w172:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w173:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w174:=0xa000a000a000a000a000a000a000a000
def w175:=0xa000aa00a000aa00a000aa00a000aa00
def w176:=0xa0a0aaa0a0a0aaa0a0a0aaa0a0a0aaa0
def w177:=0xa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aa
def w178:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w179:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w180:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w181:=0xaaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa2
def w182:=0xaaaaaa02aaaaaa02aaaaaa02aaaaaa02
def w183:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w184:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w185:=0xccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc4
def w186:=0xcccccccc000c000ccccccccc000c000c
def w187:=0xcccccccccc00cc00cccccccccc00cc00
def w188:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w189:=0xcceecceecceecceecceecceecceeccee
def w190:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w191:=0xccffccccccffccccccffccccccffcccc
def w192:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w193:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w194:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w195:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w196:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w197:=0xeecceecceecceecceecceecceecceecc
def w198:=0xeeeecccceeeecccceeeecccceeeecccc
def w199:=0xf000f300f000f300f000f300f000f300
def w200:=0xf000fa00f000fa00f000fa00f000fa00
def w201:=0xf030f030f030f030f030f030f030f030
def w202:=0xf0f0f0f0fcf0fcf0f0f0f0f0fcf0fcf0
def w203:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w204:=0xf0ffc0ccf0ffc0ccf0ffc0ccf0ffc0cc
def w205:=0xf0fff0fcf0fff0fcf0fff0fcf0fff0fc
def w206:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w207:=0xf3f0f3f0fff0fff0f3f0f3f0fff0fff0
def w208:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w209:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w210:=0xfafaf0fafafaf0fafafaf0fafafaf0fa
def w211:=0xfafafafafafafafafafafafafafafafa
def w212:=0xfcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0
def w213:=0xfcfcfc54fcfcfc54fcfcfc54fcfcfc54
def w214:=0xfd00fd00fd00fd00fd00fd00fd00fd00
def w215:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w216:=0xff00fffcff00fffcff00fffcff00fffc
def w217:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w218:=0xff554c44ff554c44ff554c44ff554c44
def w219:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w220:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w221:=0xffccccccffccccccffccccccffcccccc
def w222:=0xffccffccff00ff00ffccffccff00ff00
def w223:=0xffccffccffccffccffccffccffccffcc
def w224:=0xfff00000fff00000fff00000fff00000
def w225:=0xfff0f5f0fff0f5f0fff0f5f0fff0f5f0
def w226:=0xfff3fff300000000fff3fff300000000
def w227:=0xffff000fffff0000ffff000fffff0000
def w228:=0xffff00ccffff0000ffff00ccffff0000
def w229:=0xffff00fcffff00fcffff00fcffff00fc
def w230:=0xffff33ffffff0000ffff33ffffff0000
def w231:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w232:=0xffffffffcc00cc00ffffffffcc00cc00
def s1_T : Nat := 0x82828282828282828282828282828282
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,7,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (1,5))) (RN (RL (1,3)) (RL (7,3)))) (RN (RN (RL (7,6)) (RL (1,4))) (RL (7,5)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w26,w22],[1,4]),([w10,w58],[1,3,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w22,w0,w3],[3,4,2,1,0]),([w10,w0,w3],[4,3,1,2,0]),([w58,w0,w1],[3,4,1,2,6,0]),([w26,w0,w1],[5,1,3,4,2,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w0,w3,w1],[1,2,3,5,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x28282828282828282828282828282828
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w58,w22],[1,4,2]),([w10,w26],[1,3])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w22,w0,w3],[3,4,1,2,0]),([w10,w0,w3],[4,3,2,1,0]),([w58,w0,w1],[3,4,1,2,5,0]),([w26,w0,w1],[3,4,2,1,6,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w0,w3,w1],[1,2,3,7,4,8,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x19901990199019901990199019901990
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[2,0,1])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s1_B s1_L rfl,mkSlice (w:=2) s3_B s2_B s2_L rfl,mkSlice (w:=1) s3_B s2_B s2_L rfl,mkSlice (w:=0) s3_B s1_B s1_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (2,[(2,0,1)]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(2,0,1)])))) (RN (RN (RL (3,[])) (RL (0,[(0,0,1),(2,0,2)]))) (RL (1,[(2,0,1)])))) (RN (RN (RN (RL (0,[])) (RL (2,[(2,0,2)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(2,0,2)])))) (RN (RN (RL (2,[])) (RL (0,[(2,0,1),(0,0,2)]))) (RL (1,[(2,0,2)])))))
def s3_t : Tabs := (14,20,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RN (RL (4,6)) (RL (11,13))) (RL (8,0))) (RN (RL (8,10)) (RL (11,3)))) (RN (RN (RN (RL (4,0)) (RL (11,14))) (RL (7,3))) (RN (RL (7,15)) (RL (12,13))))) (RN (RN (RN (RN (RL (4,5)) (RL (7,13))) (RL (7,5))) (RN (RL (8,9)) (RL (11,9)))) (RN (RN (RN (RL (11,15)) (RL (7,14))) (RL (11,10))) (RN (RL (7,6)) (RL (12,14)))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w89,w33,w1,w2],[1,6,2,5,4,7,24,32]),([w73,w89,w1,w2],[2,11,1,5,6,4,21]),([w47,w33,w1,w2],[2,3,4,1,6,5,8]),([w0,w185,w1,w2],[2,1,3,4,6,5,21]),([w181,w3,w1,w2],[2,3,4,1,6,5,21]),([w73,w47,w1,w2],[2,5,1,6,4,7,21,31])]
noncomputable def s3_D3:=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0:=[([w47,w3,w1,w2],[2,1,3,4,9,7,5,10,22,21]),([w151,w0,w3,w1,w2],[1,8,6,5,3,4,11,13,25,21,0]),([w47,w0,w3,w1,w2],[1,3,4,9,7,10,2]),([w20,w0,w3,w1,w6],[2,7,5,9,4,8,6,16,23,22,30,21]),([w0,w3,w1,w208,w2],[2,5,6,1,9,13,8,3,11,4]),([w10,w0,w3,w2,w6],[1,14,3,7,4,2,15,22,23,24,27]),([w9,w0,w3,w1,w6],[1,7,6,4,9,10,15,5,23,22,24,28]),([w0,w3,w1,w2,w94],[2,3,4,1,6,5,8,9]),([w0,w3,w1,w203,w2],[2,5,6,1,7,9,8,3]),([w89,w3,w1,w2,w6],[1,2,5,33,8,7,11,25,0]),([w0,w33,w1,w2,w6],[2,6,7,26,8,3,23,21,0])]
noncomputable def s3_G4x1:=[([w157,w0,w3,w1,w2],[9,13,3,2,8,12,14,11,6,1,5,7]),([w118,w0,w3,w1,w2],[7,9,1,3,10,2,19,12,5,22,21]),([w154,w0,w3,w1,w2],[11,3,2,12,1,5,4,8,10,13]),([w0,w184,w3,w1,w2],[2,12,4,3,9,10,1,18,23,24]),([w180,w0,w3,w1,w2],[4,3,1,14,9,2,8,20,23,21]),([w73,w0,w1,w2,w6],[2,1,6,34,8,7,11,26,0]),([w0,w120,w3,w1,w2],[2,3,7,9,8,6,1,17,14,22,24]),([w71,w0,w3,w2,w6],[2,12,3,7,4,1,16,22,23,29,21]),([w0,w3,w1,w62,w2],[2,5,6,1,7,9,8,3]),([w47,w3,w1,w2,w6],[5,2,1,25,8,7,3,24,0]),([w0,w3,w1,w2,w217],[2,3,4,1,6,5,8,9])]
noncomputable def s3_G4x2:=[([w0,w33,w3,w1,w2],[2,3,4,9,7,8,1]),([w84,w0,w3,w1,w2],[2,3,4,1,6,5,11,13,8,24,26,0]),([w0,w3,w1,w2,w219],[2,12,3,4,1,5,9]),([w0,w33,w1,w2],[2,1,3,4,9,7,6,8,22,24])]
noncomputable def s3_D4:=(BN (BL s3_G4x0) (BN (BL s3_G4x1) (BL s3_G4x2)))
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x1 : K true s3_T s3_t 3 s3_D3 s3_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x2 : K true s3_T s3_t 3 s3_D3 s3_G4x2 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LN (LL s3_B s3_W s3_I3 s3_C4x0) (LN (LL s3_B s3_W s3_I3 s3_C4x1) (LL s3_B s3_W s3_I3 s3_C4x2)))
noncomputable def s3_G5x0:=[([w58,w0,w3,w1,w2],[3,4,9,7,6,5,2,1,21,10,24,22,23,0]),([w0,w3,w1,w2,w6],[2,1,4,7,6,5,22,8,10,23,24,21,0]),([w71,w0,w3,w1,w2],[2,12,9,13,3,1,22,10,16,21,29,7,23,0]),([w9,w0,w3,w1,w2],[1,3,11,10,9,6,5,23,12,15,24,28,4,22,0]),([w10,w0,w3,w1,w2],[1,14,9,13,3,2,22,8,15,24,27,7,23,0]),([w20,w0,w3,w1,w2],[2,3,11,8,9,5,6,23,14,16,21,30,4,22,0])]
noncomputable def s3_D5:=(BL s3_G5x0)
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
noncomputable def s3_G6x0:=[([w0,w3,w1,w2],[2,1,3,4,9,7,6,5,8,24,21,22,23,0])]
noncomputable def s3_D6:=(BL s3_G6x0)
theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := rfl
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearchT s3_B s3_I6 5 (rfl)
def s4_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,5,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w0,w120],[1,2]),([w118,w3],[1,2])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w71,w0,w3],[1,2,5,3,0]),([w0,w48,w3],[1,2,4]),([w22,w0,w3],[3,4,2]),([w10,w0,w3],[3,4,1,5,0])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w0,w3,w1],[1,2,3,4,5,0])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,4,s5_C.map (mkCut true s5_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w0,w3,w1],[1,2,4,3])]
noncomputable def s5_D2:=(BL s5_G2x0)
theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0x2ee02ee02ee02ee02ee02ee02ee02ee0
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,3,1]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s6_B s4_B s4_L rfl,mkSlice (w:=0) s6_B s2_B s2_L rfl,mkSlice (w:=4) s6_B s5_B s5_L rfl,mkSlice (w:=8) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,1,2),(3,3,0)]))) (RL (0,[(0,0,2)]))) (RN (RL (1,[])) (RL (0,[(2,0,2)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(2,1,2)]))) (RL (0,[(2,0,2),(3,3,1)]))) (RN (RL (0,[])) (RL (0,[(0,1,2)])))))
def s6_t : Tabs := (10,12,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (5,4)) (RL (13,14))) (RL (10,8))) (RN (RN (RL (5,1)) (RL (10,14))) (RL (6,14)))) (RN (RN (RN (RL (6,4)) (RL (5,3))) (RL (9,1))) (RN (RN (RL (9,8)) (RL (13,15))) (RL (6,2))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w0,w119,w3,w2],[1,2,4,5,3,13,21]),([w0,w3,w125,w1],[1,2,4,3,6,18,13])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w0,w48,w3,w1,w2],[1,6,7,5,4,2,8,10,3,17,15]),([w0,w3,w42,w1,w2],[1,2,12,4,5,14,13,16,15]),([w87,w0,w3,w1,w2],[3,1,4,2,14,6,8,13,22,0]),([w0,w38,w3,w1,w2],[1,3,11,2,4,14,7,20,15]),([w31,w0,w3,w1,w2],[6,1,4,7,5,13,3,14,19,0])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
noncomputable def s6_G5x0:=[([w0,w3,w1,w2],[1,2,3,6,7,15,5,14,8,9,13,16,0])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0x99909990999099909990999099909990
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0x28a828a828a828a828a828a828a828a8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s8_B s4_B s4_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 5 (rfl)
def s9_T : Nat := 0x9a9a90009a9a90009a9a90009a9a900
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8),(4,0,16)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xf0f00000f0f00000f0f00000f0f,4,[3,0,1]),(0xf000f000f000f000f000f000f000f,4,[4,0,1]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0,3,4]),(0x88888888888888888888888888888888,4,[3,4,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xcccccccccccccccccccccccccccccccc,5,[0,3,4,2]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,3,[1,2,4]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,3,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s3_B s3_L rfl,mkSlice (w:=1) s9_B s6_B s6_L rfl,mkSlice (w:=0) s9_B s1_B s1_L rfl,mkSlice (w:=0) s9_B s1_B s1_L rfl,mkSlice (w:=6) s9_B s2_B s2_L rfl,mkSlice (w:=3) s9_B s4_B s4_L rfl,mkSlice (w:=0) s9_B s7_B s7_L rfl,mkSlice (w:=2) s9_B s8_B s8_L rfl,mkSlice (w:=9) s9_B s5_B s5_L rfl,mkSlice (w:=17) s9_B s5_B s5_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,3),(1,2,3),(2,5,1)]))) (RL (0,[(2,1,3)]))) (RN (RL (2,[(2,0,1)])) (RL (0,[(0,2,3),(1,2,3),(3,1,5),(3,4,5)])))) (RN (RN (RN (RL (0,[])) (RL (1,[(1,0,1),(0,1,3)]))) (RL (0,[(0,1,3)]))) (RN (RL (0,[(0,0,2),(0,0,3)])) (RL (0,[(2,0,2),(1,2,3)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (3,[(2,0,1),(0,0,2)]))) (RL (5,[(2,0,2)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(3,0,1)])))) (RN (RN (RL (2,[(2,0,2)])) (RL (0,[(2,0,2)]))) (RN (RL (2,[(0,0,2)])) (RL (0,[(2,1,2),(0,4,0)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(0,1,2)]))) (RL (0,[(1,2,3),(3,1,4)]))) (RN (RL (4,[(2,0,1)])) (RL (4,[(0,0,1),(0,0,2)])))) (RN (RN (RL (0,[(1,2,3),(0,4,0)])) (RL (1,[(3,1,3)]))) (RN (RL (3,[(2,0,2)])) (RL (1,[(0,1,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,2,3),(3,4,0)]))) (RL (0,[(0,2,3),(1,2,3),(3,1,5)]))) (RN (RL (5,[(0,1,2)])) (RL (0,[(2,2,3)])))) (RN (RN (RL (6,[])) (RL (0,[(0,2,3),(1,2,3),(0,5,0),(3,1,5)]))) (RN (RL (0,[(1,2,3),(0,4,0),(3,1,4)])) (RL (0,[(2,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,1,2),(1,4,3)]))) (RL (0,[(1,2,3),(2,4,0),(3,1,4)]))) (RN (RL (4,[(2,0,2)])) (RL (4,[(0,0,1)])))) (RN (RN (RL (7,[])) (RL (0,[(3,1,3),(1,4,2)]))) (RN (RL (3,[(0,0,1),(2,0,2)])) (RL (0,[(2,0,3),(1,4,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (1,[(1,0,1),(0,1,2)]))) (RL (1,[(0,2,3)]))) (RN (RL (3,[(2,0,1)])) (RL (0,[(0,0,1)])))) (RN (RN (RL (3,[(0,0,2)])) (RL (0,[(0,2,3),(1,2,3),(0,5,0)]))) (RN (RL (0,[(0,2,3),(1,2,3)])) (RL (0,[(2,0,3)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (2,[(2,0,1),(0,0,2)]))) (RL (5,[(2,1,2)]))) (RN (RL (0,[(1,2,3),(0,4,1)])) (RL (0,[(1,2,3),(3,0,4)])))) (RN (RN (RL (2,[(0,0,1)])) (RL (0,[(0,2,3)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(2,0,3),(1,2,3)]))))) (RN (RN (RN (RN (RL (3,[(0,0,1)])) (RL (0,[(2,0,2),(1,4,3)]))) (RL (1,[(3,1,2)]))) (RN (RL (5,[(0,0,2)])) (RL (0,[(3,2,3)])))) (RN (RN (RL (2,[(0,0,1),(2,0,2)])) (RL (0,[(0,1,2)]))) (RN (RL (0,[(2,0,1)])) (RL (4,[(0,0,2)]))))))))
def s9_t : Tabs := (73,49,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RL (8,10)) (RL (27,3))) (RN (RL (11,9)) (RL (11,2)))) (RN (RN (RL (27,29)) (RL (13,1))) (RL (19,17)))) (RN (RN (RN (RL (16,18)) (RL (24,9))) (RL (11,3))) (RN (RN (RL (15,29)) (RL (24,28))) (RL (8,1))))) (RN (RN (RN (RN (RL (8,9)) (RL (15,7))) (RL (11,10))) (RN (RN (RL (23,29)) (RL (21,1))) (RL (15,31)))) (RN (RN (RN (RL (8,0)) (RL (8,4))) (RL (13,7))) (RN (RN (RL (21,5)) (RL (24,1))) (RL (21,17)))))) (RN (RN (RN (RN (RN (RL (8,12)) (RL (8,2))) (RL (13,5))) (RN (RN (RL (16,20)) (RL (16,4))) (RL (13,9)))) (RN (RN (RN (RL (16,17)) (RL (15,14))) (RL (21,20))) (RN (RN (RL (24,25)) (RL (24,0))) (RL (19,18))))) (RN (RN (RN (RN (RL (16,0)) (RL (24,17))) (RL (13,29))) (RN (RN (RL (21,29)) (RL (27,26))) (RL (24,26)))) (RN (RN (RN (RL (13,12)) (RL (23,22))) (RL (19,3))) (RN (RN (RL (27,31)) (RL (19,2))) (RL (23,31))))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w14,w16,w3,w135],[8,19,1,45,9,2,11,27]),([w85,w41,w14,w0],[14,8,62,28,2]),([w41,w14,w16,w24],[8,14,11,2,1,28,9,65])]
noncomputable def s9_D3:=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w14,w36,w8,w2,w4],[23,9,13,3,5,1,2,21,24,11,53,51]),([w14,w0,w50,w2,w4],[8,6,11,9,13,63,50]),([w10,w16,w8,w2,w4],[1,7,9,11,57,54,61]),([w16,w1,w50,w2,w4],[3,29,11,9,4,13,8,2,52]),([w16,w1,w130,w2,w4],[3,11,1,10,6,2,5,9,65,53,52]),([w41,w14,w16,w2,w4],[3,11,13,5,9,1,6,2,53,65,75,0]),([w86,w0,w8,w2,w4],[1,15,19,6,5,13,51,55])]
noncomputable def s9_G4x1:=[([w85,w14,w0,w3],[14,18,28,2,8,1,52,98,50,9,0]),([w10,w0,w50,w2,w4],[34,4,1,13,9,8,63,52,78]),([w14,w16,w3,w24],[2,16,8,1,12,14,96,52,11,57,0]),([w14,w16,w8,w2,w4],[9,11,13,3,5,1,57,2,53]),([w110,w16,w8,w2,w4],[1,29,11,9,57,54,61]),([w41,w14,w36,w2,w4],[3,23,13,5,9,1,6,2,21,24,11,53])]
noncomputable def s9_G4x2:=[([w36,w1,w50,w2,w4],[3,9,11,13,8,118,2,117]),([w0,w1,w213,w2,w4],[3,7,11,4,13,8,64,58]),([w14,w0,w3,w135,w11],[8,1,19,18,45,9,50,11,27,35,0]),([w52,w16,w1,w24],[65,16,2,14,19,12,1,27,52]),([w182,w1,w8,w2,w4],[3,7,11,4,13,53,2]),([w41,w14,w0,w24,w11],[8,14,11,2,1,28,9,23,62,63,0]),([w72,w0,w8,w2,w4],[1,23,19,6,5,11,50,55]),([w0,w132,w8,w2,w4],[9,1,22,21,8,5,11,3,52,50]),([w14,w13,w37,w3],[100,2,8,15,1,52,54,55]),([w41,w16,w1,w2,w4],[3,11,13,5,1,6,2,53,65,75])]
noncomputable def s9_D4:=(BN (BL s9_G4x0) (BN (BL s9_G4x1) (BL s9_G4x2)))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x2 : K true s9_T s9_t 3 s9_D3 s9_G4x2 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LN (LL s9_B s9_W s9_I3 s9_C4x1) (LL s9_B s9_W s9_I3 s9_C4x2)))
noncomputable def s9_G5x0:=[([w0,w1,w8,w2,w4,w229],[3,7,11,24,8,6,1,15,2,53,4,64,54]),([w0,w1,w50,w8,w2,w4],[3,7,11,4,13,8,69,64,52]),([w101,w0,w1,w8,w2,w4],[3,7,11,4,13,8,53,57,23,15,2,52,0]),([w17,w0,w1,w8,w2,w11],[13,22,17,9,11,4,14,5,50,55,2,51,67]),([w16,w0,w1,w8,w2,w4],[7,11,13,4,1,9,52,3,2,57,53,0]),([w9,w0,w62,w8,w2,w4],[25,1,4,15,51,13,23,3,55]),([w17,w0,w3,w1,w95],[52,1,15,2,18,7,50,17,16,26,6,30,53,55]),([w36,w1,w8,w2,w4,w11],[8,9,11,13,3,71,52,2,66,57,54,55,0]),([w0,w1,w50,w2,w4,w11],[3,9,11,13,8,63,6,2,78,59,0]),([w14,w16,w3,w2,w4],[52,10,5,12,20,2,80,1,61,9,57,53,50,54,51,0]),([w0,w1,w130,w2,w4,w11],[3,1,10,6,2,62,11,8,9,15,53,51,52,55,0]),([w86,w0,w3,w1,w2,w4],[3,1,2,7,31,6,5,20,15,19,51,56,0])]
noncomputable def s9_G5x1:=[([w9,w12,w0,w8,w4],[86,4,25,1,7,15,9,51,11,21,3,14,50,119]),([w0,w1,w8,w2,w80,w4],[3,4,13,21,8,6,5,23,2,53,7,64,52]),([w0,w128,w8,w2],[50,6,11,53,7,51,4,1,17,55]),([w0,w60,w8,w4],[51,3,1,13,4,53,50,7,17,55])]
noncomputable def s9_G5x2:=[([w14,w36,w3,w1,w2,w4],[18,15,3,1,71,52,5,53,83,55,66,0]),([w17,w35,w0,w8,w2],[85,7,17,5,4,23,9,50,13,24,6,14,51,122]),([w41,w14,w0,w2,w4,w11],[8,6,11,13,1,9,2,62,51,76,0]),([w9,w0,w3,w1,w66],[54,1,18,10,15,51,25,3,16,31,19,8,53,55,52]),([w56,w0,w3,w1,w11],[52,1,2,7,12,18,50,17,27,16,21,26,14,44]),([w36,w3,w61,w2,w4],[66,52,5,2,12,54,19,3,21,51,55]),([w10,w16,w3,w1,w2,w4],[1,2,57,17,54,10,52,61,0]),([w36,w3,w1,w24,w11],[66,52,2,16,14,18,19,27,12,21,29,33]),([w52,w16,w1,w2,w4],[52,5,10,3,27,32,1,16,2,6,20,12,54,53,65,75,0])]
noncomputable def s9_G5x3:=[([w32,w0,w8,w2,w4],[25,1,23,4,13,7,9,3,51,14,53,11,50]),([w74,w0,w8,w2,w4],[17,5,7,13,4,23,9,6,50,14,53,51]),([w9,w35,w0,w8,w2,w4],[1,25,9,15,13,3,51,14,23,50,0]),([w70,w0,w8,w2,w4],[73,4,1,50,51,15,8,52,13]),([w16,w1,w8,w2,w4],[57,1,13,3,9,11,29,4,54,53,2,60,61,0]),([w10,w0,w8,w2,w4,w11],[1,9,8,13,51,22,54,50,53,70,0]),([w9,w0,w1,w8,w4,w11],[11,8,25,9,13,7,14,1,51,55,2,50,68])]
noncomputable def s9_G5x4:=[([w14,w36,w3,w2,w4],[52,10,5,15,18,2,83,1,50,54,51,53,55,66,71,0]),([w0,w1,w8,w2,w216,w4],[3,4,13,21,8,6,23,53,50,2,34,7,52]),([w52,w0,w1,w24,w11],[62,14,16,52,2,19,12,27,35,34,33,79,0]),([w17,w12,w0,w8,w2,w4],[1,9,23,17,11,5,6,50,14,13,51,0]),([w52,w0,w61,w2,w4],[62,54,2,6,19,53,69]),([w13,w37,w3,w1,w11],[57,54,3,2,16,1,19,29,18,6,30,15,55,0]),([w85,w0,w3,w1,w11],[52,28,2,16,14,12,33,1,19,46,50,27,0])]
noncomputable def s9_G5x5:=[([w17,w14,w0,w3,w2],[67,54,26,17,6,52,14,5,50,51,55]),([w16,w3,w1,w24,w11],[57,52,2,16,14,95,1,18,11,47,0]),([w16,w1,w8,w2,w4,w11],[8,9,11,13,3,57,2,61,52,55,54,0]),([w0,w3,w1,w132,w2,w4],[1,2,22,21,54,8,50,5,10,58,59,51,0]),([w0,w1,w50,w2,w4],[63,8,13,6,9,1,11,34,4,56,69,78,0]),([w14,w16,w3,w1,w2,w4],[1,12,20,57,52,5,80,61,53,0]),([w146,w0,w1,w8,w2,w4],[3,7,11,4,13,8,63,23,15,2,58,55,0]),([w102,w0,w1,w8,w2,w11],[3,13,4,11,8,50,5,53,6,10,28,51,55]),([w14,w0,w8,w2,w4,w11],[8,6,9,50,52,51,2,54,53,0]),([w110,w16,w3,w1,w2,w4],[1,29,57,17,2,54,61,10,0]),([w57,w0,w1,w8,w4,w11],[3,22,7,13,11,51,1,53,2,28,50,55]),([w16,w3,w61,w2,w4],[57,1,8,27,2,54,16,29,19,4,10,52])]
noncomputable def s9_G5x6:=[([w14,w0,w3,w24,w11],[8,1,2,16,12,52,14,18,50,35,88,11,0]),([w46,w0,w8,w2,w4],[72,7,4,1,51,23,11,54,50]),([w14,w13,w0,w3,w4],[99,52,2,1,54,22,3,51,55,0]),([w14,w37,w0,w3,w2],[113,54,2,1,52,8,6,50,114,55,0]),([w72,w0,w3,w1,w2,w4],[3,26,1,10,6,5,4,12,18,19,50,56,0]),([w0,w1,w8,w2,w4,w82],[3,7,11,24,8,6,1,15,2,53,4,64,54]),([w9,w14,w0,w3,w4],[68,52,2,1,54,21,23,3,14,50,51,55]),([w17,w0,w77,w8,w2,w4],[17,7,23,1,50,11,13,6,54,55]),([w41,w0,w1,w2,w4,w11],[3,11,13,8,76,1,2,6,62,53,63,55,0])]
noncomputable def s9_D5:=(BN (BN (BN (BL s9_G5x0) (BL s9_G5x1)) (BN (BL s9_G5x2) (BL s9_G5x3))) (BN (BN (BL s9_G5x4) (BL s9_G5x5)) (BL s9_G5x6)))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x3 : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x4 : K true s9_T s9_t 4 s9_D4 s9_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x5 : K true s9_T s9_t 4 s9_D4 s9_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x6 : K true s9_T s9_t 4 s9_D4 s9_G5x6 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LL s9_B s9_W s9_I4 s9_C5x1)) (LN (LL s9_B s9_W s9_I4 s9_C5x2) (LL s9_B s9_W s9_I4 s9_C5x3))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x4) (LL s9_B s9_W s9_I4 s9_C5x5)) (LL s9_B s9_W s9_I4 s9_C5x6)))
noncomputable def s9_G6x0:=[([w32,w0,w3,w1,w2,w4],[51,53,4,7,15,12,1,25,3,14,2,50,54,0]),([w91,w0,w3,w1,w2,w4],[54,51,1,2,7,24,4,16,8,38,21,10,58,59]),([w74,w0,w3,w1,w2,w4],[50,12,53,7,4,1,20,17,6,14,2,5,51,52,0]),([w56,w0,w3,w1,w2,w4],[50,5,17,26,7,21,4,10,14,24,51,44,16,58,59,0]),([w17,w0,w1,w8,w2,w4],[50,11,5,17,55,9,23,22,14,4,2,51,53,0]),([w9,w0,w3,w1,w2,w96,w4],[25,31,1,2,15,3,7,14,5,10,52,54,49,9,61]),([w70,w0,w3,w1,w2,w4],[51,20,1,8,2,17,21,50,7,73,15,4,38,5,10,58,0]),([w0,w3,w1,w2,w66],[53,51,3,4,12,8,1,10,16,54,56,50,115,0]),([w0,w3,w1,w95,w4],[53,50,22,12,3,52,7,2,16,1,91,51,0]),([w0,w3,w1,w24,w11],[50,79,16,19,21,2,7,52,14,1,18,11,33,0]),([w16,w3,w1,w2,w4,w11],[52,5,10,3,20,12,60,2,57,1,8,9,61,51,56,0]),([w90,w0,w3,w1,w2,w4],[54,51,1,2,15,7,4,16,32,3,19,24,58,59])]
noncomputable def s9_G6x1:=[([w9,w0,w3,w1,w62,w2,w4],[25,15,1,4,31,51,52,8,18,0]),([w9,w35,w0,w3,w1,w2,w4],[1,25,2,15,3,7,20,14,51,68,52,54,0]),([w17,w0,w3,w1,w2,w80,w4],[17,26,5,10,18,6,4,14,52,3,9,54,51]),([w0,w188,w1,w2,w4],[55,51,3,12,50,5,53,6,58]),([w0,w3,w61,w2,w4],[51,69,19,2,50,1,6,10,52,7,4,5,56,54,59])]
noncomputable def s9_G6x2:=[([w57,w0,w1,w8,w2,w4],[53,3,4,22,7,15,51,55,2,1,28,13,50,0]),([w52,w0,w1,w2,w4,w11],[52,10,1,19,32,27,6,16,2,20,12,76,8,62,60,53,51,55,0])]
noncomputable def s9_G6x3:=[([w0,w3,w60,w1,w4],[53,51,3,7,15,50,4,12,1,17,2,0]),([w9,w12,w0,w3,w1,w4],[68,4,1,15,25,31,3,7,10,18,12,14,51,21,116,52,54,0]),([w17,w0,w3,w1,w2,w6,w4],[1,2,18,6,4,5,52,14,17,16,50,51,10,53]),([w21,w9,w0,w3,w1,w4],[54,1,2,51,3,12,15,25,4,32,16,18,7,31,19,24,87,55,52]),([w0,w1,w133,w2,w4],[55,51,3,11,50,5,53,6,58]),([w14,w0,w3,w2,w4,w11],[52,10,5,8,20,12,6,84,2,1,50,9,51,54,53,0]),([w0,w3,w1,w2,w95,w4],[52,53,3,51,22,5,9,2,50,58]),([w10,w0,w3,w1,w2,w4,w11],[1,8,2,51,17,10,52,54,50,53,22,56,81,0]),([w0,w3,w1,w2,w4,w99],[54,53,7,6,1,8,2,50,9,5,51,52]),([w9,w0,w3,w1,w2,w4,w82],[25,31,1,2,15,3,7,14,54,6,9,52,50]),([w0,w3,w1,w2,w4,w82],[54,1,2,7,3,6,121,10,5,12,24,8,9,15,52,50,53,0])]
noncomputable def s9_G6x4:=[([w0,w3,w1,w128,w2],[53,50,6,12,4,51,7,1,17,2,56,0]),([w0,w42,w8,w2,w4],[51,8,13,1,50,6,4,73,7,2,52,112,53,0]),([w12,w0,w8,w2,w4],[51,3,1,13,53,4,9,23,6,50,5,11,52,86,0]),([w35,w0,w8,w2,w4],[50,6,5,11,53,7,9,3,13,51,1,54,85,0]),([w0,w1,w8,w2,w4,w11],[50,8,1,11,6,9,13,51,55,2,54,60,53,0]),([w17,w35,w0,w3,w1,w2],[67,7,1,18,6,26,4,15,2,17,20,14,5,50,24,108,54,52,0])]
noncomputable def s9_G6x5:=[([w9,w0,w3,w1,w6,w4],[52,51,15,18,3,1,2,16,5,14,24,12,19,10,53]),([w13,w0,w3,w1,w4,w11],[52,2,1,51,6,16,20,27,7,3,18,30,54,55,0]),([w9,w0,w3,w1,w4,w11],[52,25,2,7,16,32,3,1,20,51,14,106,50,8,55,68,0]),([w0,w3,w1,w2,w80,w4],[52,5,10,4,3,6,107,2,1,21,20,8,9,18,54,50,53,0]),([w52,w0,w1,w2,w4],[55,2,12,53,3,21,6,10,24,52,58,51,62,54]),([w0,w3,w1,w2,w94,w4],[52,53,4,3,22,5,10,1,51,9,50,54]),([w0,w3,w1,w2,w220,w4],[52,50,5,4,3,2,16,12,19,36,32,60,53,54,56]),([w36,w3,w1,w2,w4,w11],[52,5,10,19,20,12,101,2,1,71,8,51,9,66,60,55,0])]
noncomputable def s9_G6x6:=[([w17,w12,w0,w3,w1,w2,w4],[1,18,10,6,4,5,17,12,14,50,67,54,52,0]),([w16,w3,w1,w2,w4],[60,2,29,4,1,12,20,57,54,5,10,61,53,9,50,51,0]),([w17,w0,w3,w1,w77,w2,w4],[17,18,5,7,26,50,54,22,15,0]),([w102,w0,w1,w8,w2,w4],[53,3,7,4,23,50,19,55,6,10,5,28,11,51,0]),([w13,w37,w3,w1,w2,w4],[57,1,2,16,3,29,74,54,52,19,37,30,36,5,10,60,0]),([w17,w68,w0,w3,w1,w2],[52,5,10,50,18,20,6,17,7,27,16,15,26,4,30,21,87,54,55])]
noncomputable def s9_G6x7:=[([w22,w0,w8,w2,w4],[51,13,3,1,50,23,4,70,8,26,19,7,102]),([w10,w0,w8,w2,w4],[53,70,7,4,9,1,11,51,8,13,21,24,22,50,54,0]),([w0,w190,w1,w2,w4],[55,51,20,3,1,50,53,6,58]),([w0,w1,w134,w2,w4],[55,51,3,1,11,50,53,6,58]),([w0,w92,w1,w2,w4],[50,11,70,5,2,7,4,13,59,3,1,6,10]),([w0,w23,w8,w2,w4],[50,22,11,5,3,51,7,72,4,10,54,82,53,0]),([w9,w0,w1,w8,w2,w4],[51,13,1,25,55,9,15,8,14,7,2,50,53,0])]
noncomputable def s9_G6x8:=[([w9,w0,w3,w1,w2,w4,w51],[1,25,10,15,8,7,54,3,16,51,50,14,2,53]),([w0,w3,w61,w2,w4,w11],[52,50,6,10,19,69,2,51,9,54,53,0]),([w17,w0,w3,w1,w2,w51],[54,50,18,15,6,17,10,5,16,14,21,20,30,2,53]),([w14,w0,w3,w1,w2,w4,w11],[8,1,6,12,20,51,52,84,50,54,53,0]),([w17,w0,w3,w1,w55,w2,w4],[17,26,5,10,18,6,4,14,1,2,54,52,48,9,57])]
noncomputable def s9_G6x9:=[([w46,w0,w3,w1,w2,w4],[51,1,24,4,2,17,18,7,22,50,72,40,10,12,58,0]),([w14,w0,w3,w2,w4],[53,3,18,2,6,1,52,10,12,5,51,54,59,0]),([w178,w0,w3,w1,w2,w4],[52,50,5,18,2,4,7,16,6,30,21,27,58,59]),([w101,w0,w3,w1,w2,w4],[52,5,10,4,3,120,54,7,20,53,18,15,1,8,9,12,64,60,0]),([w37,w0,w3,w1,w2,w11],[54,2,1,50,3,5,4,12,16,32,6,15,19,55,52,0]),([w17,w0,w3,w1,w2,w11],[54,17,2,4,27,6,12,5,16,10,50,14,109,51,22,55,67,0]),([w179,w0,w3,w1,w2,w4],[52,50,5,10,4,21,7,16,22,40,2,24,58,59]),([w16,w0,w3,w1,w2,w4],[52,4,5,10,7,12,60,2,1,20,54,3,9,57,53,0]),([w0,w3,w1,w2,w4,w231],[54,51,1,2,6,7,16,20,30,37,27,10,60,52,56,59]),([w0,w3,w1,w2,w4,w66],[54,53,3,51,6,8,10,1,9,50,58])]
noncomputable def s9_D6:=(BN (BN (BN (BN (BL s9_G6x0) (BL s9_G6x1)) (BL s9_G6x2)) (BN (BL s9_G6x3) (BL s9_G6x4))) (BN (BN (BL s9_G6x5) (BL s9_G6x6)) (BN (BL s9_G6x7) (BN (BL s9_G6x8) (BL s9_G6x9)))))
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x1 : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := rfl
theorem s9_C6x2 : K true s9_T s9_t 5 s9_D5 s9_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x3 : K true s9_T s9_t 5 s9_D5 s9_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x4 : K true s9_T s9_t 5 s9_D5 s9_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x5 : K true s9_T s9_t 5 s9_D5 s9_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x6 : K true s9_T s9_t 5 s9_D5 s9_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x7 : K true s9_T s9_t 5 s9_D5 s9_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x8 : K true s9_T s9_t 5 s9_D5 s9_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x9 : K true s9_T s9_t 5 s9_D5 s9_G6x9 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x0) (LL s9_B s9_W s9_I5 s9_C6x1)) (LL s9_B s9_W s9_I5 s9_C6x2)) (LN (LL s9_B s9_W s9_I5 s9_C6x3) (LL s9_B s9_W s9_I5 s9_C6x4))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x5) (LL s9_B s9_W s9_I5 s9_C6x6)) (LN (LL s9_B s9_W s9_I5 s9_C6x7) (LN (LL s9_B s9_W s9_I5 s9_C6x8) (LL s9_B s9_W s9_I5 s9_C6x9)))))
noncomputable def s9_G7x0:=[([w13,w0,w3,w1,w2,w4],[51,20,17,2,56,5,7,6,55,26,10,3,30,4,9,74,50,0]),([w9,w0,w3,w1,w2,w4],[25,2,4,1,31,56,94,15,7,51,20,8,52,14,9,53,50,0]),([w12,w0,w3,w1,w2,w4],[51,53,3,1,4,18,6,15,10,12,50,2,17,5,41,89,0]),([w30,w0,w3,w1,w2,w4],[50,8,18,51,82,1,24,10,4,2,19,7,9,43,12,54,56,53,0]),([w35,w0,w3,w1,w2,w4],[50,53,6,12,5,7,17,3,2,20,51,10,43,92,0]),([w0,w3,w1,w24,w2,w4],[50,14,28,26,51,16,93,17,2,18,7,15,4,12,20,56,0]),([w0,w3,w42,w1,w2,w4],[51,8,20,97,50,1,17,31,4,10,21,7,5,2,39,56,53,0]),([w21,w0,w3,w1,w2,w4],[51,8,1,10,104,2,6,54,4,15,20,19,9,5,12,33,50,56,77,0])]
noncomputable def s9_G7x1:=[([w0,w1,w8,w2,w4],[3,7,11,4,13,8,1,51,9,55,6,5,50,58,56,53,0]),([w68,w0,w3,w1,w2,w4],[50,6,5,2,105,10,19,52,7,18,12,8,9,1,20,33,51,56,77,0]),([w0,w3,w1,w2,w4,w51],[50,53,6,12,5,3,7,15,10,1,54,9,42,2,20,51,0]),([w105,w0,w3,w1,w2,w4],[51,22,15,19,50,1,2,16,53,7,10,110,21,4,5,41,20,52,56,58,0]),([w22,w0,w3,w1,w2,w4],[51,15,50,12,103,56,1,8,3,2,6,5,0]),([w10,w0,w3,w1,w2,w4],[53,7,24,1,56,2,20,8,22,17,21,10,12,51,50,81,0]),([w37,w0,w3,w1,w2,w4],[50,12,25,2,16,56,1,3,4,55,6,19,29,74,10,51,0]),([w17,w0,w3,w1,w2,w4],[17,2,7,5,56,111,18,4,50,10,26,12,22,54,14,9,53,51,0]),([w0,w3,w1,w2,w6,w4],[51,53,3,1,4,18,6,2,12,52,9,5,39,10,50,0]),([w0,w3,w23,w1,w2,w4],[50,22,12,90,51,1,19,26,24,17,2,7,4,10,42,56,53,0]),([w0,w3,w1,w2,w4,w11],[3,1,2,77,54,6,20,51,10,50,8,12,5,19,56,9,53,52,0])]
noncomputable def s9_D7:=(BN (BL s9_G7x0) (BL s9_G7x1))
set_option maxHeartbeats 0 in theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x1 : K true s9_T s9_t 6 s9_D6 s9_G7x1 = true := rfl
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LN (LL s9_B s9_W s9_I6 s9_C7x0) (LL s9_B s9_W s9_I6 s9_C7x1))
noncomputable def s9_G8x0:=[([w0,w3,w1,w2,w4],[3,1,2,7,4,58,12,20,6,5,10,8,56,19,9,0])]
noncomputable def s9_D8:=(BL s9_G8x0)
theorem s9_C8x0 : K true s9_T s9_t 7 s9_D7 s9_G8x0 = true := rfl
theorem s9_I8 : LevelNT true s9_T 8 s9_D8 := (LL s9_B s9_W s9_I7 s9_C8x0)
theorem s9_L : LowN true s9_R s9_T 9 := lowSearchT s9_B s9_I8 48 (rfl)
def s10_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,8,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D0 : BTree StP := BL []
theorem s10_I0 : LevelNT true s10_T 0 s10_D0 := levelEmpty
noncomputable def s10_G1x0:=[([w0,w48],[1,3,2])]
noncomputable def s10_D1:=(BL s10_G1x0)
theorem s10_C1x0 : K true s10_T s10_t 0 s10_D0 s10_G1x0 = true := rfl
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := (LL s10_B s10_W s10_I0 s10_C1x0)
noncomputable def s10_G2x0:=[([w0,w48,w1],[1,6,3,2,5]),([w71,w0,w3],[1,4,0]),([w31,w0,w1],[1,6,0]),([w0,w48],[1,8,2,3]),([w0,w48,w3],[1,4,7,5,2])]
noncomputable def s10_D2:=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0:=[([w0,w3,w1],[1,2,5,4,6,3,7,0])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 63 (rfl)
def s11_T : Nat := 0x28dc28dc28dc28dc28dc28dc28dc28dc
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s11_B s2_B s2_L rfl,mkSlice (w:=0) s11_B s1_B s1_L rfl,mkSlice (w:=1) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2)]))) (RL (1,[(0,0,1)]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,1),(2,0,2)]))) (RL (1,[(0,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(3,1,2)]))) (RL (0,[(2,0,2)]))) (RN (RL (2,[(0,1,2)])) (RL (0,[(2,0,1)])))))
def s11_t : Tabs := (11,21,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (2,10)) (RL (3,5))) (RL (13,9))) (RN (RN (RL (4,0)) (RL (3,9))) (RL (13,15)))) (RN (RN (RN (RL (11,10)) (RL (11,14))) (RL (3,1))) (RN (RL (7,5)) (RL (13,12))))) (RN (RN (RN (RN (RL (4,5)) (RL (7,15))) (RL (11,9))) (RN (RL (13,5)) (RL (13,8)))) (RN (RN (RN (RL (2,0)) (RL (13,1))) (RL (4,12))) (RN (RL (11,15)) (RL (2,1)))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D1 : BTree StP := BL []
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := levelEmpty
noncomputable def s11_G2x0:=[([w26,w27,w8],[2,6,4,3,14,9])]
noncomputable def s11_D2:=(BL s11_G2x0)
theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
noncomputable def s11_G3x0:=[([w57,w88,w3,w1],[2,3,6,1,7,9,8]),([w88,w3,w1,w63],[2,3,11,1,6,7]),([w31,w0,w3,w27],[2,6,1,5,14,7,16,4]),([w59,w3,w1,w63],[16,3,2,1,6,7]),([w10,w26,w8,w2],[2,3,1,4,6,23,22,32,0]),([w0,w3,w1,w214],[4,2,3,1,6,7]),([w26,w3,w1,w27],[5,6,3,16,2,14,4,0]),([w0,w3,w27,w8],[2,1,7,5,3,14,4,9,23,0]),([w22,w3,w1,w27],[16,3,6,7,14]),([w57,w59,w3,w1],[2,3,6,1,7,17,8]),([w177,w3,w1,w2],[4,2,1,6,7,22])]
noncomputable def s11_D3:=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0:=[([w88,w3,w1,w8,w2],[1,6,3,2,17,7,8,11,9,26,0]),([w26,w0,w1,w8,w2],[6,1,4,8,7,3,17,23,22,29,0]),([w0,w3,w92,w1,w2],[3,5,8,1,12,26,6,4]),([w0,w3,w124,w1,w2],[3,2,8,5,1,6,4]),([w10,w26,w3,w1,w2],[1,6,3,5,2,4,14,23,22,0]),([w0,w119,w3,w1,w2],[3,2,4,1,7,5,10,9,20,23,24]),([w164,w0,w3,w1,w2],[1,6,4,3,5,8,2,7,9,11]),([w155,w0,w3,w1,w2],[1,6,2,3,4,7,11,9,26,24,0]),([w59,w0,w3,w1,w2],[7,1,6,4,5,8,2]),([w173,w0,w3,w1,w2],[11,1,18,5,8,4,3,6]),([w22,w13,w3,w1,w2],[7,10,2,5,3,12,19,1,24,22]),([w10,w0,w3,w1,w27],[4,1,6,11,5,25,7,24,0])]
noncomputable def s11_G4x1:=[([w59,w3,w1,w2],[16,13,3,2,5,8,1,6]),([w0,w3,w1,w209,w2],[4,2,6,1,7,19,9,5,24,22]),([w0,w3,w1,w63,w8],[2,3,1,7,8,17,4,5,23,24,0]),([w31,w22,w0,w3,w2],[6,1,5,4,8,11,22,7,2,23]),([w22,w0,w3,w8,w2],[1,6,7,3,5,2,8,9,4,26,22,30]),([w10,w0,w3,w8,w2],[1,8,2,7,5,6,3,4,23,22,27,0]),([w169,w0,w3,w1,w2],[7,3,2,1,12,4,5]),([w0,w3,w1,w206,w2],[4,2,3,1,6,7,5]),([w10,w31,w0,w3,w2],[1,6,11,4,5,9,3,8,7,22,0])]
noncomputable def s11_G4x2:=[([w0,w3,w1,w129,w2],[2,3,4,1,6,7,5]),([w31,w0,w3,w42,w2],[3,2,8,1,5,4,7,15,10,6,23,24]),([w31,w0,w1,w8,w2],[3,6,2,1,11,23,16,10]),([w59,w3,w1,w8,w2],[1,6,3,2,17,7,8,16,5,22,0])]
noncomputable def s11_G4x3:=[([w174,w0,w3,w1,w2],[13,4,3,2,5,15,9,6,12,1]),([w166,w0,w3,w1,w2],[2,3,4,1,15,7,13,9,6,10,8,5]),([w70,w0,w3,w1,w2],[11,1,5,4,25,12,2,7]),([w165,w0,w3,w1,w2],[5,9,4,2,3,15,10,6,7,1,12]),([w45,w0,w3,w1,w2],[10,4,5,2,6,1,3,9,14,7,25]),([w0,w3,w1,w27],[2,4,13,5,1,25,15,23,27,0]),([w0,w3,w197,w1,w2],[2,3,5,8,12,1,4]),([w172,w0,w3,w1,w2],[5,8,4,1,11,18,2,12]),([w32,w0,w3,w1,w2],[11,1,6,5,4,2,3,19,7,22,24]),([w10,w0,w3,w1,w94],[4,11,5,2,1,3,9,25,14,7]),([w26,w13,w3,w1,w2],[5,9,4,2,3,1,8,12,23,22,24])]
noncomputable def s11_G4x4:=[([w0,w3,w1,w63],[2,3,4,13,5,8,1,23,22]),([w156,w0,w3,w1,w2],[2,3,4,1,6,7,10,9,22,28,0]),([w0,w3,w192,w1,w2],[2,3,5,8,6,1,4]),([w0,w3,w195,w1,w2],[4,2,3,5,8,21,6,1,22,23]),([w57,w0,w3,w1,w8],[3,2,1,7,8,28,17,10,9,0]),([w116,w0,w3,w1,w2],[2,3,10,7,5,1,6,20,22,24]),([w0,w3,w125,w1,w2],[4,2,3,5,8,10,1])]
noncomputable def s11_G4x5:=[([w0,w3,w1,w27,w2],[4,13,2,5,15,27,14,1]),([w12,w0,w3,w42,w1],[2,4,3,13,10,24,6,12]),([w0,w3,w1,w133,w2],[2,3,5,8,1,28,4]),([w12,w31,w0,w3,w2],[2,3,4,10,5,9,1,7,24]),([w0,w3,w194,w1,w2],[4,3,1,12,9,11,14,6,17,5,23,22]),([w12,w0,w3,w8,w2],[2,3,5,7,8,13,1,4,24,23,31]),([w0,w3,w1,w63,w2],[4,13,2,3,5,8,1]),([w0,w3,w42,w8,w2],[2,7,15,13,5,3,4,1,9,6,25,24]),([w10,w22,w3,w1,w2],[4,1,6,7,11,22,3,0])]
noncomputable def s11_D4:=(BN (BN (BL s11_G4x0) (BL s11_G4x1)) (BN (BN (BL s11_G4x2) (BN (BL s11_G4x3) (BL s11_G4x4))) (BL s11_G4x5)))
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x1 : K true s11_T s11_t 3 s11_D3 s11_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x2 : K true s11_T s11_t 3 s11_D3 s11_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x3 : K true s11_T s11_t 3 s11_D3 s11_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x4 : K true s11_T s11_t 3 s11_D3 s11_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x5 : K true s11_T s11_t 3 s11_D3 s11_G4x5 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LN (LN (LL s11_B s11_W s11_I3 s11_C4x0) (LL s11_B s11_W s11_I3 s11_C4x1)) (LN (LN (LL s11_B s11_W s11_I3 s11_C4x2) (LN (LL s11_B s11_W s11_I3 s11_C4x3) (LL s11_B s11_W s11_I3 s11_C4x4))) (LL s11_B s11_W s11_I3 s11_C4x5)))
noncomputable def s11_G5x0:=[([w26,w0,w3,w1,w2],[5,1,6,9,4,3,23,22,8,29,0]),([w0,w3,w42,w1,w2],[2,4,13,3,5,1,15,24,25,28,6,0]),([w0,w3,w1,w8,w2],[3,1,2,6,7,8,23,22,4,13,24,0]),([w13,w0,w3,w1,w2],[4,5,8,10,2,12,1,22,7,24,23,0]),([w87,w0,w3,w1,w2],[2,5,9,3,11,1,15,23,18,7,24,4,22,0]),([w22,w0,w3,w1,w2],[4,1,6,7,3,5,22,10,30,2,26,0]),([w10,w0,w3,w1,w2],[4,1,6,10,5,2,22,7,27,3,23,24,0]),([w31,w0,w3,w1,w2],[3,2,1,6,11,8,23,7,4,10,22,24,0]),([w12,w0,w3,w1,w2],[2,3,4,10,5,12,18,7,24,31,1,23,0])]
noncomputable def s11_D5:=(BL s11_G5x0)
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
noncomputable def s11_G6x0:=[([w0,w3,w1,w2],[2,3,4,5,8,1,6,7,24,23,22,0])]
noncomputable def s11_D6:=(BL s11_G6x0)
theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LL s11_B s11_W s11_I5 s11_C6x0)
theorem s11_L : LowN true s11_R s11_T 7 := lowSearchT s11_B s11_I6 5 (rfl)
def s12_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,7,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D0 : BTree StP := BL []
theorem s12_I0 : LevelNT true s12_T 0 s12_D0 := levelEmpty
noncomputable def s12_G1x0:=[([w124,w1],[1,3]),([w3,w129],[1,3,2])]
noncomputable def s12_D1:=(BL s12_G1x0)
theorem s12_C1x0 : K true s12_T s12_t 0 s12_D0 s12_G1x0 = true := rfl
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := (LL s12_B s12_W s12_I0 s12_C1x0)
noncomputable def s12_G2x0:=[([w10,w3,w1],[2,3,1,5,0]),([w3,w1,w211],[2,3,4]),([w3,w53,w1],[4,5,2]),([w26,w3,w1],[4,5,3,1,0])]
noncomputable def s12_D2:=(BL s12_G2x0)
set_option maxHeartbeats 0 in theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0:=[([w0,w3,w1],[1,2,6,4,7,0])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 63 (rfl)
def s13_T : Nat := 0x3cec3cec3cec3cec3cec3cec3cec3cec
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s13_B s4_B s4_L rfl,mkSlice (w:=0) s13_B s10_B s10_L rfl,mkSlice (w:=4) s13_B s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(3,3,1)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,2)]))) (RL (0,[(0,0,2)]))))
def s13_t : Tabs := (6,13,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (5,4)) (RL (2,8))) (RN (RL (12,4)) (RL (12,8)))) (RN (RN (RL (5,1)) (RL (7,14))) (RL (6,14)))) (RN (RN (RN (RL (2,0)) (RL (10,9))) (RL (10,8))) (RN (RN (RL (10,14)) (RL (10,0))) (RL (2,1))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w0,w3,w201,w2],[2,1,5,3,4,8,6,18])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0:=[([w0,w3,w1,w2,w223],[1,4,3,6,7,10,11,9,2,5,15,14]),([w87,w0,w3,w1,w2],[3,1,13,2,7,6,5,8,11,4,12,14,15]),([w0,w38,w3,w1,w2],[1,4,3,2,5,8,6,7,9,17,14]),([w20,w0,w3,w1,w2],[3,1,4,6,5,2,7,10,12,19,14,16,0])]
noncomputable def s13_D4:=(BL s13_G4x0)
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
noncomputable def s13_G5x0:=[([w0,w3,w1,w2],[1,2,3,4,5,15,16,6,7,14,0])]
noncomputable def s13_D5:=(BL s13_G5x0)
theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 5 (rfl)
def s14_T : Nat := 0x88828882888288828882888288828882
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s1_B s1_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 5 (rfl)
def s15_T : Nat := 0xaa0b9b00aa0b9b00aa0b9b00aa0b9b0
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[3,0,1,4]),(0x33330000333300003333000033330000,4,[0,2,3]),(0x88888888888888888888888888888888,4,[2,3,4]),(0xf0f00000f0f00000f0f00000f0f,4,[3,0,1]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0xcccc0000cccc0000cccc0000cccc0000,4,[0,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s11_B s11_L rfl,mkSlice (w:=1) s15_B s13_B s13_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,mkSlice (w:=16) s15_B s2_B s2_L rfl,mkSlice (w:=3) s15_B s4_B s4_L rfl,mkSlice (w:=0) s15_B s1_B s1_L rfl,mkSlice (w:=9) s15_B s12_B s12_L rfl,mkSlice (w:=2) s15_B s8_B s8_L rfl,mkSlice (w:=18) s15_B s2_B s2_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,1,2),(0,4,3)]))) (RN (RL (0,[(0,0,1),(0,0,2)])) (RL (0,[(2,0,2)])))) (RN (RN (RL (7,[])) (RL (0,[(0,1,3)]))) (RN (RL (1,[(0,1,3)])) (RL (0,[(2,0,1)]))))) (RN (RN (RN (RL (8,[])) (RL (5,[(0,0,2)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(3,0,2),(1,4,1)])))) (RN (RN (RL (3,[(0,0,2)])) (RL (1,[(1,0,3),(2,1,3)]))) (RL (2,[(2,0,1)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(2,2,3),(0,0,4)]))) (RN (RL (4,[(2,1,2)])) (RL (1,[(1,0,3),(0,1,3)])))) (RN (RN (RL (3,[(2,0,2)])) (RL (0,[(1,1,2)]))) (RL (1,[(2,1,3),(3,4,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,2)]))) (RN (RL (0,[(0,0,2),(3,1,2)])) (RL (1,[(1,0,1)])))) (RN (RN (RL (3,[(2,0,1)])) (RL (2,[(1,2,3),(0,4,0)]))) (RL (0,[(3,1,2),(3,4,3)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(2,1,3)]))) (RN (RL (1,[(3,1,3)])) (RL (0,[(0,0,2)])))) (RN (RN (RL (6,[(1,0,2)])) (RL (0,[(3,1,2),(3,4,0)]))) (RL (0,[(3,1,2)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(0,1,3),(3,4,2)]))) (RN (RL (4,[(0,1,2)])) (RL (0,[(0,0,2),(2,4,1)])))) (RN (RN (RL (2,[(0,0,1)])) (RL (0,[(3,1,3)]))) (RL (0,[(2,0,2),(3,4,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(1,1,3)]))) (RN (RL (0,[(1,1,2),(0,4,0)])) (RL (0,[(2,0,1),(3,4,2)])))) (RN (RN (RL (5,[(0,0,1)])) (RL (0,[(3,2,3)]))) (RL (1,[(1,0,3),(2,1,3),(3,5,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(0,1,2),(3,4,0)]))) (RN (RL (4,[(0,0,2)])) (RL (0,[(0,0,1)])))) (RN (RN (RL (0,[(2,0,2),(1,4,1)])) (RL (0,[(2,0,2),(3,1,2)]))) (RL (0,[(0,2,3),(2,4,1)])))))))
def s15_t : Tabs := (57,47,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RN (RL (4,6)) (RL (5,6))) (RL (21,20))) (RN (RN (RL (15,29)) (RL (27,19))) (RL (5,9)))) (RN (RN (RN (RL (7,6)) (RL (12,14))) (RL (11,2))) (RN (RN (RL (11,3)) (RL (12,10))) (RL (11,10))))) (RN (RN (RN (RN (RL (8,9)) (RL (12,0))) (RL (21,22))) (RN (RN (RL (7,3)) (RL (23,19))) (RL (25,17)))) (RN (RN (RN (RL (4,20)) (RL (27,26))) (RL (21,19))) (RN (RN (RL (25,24)) (RL (11,19))) (RL (4,16)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (8,10))) (RL (21,17))) (RN (RN (RL (8,24)) (RL (8,20))) (RL (23,31)))) (RN (RN (RN (RL (11,9)) (RL (25,1))) (RL (25,29))) (RN (RN (RL (13,9)) (RL (23,22))) (RL (8,16))))) (RN (RN (RN (RN (RL (8,0)) (RL (27,31))) (RL (15,14))) (RN (RN (RL (27,29)) (RL (11,1))) (RL (8,1)))) (RN (RN (RN (RL (21,29)) (RL (13,29))) (RL (25,9))) (RN (RL (15,31)) (RL (21,1))))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w34,w0,w1,w43],[4,2,1,3,12,11,33,51,55]),([w0,w1,w25,w43],[3,12,2,4,1,51,50]),([w0,w1,w25,w218],[3,12,2,4,1,6,21]),([w46,w1,w2,w43],[3,4,1,6,2,21,25,51])]
noncomputable def s15_D3:=(BL s15_G3x0)
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0:=[([w34,w13,w0,w1,w7],[4,2,1,6,8,5,12,3,11,51,48]),([w0,w1,w131,w2,w7],[2,5,6,1,13,10,11,21,25,4,51,48]),([w12,w0,w1,w43,w4],[3,1,9,4,11,15,12,2,23,7,51,58,55]),([w171,w0,w1,w2,w4],[1,3,11,4,8,9,15,2,23,54,53]),([w9,w34,w0,w1,w7],[1,2,11,4,6,13,5,8,12,51,0])]
noncomputable def s15_G4x1:=[([w0,w23,w1,w2,w43],[3,4,1,6,9,11,2,21,12,7,25,0])]
noncomputable def s15_G4x2:=[([w109,w0,w1,w2,w7],[2,1,6,5,8,4,3,12,13,11,48]),([w75,w0,w1,w2,w7],[12,2,1,6,5,20,3,8]),([w13,w0,w1,w25,w7],[12,2,4,1,6,51,3]),([w0,w1,w127,w2,w7],[3,19,11,8,4,2,1,7,56]),([w9,w0,w1,w25,w7],[11,1,2,4,6,5,8,12,51,50,0]),([w117,w0,w1,w2,w7],[11,1,4,8,2,6,5,40,51]),([w75,w0,w1,w25,w7],[12,2,1,6,3,28,4,5,51]),([w67,w0,w1,w25,w7],[11,1,2,6,4,5,3,21,12,51,50,0]),([w67,w0,w1,w2,w7],[11,1,4,2,6,5,3,21,12,51,48,77])]
noncomputable def s15_G4x3:=[([w103,w0,w1,w2,w7],[3,5,11,6,1,12,51,48]),([w12,w0,w1,w55,w7],[5,8,1,15,6,48,12,10]),([w34,w0,w1,w64,w7],[5,2,4,3,8,1,12,29,11,6,51,48]),([w114,w0,w1,w2,w7],[1,2,5,10,12,4,8,21,6,48,51])]
noncomputable def s15_G4x4:=[([w72,w0,w1,w2,w7],[2,1,6,19,3,8,13,12,48]),([w9,w46,w1,w2,w7],[3,1,14,6,19,2,8,4,21,48,0]),([w0,w23,w2,w138,w7],[3,19,4,8,2,23,7,48]),([w30,w0,w1,w2,w43],[3,4,20,1,6,2,9,21,12,23,0]),([w111,w0,w1,w2,w7],[9,1,6,3,5,2,8,13,48]),([w21,w0,w1,w43],[4,9,15,2,1,12,3,14,20,49,48]),([w69,w34,w0,w1,w7],[3,5,2,11,4,13,1,12,50])]
noncomputable def s15_D4:=(BN (BN (BL s15_G4x0) (BN (BL s15_G4x1) (BN (BL s15_G4x2) (BL s15_G4x3)))) (BL s15_G4x4))
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_C4x1 : K true s15_T s15_t 3 s15_D3 s15_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x2 : K true s15_T s15_t 3 s15_D3 s15_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x3 : K true s15_T s15_t 3 s15_D3 s15_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x4 : K true s15_T s15_t 3 s15_D3 s15_G4x4 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LN (LN (LL s15_B s15_W s15_I3 s15_C4x0) (LN (LL s15_B s15_W s15_I3 s15_C4x1) (LN (LL s15_B s15_W s15_I3 s15_C4x2) (LL s15_B s15_W s15_I3 s15_C4x3)))) (LL s15_B s15_W s15_I3 s15_C4x4))
noncomputable def s15_G5x0:=[([w109,w0,w3,w1,w2,w4],[1,2,7,6,5,8,4,3,13,11,17,10,49,48,0]),([w75,w0,w3,w1,w2,w4],[1,2,7,6,22,5,20,3,8,17,30,4,49,50,0]),([w13,w0,w3,w1,w25,w4],[6,22,2,1,7,4,5,3,54,17,30,50,48,0]),([w9,w0,w3,w1,w25,w4],[11,6,7,2,4,3,1,10,5,8,15,50,49,52,48,0]),([w117,w0,w3,w1,w2,w4],[6,11,4,8,7,2,1,5,3,15,10,53,56,49,48,0]),([w75,w0,w3,w1,w25,w4],[22,1,2,6,7,4,5,3,28,17,30,50,54,48,0]),([w67,w0,w3,w1,w25,w4],[11,6,7,22,3,1,4,5,2,21,15,30,50,52,54,48,0]),([w67,w0,w3,w1,w2,w4],[6,11,4,7,2,3,1,22,5,50,21,15,30,49,56,0]),([w0,w3,w1,w127,w2,w4],[3,6,11,4,8,17,10,1,2,18,56,53,49,48,0])]
noncomputable def s15_G5x1:=[([w45,w32,w3,w1,w2,w4],[6,7,1,17,2,49,5,3,21,15,9,10]),([w74,w13,w3,w1,w2,w4],[5,6,14,16,1,7,2,49,8,10]),([w45,w0,w3,w1,w27,w4],[1,7,6,4,26,2,49,21,47,13,9,10]),([w175,w0,w3,w1,w2,w4],[1,2,7,6,14,5,15,10,3,8,9,55,50]),([w0,w3,w200,w1,w2,w4],[1,5,2,7,6,14,15,10,3,9,8,55,50]),([w0,w1,w205,w2,w4,w7],[3,19,4,8,11,9,6,1,2,23,7,48,50]),([w32,w0,w126,w1,w2,w4],[11,4,8,7,2,9,3,33,1,10,53,49]),([w159,w0,w3,w1,w2,w4],[11,6,4,16,2,7,1,5,3,21,14,10,48,49,53,56])]
noncomputable def s15_G5x2:=[([w103,w0,w3,w1,w2,w4],[3,6,10,5,1,4,22,11,58,49,0]),([w160,w0,w3,w1,w2,w4],[1,5,15,7,10,6,2,22,4,8,9,13,53,56]),([w12,w0,w3,w1,w55,w4],[5,15,8,7,6,10,1,55,26,49,0]),([w69,w12,w0,w1,w4,w7],[3,19,2,23,4,9,13,8,1,12,50,10,48]),([w12,w0,w3,w54,w2,w4],[5,2,16,1,3,7,6,48,11,50,49]),([w170,w0,w3,w1,w2,w4],[2,1,5,15,7,10,6,22,4,8,9,13,48,53,56]),([w0,w3,w1,w210,w2,w4],[1,3,16,5,6,10,4,8,2]),([w0,w1,w204,w2,w4,w7],[3,19,11,8,4,2,9,23,1,10,48,53]),([w12,w0,w3,w1,w27,w4],[5,1,7,26,6,10,49,21,2,8,9,55]),([w86,w0,w3,w1,w2,w4],[3,6,11,4,16,2,7,1,5,48,21,14,18,50,54,56]),([w12,w0,w126,w1,w2,w4],[33,7,3,1,10,49,9,12,4,2,8,35]),([w114,w0,w3,w1,w2,w4],[1,2,5,7,10,6,8,4,11,21,17,13,55,54,53,56,0])]
noncomputable def s15_G5x3:=[([w47,w1,w2,w4,w7],[59,8,57,2,12,5,4,3,7,50,67]),([w21,w13,w0,w1,w7],[57,2,4,1,60,9,5,3,8,59]),([w21,w9,w0,w1,w7],[57,2,58,4,3,9,8,13,5,20,6,1,48,0]),([w0,w1,w64,w6,w4,w7],[3,25,12,4,19,8,50,29,2,13,7,48,51,49]),([w69,w0,w23,w1,w2,w7],[3,19,11,9,2,4,50,1,40,25,48,78,0]),([w0,w1,w2,w138,w4,w7],[3,19,4,8,12,9,1,2,45,7,48,50,57,0]),([w0,w1,w2,w137,w4,w7],[3,19,2,12,4,8,80,48,49]),([w0,w1,w55,w2,w7],[57,2,12,15,5,1,10,50,9,13,48,0]),([w0,w1,w25,w2,w7],[5,3,12,2,1,6,48,50,75,0])]
noncomputable def s15_G5x4:=[([w12,w163,w0,w3,w1,w4],[20,1,7,3,6,10,49,9]),([w9,w34,w0,w3,w1,w4],[1,11,7,4,2,6,26,3,10,13,5,8,15,49,48,0]),([w21,w13,w0,w3,w23,w1],[6,1,5,24,14,2,7,4,16,3,49,18,66]),([w21,w9,w0,w3,w23,w1],[6,3,14,1,8,2,7,15,13,16,5,18,48,66,52]),([w12,w32,w13,w3,w1,w4],[6,7,3,1,5,10,49,17,4,2,9]),([w0,w3,w1,w131,w2,w4],[1,2,5,7,10,6,13,11,21,17,25,4,54,55,56,53,0]),([w13,w0,w3,w60,w1,w4],[1,4,14,16,6,7,2,54,3,18]),([w9,w0,w3,w60,w1,w4],[1,11,16,2,4,7,6,41,5,27,8,3,14,18,48,54]),([w34,w13,w0,w3,w1,w4],[4,1,2,7,6,8,5,10,49,3,11,17,48,0]),([w0,w1,w2,w43,w4],[57,2,12,3,4,15,1,9,20,58,55,77,51,0])]
noncomputable def s15_G5x5:=[([w91,w0,w1,w2,w7],[12,2,4,8,1,6,9,5,48,20,50,0]),([w56,w0,w1,w2,w7],[57,2,1,11,4,13,48,69]),([w30,w10,w0,w2,w7],[62,4,13,1,6,2,9,23,12,5,20,11,48,98]),([w0,w1,w25,w7],[48,5,1,3,6,50,12,2,4,75,0]),([w90,w0,w1,w2,w7],[57,2,12,4,8,1,50,9,24,3,20,6,48,82]),([w30,w13,w0,w1,w2,w7],[6,1,9,12,23,19,4,5,2,3,8,28,59,0]),([w30,w9,w0,w1,w2,w7],[6,1,9,23,12,3,20,4,2,5,8,21,50,0]),([w21,w12,w0,w1,w2,w7],[5,3,1,6,9,48,12,8]),([w34,w0,w1,w2,w7],[5,3,14,1,6,2,8,48,51,11,79,78,0]),([w115,w0,w1,w2,w7],[66,2,14,5,3,1,48,49])]
noncomputable def s15_G5x6:=[([w13,w0,w3,w1,w54,w4],[6,16,1,4,7,14,8,5,3,49,2,42,59,51]),([w9,w0,w3,w1,w54,w4],[6,16,8,3,4,14,1,7,5,48,20,2,42,51,52,49]),([w0,w199,w1,w2,w4,w7],[5,2,3,9,1,14,23,13,19,4,27,44,7,48,50]),([w10,w0,w1,w2,w99,w7],[4,1,6,13,9,48,8,12,5]),([w9,w46,w3,w1,w2,w4],[1,3,7,14,17,4,6,2,10,19,8,48,21,49,0]),([w0,w1,w62,w2,w4,w7],[3,19,4,8,11,9,6,1,2,23,7,48,50]),([w17,w12,w0,w1,w2,w7],[1,6,9,19,15,48,8,12,50,0]),([w12,w0,w1,w2,w66,w7],[5,3,1,6,9,48,12,8]),([w161,w0,w1,w2,w4,w7],[3,19,2,8,4,23,29,9,12,13,6,7,48,53]),([w12,w0,w1,w64,w4,w7],[5,4,2,8,23,3,9,50,12,29,19,7,48,49]),([w45,w0,w1,w2,w4,w7],[1,6,9,2,5,8,4,23,3,12,13,19,7,48,50]),([w32,w0,w1,w2,w4,w7],[11,4,8,2,9,1,3,15,5,23,7,50,48,0])]
noncomputable def s15_G5x7:=[([w13,w0,w23,w1,w2,w7],[14,1,6,9,2,5,4,3,8,19,28,12,7,48,0]),([w9,w0,w23,w1,w2,w7],[11,1,9,2,4,3,6,5,8,21,12,7,14,48,50,0]),([w21,w10,w0,w1,w2,w7],[1,6,9,8,27,5,20,48,12,50,0]),([w46,w0,w1,w2,w7],[71,4,2,1,6,13,8,48,9,19,14,0])]
noncomputable def s15_G5x8:=[([w0,w1,w2,w137,w4],[57,2,12,3,19,4,8,1,9,94,80]),([w9,w12,w0,w1,w4,w7],[3,11,9,2,4,8,15,13,5,51,12,23,7,48,49,58,0]),([w72,w0,w3,w1,w2,w4],[3,6,11,17,1,7,10,8,13,2,0]),([w111,w0,w3,w1,w2,w4],[1,3,17,6,7,24,2,8,13,55,54,0]),([w158,w0,w3,w1,w2,w4],[1,16,8,3,5,10,6,4,15,11,48,49,53,56]),([w10,w0,w3,w54,w2,w4],[6,2,8,16,1,7,27,5,51,20,48,50,49]),([w176,w0,w3,w1,w2,w4],[4,1,8,6,7,2,16,14,3,10]),([w0,w1,w27,w2,w4,w7],[2,5,13,9,1,34,23,3,48,21,19,25,4,27,7,49,100,50]),([w12,w13,w0,w1,w4,w7],[4,2,8,5,23,1,9,51,12,3,19,7,48,49,60]),([w0,w3,w1,w2,w225,w4],[1,15,7,6,13,8,5,10,9,2,48,54,50]),([w0,w23,w1,w64,w2,w7],[3,19,2,9,4,29,50,7,25,6,48,79,0]),([w10,w32,w3,w1,w2,w4],[6,4,17,7,1,49,2,3,21,15,33,9,10,48])]
noncomputable def s15_D5:=(BN (BN (BN (BN (BN (BL s15_G5x0) (BL s15_G5x1)) (BL s15_G5x2)) (BL s15_G5x3)) (BN (BL s15_G5x4) (BL s15_G5x5))) (BN (BL s15_G5x6) (BN (BL s15_G5x7) (BL s15_G5x8))))
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x1 : K true s15_T s15_t 4 s15_D4 s15_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x2 : K true s15_T s15_t 4 s15_D4 s15_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x3 : K true s15_T s15_t 4 s15_D4 s15_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x4 : K true s15_T s15_t 4 s15_D4 s15_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x5 : K true s15_T s15_t 4 s15_D4 s15_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x6 : K true s15_T s15_t 4 s15_D4 s15_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x7 : K true s15_T s15_t 4 s15_D4 s15_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x8 : K true s15_T s15_t 4 s15_D4 s15_G5x8 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x0) (LL s15_B s15_W s15_I4 s15_C5x1)) (LL s15_B s15_W s15_I4 s15_C5x2)) (LL s15_B s15_W s15_I4 s15_C5x3)) (LN (LL s15_B s15_W s15_I4 s15_C5x4) (LL s15_B s15_W s15_I4 s15_C5x5))) (LN (LL s15_B s15_W s15_I4 s15_C5x6) (LN (LL s15_B s15_W s15_I4 s15_C5x7) (LL s15_B s15_W s15_I4 s15_C5x8))))
noncomputable def s15_G6x0:=[([w45,w0,w3,w1,w2,w4],[49,1,7,2,6,24,17,8,101,4,18,3,13,5,9,48,50,61,0]),([w0,w189,w1,w2,w4],[51,7,2,4,49,52,3,33,1,26,10,55]),([w32,w0,w3,w1,w2,w4],[49,1,7,2,4,16,8,89,10,3,6,18,5,15,48,50,56,0]),([w91,w0,w3,w1,w2,w4],[50,48,8,4,2,5,22,52,20,7,49,0]),([w74,w0,w3,w1,w2,w4],[48,8,1,6,16,4,10,11,2,15,39,26,7,14,53,56,49,65,0]),([w56,w0,w3,w1,w2,w4],[49,1,2,48,4,13,7,6,11,15,39,69,10,53,0]),([w70,w0,w3,w1,w2,w4],[49,1,7,48,4,13,6,24,87,2,9]),([w0,w3,w1,w2,w224],[49,48,1,7,5,3,11,2,4,26,56,55]),([w0,w3,w1,w25,w4],[50,48,5,11,3,52,4,22,74,2,7,0]),([w0,w3,w60,w1,w2,w4],[48,1,5,3,6,16,7,11,14,27,41,2,18,54,53,56,0]),([w90,w0,w3,w1,w2,w4],[49,2,1,52,4,8,11,7,50,3,20,10,55,0])]
noncomputable def s15_G6x1:=[([w116,w0,w3,w1,w2,w4],[49,1,7,48,5,3,6,10,11,16,2,8,26,53,56]),([w30,w13,w0,w3,w1,w2,w4],[6,1,10,22,17,4,5,18,60,2,7,3,8,28,32,49,48,61,0]),([w35,w13,w0,w3,w1,w2,w4],[1,5,4,6,16,14,7,2,49,18,10,3,8,28,32,48,51,64,0]),([w30,w9,w0,w3,w1,w2,w4],[6,3,4,1,10,18,20,22,58,2,7,5,8,21,32,49,52,48,0]),([w12,w32,w0,w3,w1,w2,w4],[1,7,6,16,2,8,49,10,4,5,3,70,55,0]),([w148,w12,w0,w3,w1,w2,w4],[5,1,3,6,16,7,48,10,22,8,2,18,50,0]),([w21,w12,w0,w3,w1,w2,w4],[5,1,3,6,7,48,2,49,18,50,0]),([w34,w0,w3,w1,w2,w4],[48,17,1,6,10,3,14,8,2,7,85,24,54,0]),([w0,w3,w1,w215,w4],[50,49,5,48,10,16,4,2,52,54]),([w14,w0,w3,w1,w2,w4],[48,49,50,5,3,2,52,9,7]),([w0,w193,w1,w2,w4],[51,48,2,8,5,3,52,1,14,49,53])]
noncomputable def s15_G6x2:=[([w9,w35,w0,w3,w1,w2,w4],[1,11,7,3,4,2,15,6,16,48,5,8,18,10,21,14,32,49,50,52,51,63,0]),([w45,w12,w0,w3,w1,w2,w4],[1,24,6,7,5,49,2,20,3,4,9,0]),([w0,w3,w1,w62,w2,w4],[49,1,7,3,6,10,5,18,4,26,11,16,63,17,48,50,0]),([w115,w0,w3,w1,w2,w4],[49,1,2,48,5,3,7,6,14,66,8,10,50,0]),([w0,w3,w1,w77,w2,w4],[48,8,52,4,14,15,5,50,11,9,7,49,65,0])]
noncomputable def s15_G6x3:=[([w0,w1,w2,w6,w4,w7],[57,48,19,8,12,14,3,51,2,1,7,50,67,0]),([w0,w1,w24,w2,w7],[48,5,1,3,12,2,4,13,57,15,50,10,69,91,68,0])]
noncomputable def s15_G6x4:=[([w9,w12,w0,w3,w1,w4],[49,1,7,4,2,26,6,10,20,15,11,16,8,18,13,5,48,95,58,0]),([w21,w13,w0,w3,w1,w4],[60,49,1,2,4,7,6,5,14,3,8,59,0]),([w21,w9,w0,w3,w1,w4],[58,14,1,49,3,6,8,20,7,13,4,5,48,52,0]),([w0,w3,w1,w55,w2,w4],[49,2,1,52,5,15,22,7,50,13,10,55,0]),([w0,w3,w1,w25,w2,w4],[50,5,11,3,48,22,52,74,2,7,0]),([w0,w3,w1,w27,w2,w4],[49,1,7,2,17,34,16,20,27,18,99,76,13,4,48,50,0]),([w69,w0,w1,w2,w4,w7],[57,2,50,3,5,4,11,1,9,6,37,10,48,0]),([w30,w10,w0,w3,w2,w4],[62,13,1,4,6,24,5,2,10,43,22,20,48,11,49,7,72,0]),([w12,w13,w0,w3,w1,w4],[49,1,7,4,2,6,10,8,5,16,70,18,3,48,17,60,61,0]),([w0,w1,w2,w221,w4],[48,51,2,5,3,12,1,52,53])]
noncomputable def s15_G6x5:=[([w21,w0,w3,w23,w1,w2],[48,50,5,8,1,3,6,14,7,2,24,10,16,49,52,0]),([w147,w10,w0,w3,w1,w2,w4],[1,4,6,16,13,10,8,48,24,18,5,65,50]),([w10,w0,w1,w2,w4,w7],[48,8,1,6,51,9,13,19,20,2,57,7,50,0]),([w21,w0,w1,w2,w7],[50,3,14,2,5,1,57,8,48,9,49,0]),([w30,w0,w1,w2,w7],[48,5,1,8,4,50,9,3,12,6,2,23,92,0])]
noncomputable def s15_G6x6:=[([w10,w0,w3,w2,w4,w51],[62,13,1,48,4,6,43,22,5,20,9,7,55]),([w12,w0,w1,w2,w4,w7],[5,48,1,3,6,9,8,2,23,57,50,19,7,70,0]),([w73,w0,w1,w2,w4],[51,7,49,1,52,3,5,11,13,8,10,53]),([w13,w0,w1,w2,w4,w7],[57,2,1,12,5,4,51,19,9,59,3,7,50,48,60,64,0]),([w9,w0,w1,w2,w4,w7],[57,11,3,4,2,15,12,51,9,5,48,20,6,1,7,50,58,63,0])]
noncomputable def s15_G6x7:=[([w10,w12,w0,w3,w1,w2,w4],[1,24,6,7,8,49,5,55,20,9,0]),([w17,w12,w0,w3,w1,w2,w4],[1,6,7,17,15,10,11,8,2,49,50,48,0]),([w0,w3,w1,w54,w2,w4],[48,50,5,15,14,52,8,9,7,54,0]),([w47,w3,w1,w2,w4],[49,2,1,7,36,67,5,8,59,9,61,50,0]),([w13,w0,w3,w23,w1,w2,w4],[6,1,10,14,2,5,4,17,3,49,8,28,18,7,31,48,50,51,64,0]),([w9,w0,w3,w23,w1,w2,w4],[6,11,10,3,4,2,1,49,5,8,21,15,18,7,14,31,50,48,52,51,63,0]),([w0,w3,w1,w2,w82],[50,49,2,7,3,17,52,4,8,56,55]),([w0,w3,w1,w2,w96],[49,48,1,7,5,3,11,2,4,13,56,55]),([w150,w0,w3,w1,w2],[50,49,7,5,3,18,52,8,56,55,48])]
noncomputable def s15_G6x8:=[([w162,w0,w1,w2,w4,w7],[50,3,4,2,13,48,29,14,51,5,1,37,7,57,0]),([w0,w23,w1,w2,w7],[48,19,8,1,4,3,6,71,2,9,7,14,50,93,0]),([w0,w1,w134,w2,w4],[51,48,2,5,3,12,1,52,49,53]),([w0,w191,w1,w2,w4],[51,48,2,5,3,49,52,53]),([w37,w0,w1,w2,w7],[48,51,2,12,5,3,8,1,9,24,49,50,0]),([w17,w0,w1,w2,w7],[50,11,13,1,51,19,15,12,9,8,48,2,4,54,57,0]),([w0,w92,w1,w2,w4],[48,19,1,102,7,56,10,3,6,12,2]),([w0,w198,w1,w2,w4],[51,48,2,5,3,12,1,52,49,53])]
noncomputable def s15_G6x9:=[([w10,w0,w3,w1,w27,w2,w4],[1,7,6,24,2,5,20,49,34,10,9,4,76,0]),([w13,w0,w3,w1,w2,w4,w51],[6,1,16,22,7,18,5,4,59,60,3,8,28,31,2,10]),([w9,w0,w3,w1,w2,w4,w51],[6,18,16,1,3,4,58,22,5,8,48,20,21,7,31,2,10,52]),([w46,w0,w3,w1,w2,w4],[48,8,1,6,24,17,11,13,7,2,4,46,71,14,53,49,72,0]),([w0,w1,w64,w2,w4,w7],[50,3,2,12,4,51,9,5,29,68,84,1,57,0]),([w21,w10,w0,w3,w1,w2,w4],[1,6,7,8,5,2,20,27,48,62,49,0]),([w10,w0,w3,w1,w2,w4,w99],[6,4,1,8,24,48,13,17,2,18,62,7,0]),([w12,w0,w3,w1,w2,w4,w66],[5,1,3,6,10,48,8,18,2,22,17,7,50,0]),([w22,w13,w3,w1,w2,w4],[59,49,7,1,5,2,17,64,9,61,54]),([w45,w10,w0,w3,w1,w2,w4],[1,24,6,7,8,4,49,13,2,9,61,0])]
noncomputable def s15_D6:=(BN (BN (BN (BN (BL s15_G6x0) (BN (BL s15_G6x1) (BL s15_G6x2))) (BL s15_G6x3)) (BN (BL s15_G6x4) (BL s15_G6x5))) (BN (BN (BL s15_G6x6) (BL s15_G6x7)) (BN (BL s15_G6x8) (BL s15_G6x9))))
set_option maxHeartbeats 0 in theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x1 : K true s15_T s15_t 5 s15_D5 s15_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x2 : K true s15_T s15_t 5 s15_D5 s15_G6x2 = true := rfl
theorem s15_C6x3 : K true s15_T s15_t 5 s15_D5 s15_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x4 : K true s15_T s15_t 5 s15_D5 s15_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x5 : K true s15_T s15_t 5 s15_D5 s15_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x6 : K true s15_T s15_t 5 s15_D5 s15_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x7 : K true s15_T s15_t 5 s15_D5 s15_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x8 : K true s15_T s15_t 5 s15_D5 s15_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x9 : K true s15_T s15_t 5 s15_D5 s15_G6x9 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LN (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x0) (LN (LL s15_B s15_W s15_I5 s15_C6x1) (LL s15_B s15_W s15_I5 s15_C6x2))) (LL s15_B s15_W s15_I5 s15_C6x3)) (LN (LL s15_B s15_W s15_I5 s15_C6x4) (LL s15_B s15_W s15_I5 s15_C6x5))) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x6) (LL s15_B s15_W s15_I5 s15_C6x7)) (LN (LL s15_B s15_W s15_I5 s15_C6x8) (LL s15_B s15_W s15_I5 s15_C6x9))))
noncomputable def s15_G7x0:=[([w13,w0,w3,w1,w2,w4],[49,1,2,7,97,17,4,10,6,18,3,5,9,54,48,50,0]),([w9,w0,w3,w1,w2,w4],[49,11,1,7,96,3,4,10,20,18,5,15,6,9,54,48,50,0]),([w12,w0,w3,w1,w2,w4],[5,73,16,3,10,49,1,48,8,2,6,7,17,18,35,50,0]),([w30,w0,w3,w1,w2,w4],[48,50,5,1,8,4,18,3,10,81,2,7,22,32,52,49,0]),([w35,w0,w3,w1,w2,w4],[48,15,27,5,1,6,11,7,16,14,52,4,50,2,65,32,53,49,55,0]),([w0,w3,w1,w24,w2,w4],[48,15,5,2,68,22,1,49,13,7,4,30,50,0]),([w0,w3,w42,w1,w2,w4],[48,20,37,16,86,7,2,5,49,13,4,1,8,25,55,73,0]),([w21,w0,w3,w1,w2,w4],[50,3,14,6,1,2,5,7,49,8,48,38,0])]
noncomputable def s15_G7x1:=[([w68,w0,w3,w1,w2,w4],[48,49,17,18,1,16,10,3,52,7,38,53,50,0]),([w0,w1,w2,w4,w7],[3,19,2,12,4,8,1,9,48,51,50,49,53,0]),([w0,w3,w1,w2,w4,w51],[48,50,5,1,8,4,18,3,7,52,9,22,31,2,83,55,0]),([w105,w0,w3,w1,w2,w4],[49,48,1,7,5,3,36,16,2,8,22,4,13,35,55,56,53]),([w22,w0,w3,w1,w2,w4],[48,8,103,16,54,1,7,2,3,6,5,4,49,55,0]),([w10,w0,w3,w1,w2,w4],[1,4,7,54,104,24,6,2,48,8,13,49,17,20,9,50,0]),([w37,w0,w3,w1,w2,w4],[48,8,54,2,1,7,18,5,3,6,52,49,50,53,51,0]),([w17,w0,w3,w1,w2,w4],[50,11,13,6,54,1,17,15,7,8,49,48,10,0]),([w0,w3,w1,w2,w6,w4],[49,1,7,3,90,17,36,8,10,48,14,9,25,2,54,73,50,0]),([w0,w3,w23,w1,w2,w4],[48,17,8,88,1,6,11,4,10,3,72,2,7,14,31,50,49,0]),([w0,w3,w1,w2,w4,w11],[50,49,2,1,5,3,10,16,48,8,30,7,52,0])]
noncomputable def s15_D7:=(BN (BL s15_G7x0) (BL s15_G7x1))
set_option maxHeartbeats 0 in theorem s15_C7x0 : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C7x1 : K true s15_T s15_t 6 s15_D6 s15_G7x1 = true := rfl
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LN (LL s15_B s15_W s15_I6 s15_C7x0) (LL s15_B s15_W s15_I6 s15_C7x1))
noncomputable def s15_G8x0:=[([w0,w3,w1,w2,w4],[3,1,2,4,7,53,17,8,22,6,16,54,10,0])]
noncomputable def s15_D8:=(BL s15_G8x0)
theorem s15_C8x0 : K true s15_T s15_t 7 s15_D7 s15_G8x0 = true := rfl
theorem s15_I8 : LevelNT true s15_T 8 s15_D8 := (LL s15_B s15_W s15_I7 s15_C8x0)
theorem s15_L : LowN true s15_R s15_T 9 := lowSearchT s15_B s15_I8 48 (rfl)
def s16_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,9,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D0 : BTree StP := BL []
theorem s16_I0 : LevelNT true s16_T 0 s16_D0 := levelEmpty
noncomputable def s16_G1x0:=[([w53,w1],[1,3])]
noncomputable def s16_D1:=(BL s16_G1x0)
theorem s16_C1x0 : K true s16_T s16_t 0 s16_D0 s16_G1x0 = true := rfl
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := (LL s16_B s16_W s16_I0 s16_C1x0)
noncomputable def s16_G2x0:=[([w53,w1],[1,3,2,5]),([w3,w53,w1],[2,6,4]),([w0,w53,w1],[2,5,1]),([w26,w3,w1],[6,2,1,3,0]),([w113,w0,w1],[4,7,1,3,0])]
noncomputable def s16_D2:=(BL s16_G2x0)
set_option maxHeartbeats 0 in theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := rfl
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0:=[([w0,w3,w1],[1,4,2,3,7,8,9,0])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 63 (rfl)
def s17_T : Nat := 0x2a802a802a802a802a802a802a802a8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s17_B s16_B s16_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0xa8dca8dca8dca8dca8dca8dca8dca8dc
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x33333333333333333333333333333333,4,[2,0,3])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s1_B s1_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s18_D4:=(BL s18_G4x0)
theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchT s18_B s18_I4 5 (rfl)
def s19_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := []
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  intro s hs; cases hs
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s19_t : Tabs := (0,8,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D0 : BTree StP := BL []
theorem s19_I0 : LevelNT true s19_T 0 s19_D0 := levelEmpty
noncomputable def s19_G1x0:=[([w196,w1],[1,2]),([w0,w183],[1,3,2])]
noncomputable def s19_D1:=(BL s19_G1x0)
theorem s19_C1x0 : K true s19_T s19_t 0 s19_D0 s19_G1x0 = true := rfl
theorem s19_I1 : LevelNT true s19_T 1 s19_D1 := (LL s19_B s19_W s19_I0 s19_C1x0)
noncomputable def s19_G2x0:=[([w0,w48,w1],[1,2,3,4,6,0]),([w31,w0,w1],[1,5,3]),([w0,w53,w1],[3,4,1]),([w113,w0,w1],[3,4,7,2,0])]
noncomputable def s19_D2:=(BL s19_G2x0)
set_option maxHeartbeats 0 in theorem s19_C2x0 : K true s19_T s19_t 1 s19_D1 s19_G2x0 = true := rfl
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := (LL s19_B s19_W s19_I1 s19_C2x0)
noncomputable def s19_G3x0:=[([w0,w3,w1],[1,2,4,6,8,5,0])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearchT s19_B s19_I3 63 (rfl)
def s20_T : Nat := 0x1aea1aea1aea1aea1aea1aea1aea1aea
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s2_B s2_L rfl,mkSlice (w:=0) s20_B s10_B s10_L rfl,mkSlice (w:=4) s20_B s16_B s16_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s20_t : Tabs := (3,7,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (1,2)) (RL (12,8)))) (RN (RN (RL (6,4)) (RL (12,14))) (RL (9,8)))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w0,w3,w1,w2],[1,10,9,8,5,2,4,6,7,3])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 5 (rfl)
def s21_T : Nat := 0x2a8dddc02a8dddc02a8dddc02a8dddc
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,4,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0,1,3,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,4,3]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,1,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s3_B s3_L rfl,mkSlice (w:=0) s21_B s11_B s11_L rfl,mkSlice (w:=16) s21_B s17_B s17_L rfl,mkSlice (w:=0) s21_B s18_B s18_L rfl,mkSlice (w:=9) s21_B s19_B s19_L rfl,mkSlice (w:=1) s21_B s20_B s20_L rfl,mkSlice (w:=17) s21_B s16_B s16_L rfl,mkSlice (w:=16) s21_B s2_B s2_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,1),(3,4,3)]))) (RN (RL (0,[(2,1,3)])) (RL (1,[(2,0,2),(3,4,3)])))) (RN (RN (RL (1,[])) (RL (0,[(2,0,1)]))) (RN (RL (0,[(0,1,3),(3,4,0)])) (RL (0,[(0,0,3)]))))) (RN (RN (RN (RL (6,[])) (RL (1,[(3,2,3)]))) (RN (RL (0,[(1,1,3)])) (RL (1,[(2,0,2)])))) (RN (RN (RL (2,[])) (RL (0,[(0,0,1)]))) (RL (1,[(0,2,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,1),(1,4,3)]))) (RN (RL (0,[(3,1,3)])) (RL (0,[(2,0,3),(3,4,1)])))) (RN (RN (RL (5,[])) (RL (1,[(0,0,3)]))) (RN (RL (0,[])) (RL (0,[(2,0,3)]))))) (RN (RN (RN (RL (7,[])) (RL (0,[(2,0,1),(1,4,2)]))) (RN (RL (1,[(0,2,3),(3,4,0)])) (RL (1,[(0,0,2)])))) (RN (RN (RL (0,[(3,1,3),(1,4,2)])) (RL (2,[(2,0,3)]))) (RL (0,[(0,1,3)]))))))
def s21_t : Tabs := (30,22,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (21,5))) (RL (11,9))) (RN (RN (RL (4,5)) (RL (25,9))) (RL (25,27)))) (RN (RN (RN (RL (8,0)) (RL (8,16))) (RL (19,18))) (RN (RL (25,29)) (RL (21,17))))) (RN (RN (RN (RN (RL (4,0)) (RL (25,17))) (RL (25,24))) (RN (RN (RL (8,9)) (RL (8,24))) (RL (19,17)))) (RN (RN (RN (RL (3,5)) (RL (8,1))) (RL (25,1))) (RN (RL (2,18)) (RL (3,1)))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D5 : BTree StP := BL []
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := levelEmpty
noncomputable def s21_G6x0:=[([w56,w0,w3,w1,w2,w4],[25,1,2,3,8,35,34,24,16,15,4,23]),([w0,w3,w1,w80,w4],[25,1,2,24,26,6,11,40,4,23]),([w0,w3,w1,w2,w96,w4],[24,1,2,5,13,7,10,3,17,48,47,4,46]),([w0,w3,w1,w55,w4],[25,1,3,2,26,5,23,39,4,13,7]),([w0,w3,w54,w2,w4],[25,1,26,5,9,30,23,6,27,12]),([w0,w3,w77,w2,w4],[25,1,3,26,5,9,42,8,10,22,23,24,27])]
noncomputable def s21_D6:=(BL s21_G6x0)
set_option maxHeartbeats 0 in theorem s21_C6x0 : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := rfl
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LL s21_B s21_W s21_I5 s21_C6x0)
noncomputable def s21_G7x0:=[([w13,w0,w3,w1,w2,w4],[24,1,8,2,51,50,7,5,3,6,23,18,20,11,4,14]),([w9,w0,w3,w1,w2,w4],[24,16,15,17,8,52,49,2,3,6,25,1,10,4,23,28,0]),([w68,w0,w3,w1,w2,w4],[24,14,15,5,11,31,41,3,1,2,6,4,12,29,23]),([w0,w3,w1,w24,w2,w4],[23,10,13,7,38,37,5,1,2,3,25,8,24,4,19,0]),([w37,w0,w3,w1,w2,w4],[25,1,2,3,45,44,5,8,9,7,24,6,4,29,23,28]),([w17,w0,w3,w1,w2,w4],[26,16,2,28,3,43,7,11,8,9,5,10,4,24,27,23,0]),([w0,w3,w1,w2,w4,w11],[25,1,2,24,5,26,33,6,4,19,3,23]),([w21,w0,w3,w1,w2,w4],[25,9,2,6,26,23,32,3,1,4,7,12,27,24,0])]
noncomputable def s21_D7:=(BL s21_G7x0)
set_option maxHeartbeats 0 in theorem s21_C7x0 : K true s21_T s21_t 6 s21_D6 s21_G7x0 = true := rfl
theorem s21_I7 : LevelNT true s21_T 7 s21_D7 := (LL s21_B s21_W s21_I6 s21_C7x0)
noncomputable def s21_G8x0:=[([w0,w3,w1,w2,w4],[5,27,36,8,21,1,2,3,18,7,9,6,11,28,4,14,0])]
noncomputable def s21_D8:=(BL s21_G8x0)
theorem s21_C8x0 : K true s21_T s21_t 7 s21_D7 s21_G8x0 = true := rfl
theorem s21_I8 : LevelNT true s21_T 8 s21_D8 := (LL s21_B s21_W s21_I7 s21_C8x0)
theorem s21_L : LowN true s21_R s21_T 9 := lowSearchT s21_B s21_I8 48 (rfl)
def s22_T : Nat := 0x3ee03ee03ee03ee03ee03ee03ee03ee
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s19_B s19_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s22_D4:=(BL s22_G4x0)
theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 5 (rfl)
def s23_T : Nat := 0x3eefcec03eefcec03eefcec03eefcec
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,4,3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0x55555555555555555555555555555555,6,[1,2,3,4]),(0x55005500550055005500550055005500,4,[1,2,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s6_B s6_L rfl,mkSlice (w:=0) s23_B s13_B s13_L rfl,mkSlice (w:=16) s23_B s22_B s22_L rfl,mkSlice (w:=0) s23_B s20_B s20_L rfl,mkSlice (w:=8) s23_B s16_B s16_L rfl,mkSlice (w:=9) s23_B s16_B s16_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (4,[])) (RL (2,[(2,0,3)]))) (RN (RL (0,[(1,0,1)])) (RL (1,[(0,2,3)])))) (RN (RN (RL (3,[])) (RL (0,[(0,1,3)]))) (RL (0,[(1,0,1),(0,1,3)])))) (RN (RN (RN (RL (2,[])) (RL (1,[]))) (RL (1,[(1,0,3)]))) (RN (RN (RL (0,[])) (RL (5,[]))) (RL (1,[(1,0,3),(0,2,3)])))))
def s23_t : Tabs := (13,20,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RN (RL (5,4)) (RL (14,26))) (RL (19,26))) (RN (RL (25,28)) (RL (6,4)))) (RN (RN (RN (RL (2,0)) (RL (24,26))) (RL (2,16))) (RN (RL (17,9)) (RL (24,16))))) (RN (RN (RN (RN (RL (5,1)) (RL (17,1))) (RL (17,16))) (RN (RL (12,4)) (RL (25,26)))) (RN (RN (RN (RL (2,4)) (RL (24,28))) (RL (18,16))) (RN (RL (2,1)) (RL (2,8)))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D4 : BTree StP := BL []
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := levelEmpty
noncomputable def s23_G5x0:=[([w3,w1,w24,w136,w4],[3,2,14,10,5,1,27,28,21,4,15,29])]
noncomputable def s23_D5:=(BL s23_G5x0)
theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_C5x0)
noncomputable def s23_G6x0:=[([w3,w1,w2,w136,w4],[21,3,2,26,25,1,9,12,5,4,7,22,23,0]),([w0,w3,w1,w24,w2,w4],[21,2,13,19,1,20,31,33,10,22,8,6,32,0])]
noncomputable def s23_D6:=(BL s23_G6x0)
theorem s23_C6x0 : K true s23_T s23_t 5 s23_D5 s23_G6x0 = true := rfl
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := (LL s23_B s23_W s23_I5 s23_C6x0)
noncomputable def s23_G7x0:=[([w0,w3,w1,w2,w4],[1,30,6,24,23,3,18,2,22,21,8,9,4,16,11,17,7,0])]
noncomputable def s23_D7:=(BL s23_G7x0)
theorem s23_C7x0 : K true s23_T s23_t 6 s23_D6 s23_G7x0 = true := rfl
theorem s23_I7 : LevelNT true s23_T 7 s23_D7 := (LL s23_B s23_W s23_I6 s23_C7x0)
theorem s23_L : LowN true s23_R s23_T 8 := lowSearchT s23_B s23_I7 48 (rfl)
def s24_T : Nat := 0x2a8aaa802a8aaa802a8aaa802a8aaa8
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,11,27)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s24_B s8_B s8_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D4 : BTree StP := BL []
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := levelEmpty
noncomputable def s24_G5x0:=[([w0,w3,w1,w2,w4],[1])]
noncomputable def s24_D5:=(BL s24_G5x0)
theorem s24_C5x0 : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_C5x0)
theorem s24_L : LowN true s24_R s24_T 6 := lowSearchT s24_B s24_I5 48 (rfl)
def s25_T : Nat := 0xefe0efe0efe0efe0efe0efe0efe0efe
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s25_B s5_B s5_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D2 : BTree StP := BL []
theorem s25_I2 : LevelNT true s25_T 2 s25_D2 := levelEmpty
noncomputable def s25_G3x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s25_D3:=(BL s25_G3x0)
theorem s25_C3x0 : K true s25_T s25_t 2 s25_D2 s25_G3x0 = true := rfl
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := (LL s25_B s25_W s25_I2 s25_C3x0)
theorem s25_L : LowN true s25_R s25_T 4 := lowSearchT s25_B s25_I3 5 (rfl)
def stop_T : Nat := 0xcb44cbcccb888a00cb44cbcccb888a
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,9,[1,2,3,4,5]),(0xffff0000ffff0000ffff0000ffff,9,[1,2,0,5,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[1,0,4,5,3]),(0xcccccccccccccccccccccccccccccccc,8,[2,0,4,3,5]),(0xcccccccc00000000cccccccc00000000,5,[2,0,4,3]),(0xc0c0c0c000000000c0c0c0c00000000,4,[0,4,3]),(0xf0f00000f0f00000f0f00000f0f0,5,[1,0,5,3]),(0xff00ff0000000000ff00ff,5,[1,0,4,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[1,0,4,5,3]),(0xc000c000c000c000c000c000c000c00,4,[0,4,5]),(0xf000f000f000f000f000f000f000f000,5,[1,0,4,5]),(0xcccc0000cccc0000cccc0000cccc0000,4,[0,2,3,5]),(0xf0f0f0f000000000f0f0f0f,5,[1,0,4,3]),(0xf0000000f0000000f0000000f00,4,[1,0,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSlice (w:=2) stop_B s23_B s23_L rfl,mkSlice (w:=34) stop_B s22_B s22_L rfl,mkSlice (w:=34) stop_B s19_B s19_L rfl,mkSlice (w:=4) stop_B s8_B s8_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=4) stop_B s24_B s24_L rfl,mkSlice (w:=10) stop_B s16_B s16_L rfl,mkSlice (w:=12) stop_B s17_B s17_L rfl,mkSlice (w:=18) stop_B s25_B s25_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=8) stop_B s2_B s2_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,2,4),(0,5,0)]))) (RN (RL (1,[(3,3,4),(1,5,1)])) (RL (2,[(2,0,4),(1,5,3)])))) (RN (RN (RL (1,[(0,0,4),(1,1,4)])) (RL (1,[(0,3,4)]))) (RN (RL (0,[(0,2,4),(0,5,0),(1,1,6)])) (RL (0,[(1,1,2),(0,0,5)]))))) (RN (RN (RN (RL (0,[(1,1,2),(0,2,4)])) (RL (0,[(3,2,4),(1,5,3),(2,0,6)]))) (RN (RL (0,[(2,2,4),(3,5,0)])) (RL (1,[(0,3,4),(2,0,4)])))) (RN (RN (RL (1,[(2,0,4),(1,1,4)])) (RL (1,[(0,0,3),(3,5,4)]))) (RN (RL (3,[(1,3,4)])) (RL (0,[(1,1,2),(3,2,4),(3,6,0)])))))) (RN (RN (RN (RN (RL (3,[(0,3,4),(1,0,3)])) (RL (1,[(3,3,4)]))) (RN (RL (0,[(2,2,4),(1,5,1)])) (RL (1,[(2,0,4)])))) (RN (RN (RL (1,[(2,0,3),(3,5,4),(1,1,6)])) (RL (1,[(2,0,4),(3,3,4)]))) (RN (RL (0,[(1,1,2),(2,0,5),(1,3,6),(0,2,4)])) (RL (0,[(1,1,2),(2,0,4)]))))) (RN (RN (RN (RL (2,[(0,3,4),(0,5,0)])) (RL (1,[(0,0,4)]))) (RN (RL (0,[(1,1,2),(2,2,4)])) (RL (2,[(2,0,3),(0,3,4)])))) (RN (RN (RL (2,[(0,3,4),(3,5,0)])) (RL (0,[(0,0,4),(3,2,4)]))) (RN (RL (1,[(1,1,4),(0,3,4),(2,3,4)])) (RL (1,[(2,0,3),(1,1,4),(3,5,6)]))))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(3,3,4),(3,5,0)]))) (RN (RL (0,[(0,2,4),(1,2,4),(3,5,6)])) (RL (0,[(2,0,2),(1,1,2),(0,0,6)])))) (RN (RN (RL (1,[(1,1,4),(0,3,4),(2,0,4)])) (RL (0,[(0,2,4),(3,2,4)]))) (RN (RL (1,[(1,1,4),(0,3,5)])) (RL (1,[(1,1,4),(0,3,4),(0,0,5)]))))) (RN (RN (RN (RL (2,[(2,3,4)])) (RL (0,[(1,1,2),(3,4,5),(2,0,6)]))) (RN (RL (0,[(2,0,2),(3,5,4)])) (RL (0,[(0,2,4),(2,0,4)])))) (RN (RN (RL (1,[(2,3,4)])) (RL (1,[(0,0,3),(1,1,4),(3,5,6)]))) (RN (RL (1,[(1,1,4),(0,3,4),(2,5,6)])) (RL (0,[(2,0,4),(1,1,2),(0,5,6)])))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(3,2,4)]))) (RN (RL (2,[(0,0,3),(3,5,4)])) (RL (0,[(3,2,4),(0,5,0),(1,1,2)])))) (RN (RN (RL (1,[(0,0,3),(2,3,4)])) (RL (2,[(0,0,3)]))) (RN (RL (0,[(1,1,2),(2,0,5),(1,4,6),(0,2,4)])) (RL (0,[(0,0,2),(1,1,2),(3,4,6)]))))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,4),(1,5,1),(3,3,6)]))) (RN (RL (1,[(0,0,4),(0,5,3)])) (RL (0,[(0,0,2),(3,5,4),(1,3,6)])))) (RN (RN (RL (0,[(1,1,2),(3,2,4),(1,3,6)])) (RL (0,[(3,2,4),(0,5,0)]))) (RN (RL (0,[(2,2,4),(1,5,1),(3,2,4)])) (RL (2,[(2,0,3),(3,3,4)])))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,2,4),(3,2,4)]))) (RN (RL (5,[(3,1,2)])) (RL (1,[(2,0,4),(3,5,3),(1,1,4),(3,3,7)])))) (RN (RN (RL (13,[])) (RL (0,[(0,2,4),(2,2,4),(1,6,1)]))) (RN (RL (0,[(1,1,2),(0,4,5),(2,0,6)])) (RL (0,[(1,1,2),(0,2,4),(0,0,5)]))))) (RN (RN (RN (RL (6,[(0,2,3)])) (RL (0,[(0,2,4),(1,5,1),(2,0,5)]))) (RN (RL (2,[(3,0,4)])) (RL (0,[(3,2,4),(3,5,0)])))) (RN (RN (RL (1,[(2,0,4),(3,5,3),(1,1,4)])) (RL (0,[(2,0,2),(2,2,4)]))) (RN (RL (2,[(0,0,4),(1,5,3)])) (RL (1,[(2,0,3)])))))) (RN (RN (RN (RN (RL (3,[(1,0,3)])) (RL (0,[(2,2,4),(3,2,4),(1,6,3)]))) (RN (RL (0,[(2,0,2),(1,5,4),(1,1,2)])) (RL (1,[(2,0,4),(1,1,4),(3,3,6)])))) (RN (RN (RL (0,[(2,0,4),(1,5,2)])) (RL (0,[(0,0,4),(2,0,4)]))) (RN (RL (0,[(2,2,4),(0,5,0),(1,1,6)])) (RL (1,[(0,0,4),(1,1,4),(3,3,6)]))))) (RN (RN (RN (RL (0,[(1,1,2),(0,2,4),(3,6,0)])) (RL (0,[(0,2,4)]))) (RN (RL (1,[(1,1,4),(3,3,4)])) (RL (1,[(2,0,3),(1,3,4)])))) (RN (RN (RL (0,[(1,1,2),(3,2,4),(3,4,5)])) (RL (0,[(3,2,4),(0,5,0),(1,3,6)]))) (RN (RL (0,[(1,1,2),(0,2,4),(1,4,5),(3,6,7)])) (RL (0,[(1,1,2),(0,2,4),(2,0,4)]))))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(0,0,4),(2,0,4)]))) (RN (RL (0,[(2,0,4),(1,1,2),(3,2,4)])) (RL (0,[(2,0,2),(1,1,2),(0,4,6)])))) (RN (RN (RL (0,[(2,0,4),(3,5,2)])) (RL (1,[(0,3,4),(2,3,4)]))) (RN (RL (1,[(0,0,4),(1,5,3)])) (RL (1,[(1,1,4),(0,3,4),(3,6,0),(0,0,5)]))))) (RN (RN (RN (RL (0,[(1,1,2),(3,2,4)])) (RL (1,[(1,1,4),(3,3,5)]))) (RN (RL (0,[(1,1,2),(2,2,4),(3,6,0)])) (RL (0,[(0,2,4),(1,5,1),(2,0,4)])))) (RN (RN (RL (0,[(0,2,4),(1,5,1)])) (RL (0,[(0,0,4),(1,1,2),(3,2,4)]))) (RN (RL (0,[(1,1,2),(0,2,4),(3,2,4)])) (RL (0,[(2,0,4),(1,1,2),(3,5,6)])))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(2,0,2)]))) (RN (RL (0,[(0,0,2),(1,5,1)])) (RL (1,[(2,0,4),(1,1,4),(3,3,4)])))) (RN (RN (RL (0,[(2,2,4),(3,2,4)])) (RL (0,[(0,0,4),(3,5,2)]))) (RN (RL (0,[(1,1,2),(0,2,4),(2,0,5)])) (RL (1,[(0,0,4),(3,5,3),(1,1,4)]))))) (RN (RN (RN (RL (1,[(2,0,3),(2,3,4)])) (RL (1,[(0,3,4),(1,5,1),(2,0,5)]))) (RN (RL (0,[(1,1,2),(3,2,4),(3,4,5),(1,6,7)])) (RL (0,[(0,0,2),(3,5,4)])))) (RN (RN (RL (0,[(1,1,2),(0,2,4),(2,5,6)])) (RL (1,[(1,3,4),(3,5,0)]))) (RL (0,[(1,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(1,2,4),(2,2,4)]))) (RN (RL (3,[(0,3,4),(1,5,0)])) (RL (0,[(2,0,2),(3,5,4),(1,1,2),(3,4,7)])))) (RN (RN (RL (0,[(0,2,4),(3,5,0)])) (RL (0,[(0,0,2),(1,5,1),(3,4,6)]))) (RN (RL (0,[(1,1,2),(0,4,5)])) (RL (1,[(1,1,4),(0,0,5)]))))) (RN (RN (RN (RL (3,[(0,3,4)])) (RL (2,[(2,3,4),(1,5,2)]))) (RN (RL (0,[(0,0,2),(1,1,2)])) (RL (1,[(2,0,4),(0,5,3)])))) (RN (RN (RL (0,[(2,0,2),(1,1,2)])) (RL (1,[(0,0,3)]))) (RN (RL (1,[(1,1,4),(0,3,4),(3,3,5)])) (RL (2,[(2,0,3),(0,4,5)])))))) (RN (RN (RN (RN (RL (4,[(1,0,3)])) (RL (0,[(0,0,2),(2,0,2)]))) (RN (RL (1,[(2,0,3),(3,5,4),(1,1,4)])) (RL (0,[(2,0,2),(1,1,2),(3,4,6)])))) (RN (RN (RL (0,[(2,0,4),(3,5,2),(1,1,2)])) (RL (0,[(0,0,4)]))) (RN (RL (1,[(0,0,4),(2,5,3),(1,1,6)])) (RL (2,[(2,0,4)]))))) (RN (RN (RN (RL (1,[(2,0,3),(1,1,4),(2,3,4)])) (RL (0,[(1,1,2),(2,4,5),(1,3,6)]))) (RN (RL (0,[(1,1,2),(1,4,5)])) (RL (0,[(2,0,4),(1,2,4)])))) (RN (RN (RL (1,[(1,1,4),(2,3,4),(3,3,5)])) (RL (0,[(0,0,4),(3,2,4),(1,6,3)]))) (RN (RL (0,[(1,1,2),(0,2,4),(1,4,5)])) (RL (1,[(1,1,4),(2,0,3)]))))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,0,2),(2,0,2),(1,1,2)]))) (RN (RL (0,[(2,0,4),(3,2,4),(1,6,3)])) (RL (1,[(2,0,4),(1,1,4),(0,0,6)])))) (RN (RN (RL (0,[(2,0,4),(1,5,2),(1,1,2)])) (RL (0,[(0,2,4),(3,2,4),(1,6,3)]))) (RN (RL (0,[(1,1,2),(2,0,5),(1,3,6)])) (RL (0,[(1,1,2),(0,2,4),(3,6,0),(0,0,5)]))))) (RN (RN (RN (RL (0,[(2,0,2),(1,5,4)])) (RL (1,[(1,1,4),(3,3,5),(2,0,6)]))) (RN (RL (0,[(1,1,2),(1,2,4)])) (RL (1,[(0,3,4),(2,0,3)])))) (RN (RN (RL (0,[(1,1,2),(2,0,5),(1,4,6)])) (RL (1,[(1,1,4),(0,0,3)]))) (RN (RL (1,[(0,0,4),(0,5,3),(1,1,4)])) (RL (1,[(2,0,3),(1,1,4),(0,5,6)])))))) (RN (RN (RN (RN (RL (11,[])) (RL (1,[(2,3,4),(3,5,0)]))) (RN (RL (1,[(0,0,4),(1,5,1)])) (RL (0,[(2,0,2),(1,1,2),(2,2,4)])))) (RN (RN (RL (0,[(2,0,4),(3,2,4)])) (RL (0,[(0,0,4),(1,5,2)]))) (RN (RL (0,[(1,1,2),(2,0,5),(2,4,6)])) (RL (3,[(2,0,3)]))))) (RN (RN (RN (RL (1,[(1,1,4),(0,3,4),(3,6,0)])) (RL (0,[(0,2,4),(0,5,0)]))) (RN (RL (0,[(1,1,2),(3,2,4),(0,4,5)])) (RL (1,[(0,0,4),(3,5,3)])))) (RN (RN (RL (1,[(0,3,4),(1,5,1)])) (RL (3,[(2,3,4)]))) (RL (1,[(0,0,4),(2,0,4),(1,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,2,4)]))) (RN (RL (0,[(0,2,4),(1,2,4)])) (RL (2,[(2,0,4),(3,5,3)])))) (RN (RN (RL (1,[(2,0,3),(1,5,4)])) (RL (0,[(0,2,4),(2,2,4)]))) (RN (RL (1,[(1,1,4),(0,3,5),(2,0,6)])) (RL (1,[(0,0,4),(2,5,3)]))))) (RN (RN (RN (RL (2,[(1,3,4)])) (RL (0,[(1,1,2),(3,4,5)]))) (RN (RL (1,[(2,0,4),(3,5,3)])) (RL (3,[(3,3,4),(1,5,2)])))) (RN (RN (RL (0,[(2,0,2),(3,5,4),(1,1,2)])) (RL (0,[(0,0,4),(1,1,2),(3,5,6)]))) (RN (RL (0,[(0,0,2),(1,5,4)])) (RL (2,[(1,0,4)])))))) (RN (RN (RN (RN (RL (2,[(3,3,4)])) (RL (1,[(3,3,4),(2,3,4)]))) (RN (RL (1,[(2,0,4),(1,5,3)])) (RL (0,[(1,1,2),(0,2,4),(2,0,2)])))) (RN (RN (RL (2,[(2,0,3)])) (RL (1,[(0,0,3),(2,0,3)]))) (RN (RL (0,[(2,2,4),(0,5,0)])) (RL (1,[(2,0,3),(1,5,4),(1,1,4)]))))) (RN (RN (RN (RL (2,[(0,3,4)])) (RL (2,[(0,0,4)]))) (RN (RL (0,[(0,2,4),(0,5,0),(1,1,2)])) (RL (2,[(0,0,4),(3,5,3),(1,2,6)])))) (RN (RN (RL (1,[(1,1,4),(2,3,4)])) (RL (0,[(2,0,4)]))) (RN (RL (0,[(1,1,2),(0,2,4),(3,4,5)])) (RL (1,[(1,1,4),(0,3,4),(2,0,3)]))))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (2,[(2,0,4),(3,0,4)]))) (RN (RL (1,[(2,0,3),(3,5,4)])) (RL (1,[(2,0,4),(1,1,4),(0,3,6)])))) (RN (RN (RL (0,[(2,0,4),(3,5,2),(1,1,6)])) (RL (0,[(1,1,2),(0,0,4)]))) (RN (RL (0,[])) (RL (0,[(1,1,2),(2,0,5)]))))) (RN (RN (RN (RL (2,[(0,0,4),(2,0,4)])) (RL (0,[(1,1,2),(2,4,5)]))) (RN (RL (1,[(1,1,4),(3,3,4),(3,6,0)])) (RL (1,[(0,3,4),(1,5,1),(2,0,3)])))) (RN (RN (RL (1,[(0,3,4),(3,5,0)])) (RL (0,[(0,0,4),(1,2,4)]))) (RN (RL (0,[(1,1,2),(0,2,4),(3,2,4),(1,7,3)])) (RL (2,[(2,0,3),(3,5,4),(3,3,4)])))))) (RN (RN (RN (RN (RL (2,[(2,0,3),(3,5,4)])) (RL (0,[(0,0,2)]))) (RN (RL (1,[(2,0,4),(1,5,3),(1,1,4)])) (RL (0,[(0,2,4),(2,0,2)])))) (RN (RN (RL (0,[(3,2,4),(1,5,3)])) (RL (0,[(0,0,4),(3,5,2),(1,1,6)]))) (RN (RL (1,[(1,1,4)])) (RL (0,[(0,0,2),(3,5,4),(1,1,2)]))))) (RN (RN (RN (RL (2,[(0,0,4),(3,3,5)])) (RL (3,[(1,0,3),(3,4,5)]))) (RN (RL (1,[(0,0,4),(0,5,3),(1,1,6)])) (RL (0,[(1,1,2)])))) (RN (RN (RL (1,[(1,1,4),(0,3,4)])) (RL (0,[(1,2,4),(3,5,0)]))) (RL (1,[(1,3,4)])))))))))
def stop_t : Tabs := (253,66,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (1,2))) (RL (7,5))) (RN (RL (39,43)) (RL (48,52)))) (RN (RN (RL (1,9)) (RL (1,4))) (RN (RL (7,6)) (RL (3,9))))) (RN (RN (RN (RL (1,5)) (RL (42,10))) (RN (RL (54,58)) (RL (38,34)))) (RN (RN (RL (35,34)) (RL (42,6))) (RN (RL (32,8)) (RL (1,41)))))) (RN (RN (RN (RN (RL (32,0)) (RL (39,47))) (RN (RL (42,43)) (RL (48,50)))) (RN (RN (RL (42,40)) (RL (11,43))) (RN (RL (32,40)) (RL (15,13))))) (RN (RN (RN (RL (22,18)) (RL (48,56))) (RN (RL (11,10)) (RL (11,41)))) (RN (RN (RL (32,36)) (RL (15,43))) (RN (RL (26,10)) (RL (33,37))))))) (RN (RN (RN (RN (RN (RN (RL (16,0)) (RL (54,62))) (RL (31,43))) (RN (RL (3,2)) (RL (1,37)))) (RN (RN (RL (32,34)) (RL (38,14))) (RN (RL (26,18)) (RL (11,5))))) (RN (RN (RN (RL (16,18)) (RL (27,43))) (RN (RL (3,34)) (RL (11,25)))) (RN (RN (RL (46,58)) (RL (11,13))) (RN (RL (26,58)) (RL (33,41)))))) (RN (RN (RN (RN (RL (3,18)) (RL (32,2))) (RN (RL (19,18)) (RL (26,24)))) (RN (RN (RL (22,6)) (RL (16,8))) (RN (RL (42,2)) (RL (7,9))))) (RN (RN (RN (RL (11,9)) (RL (42,14))) (RN (RL (42,58)) (RL (33,43)))) (RN (RN (RL (38,6)) (RL (32,4))) (RN (RL (42,34)) (RL (3,5)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0:=[([w108,w0,w3,w6,w4,w5],[68,1,2,6,15,21,17,71,8,20,25,12,67,63,10,49,189]),([w0,w3,w15,w98,w6,w4,w5],[1,6,11,19,2,14,3,68,4,314,69]),([w0,w3,w15,w6,w28],[68,1,2,186,6,11,47,67,20,21,7,5,28]),([w39,w108,w0,w3,w6,w4],[71,25,12,6,8,1,2,85,161,4,67]),([w0,w3,w15,w6,w4,w100],[68,1,2,3,36,19,14,85,175,11,71,4]),([w40,w0,w33,w6,w4,w5],[68,1,2,6,3,17,20,11,5,14,296,12,297,71,22,67,75]),([w0,w3,w15,w6,w140,w5],[68,1,2,3,6,19,11,21,17,7,18,5,133,171,85,71]),([w39,w0,w3,w65,w6,w4],[68,1,2,3,6,16,8,260,67,12,25,261,19,4,14]),([w40,w0,w33,w15,w6,w4,w5],[1,2,6,19,14,3,68,65,12,4,71,67])]
noncomputable def stop_D6:=(BL stop_G6x0)
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LL stop_B stop_W stop_I5 stop_C6x0)
noncomputable def stop_G7x0:=[([w19,w0,w3,w1,w2,w28,w5],[68,1,12,7,9,5,13,2,67,18,136,11,80,10,21,15,61,92,111,69]),([w145,w0,w3,w93,w2,w4,w5],[67,14,1,6,33,9,25,223,226,228,2,12,3,81,4,22,29,98]),([w0,w3,w2,w6,w227,w5],[68,1,67,8,13,10,16,49,220,5,9,34,79]),([w0,w3,w2,w6,w28,w5],[68,1,2,67,8,13,10,127,15,30,40,5,9,21,0]),([w18,w0,w3,w6,w28,w5],[68,13,67,10,15,127,8,1,5,30,92,0])]
noncomputable def stop_G7x1:=[([w106,w0,w3,w15,w6,w4,w5],[71,25,12,6,8,3,129,183,11,67,1,2,19,4,14,70]),([w0,w3,w76,w15,w4,w5],[71,72,229,8,6,35,5,39,1,7,20,3,36,69,70]),([w107,w0,w3,w1,w4,w5],[67,69,72,135,10,5,9,1,6,7,20,44,81,80]),([w0,w3,w2,w6,w4,w5,w83],[68,1,2,10,8,16,20,14,7,67,5,141,146,22,9,15]),([w0,w3,w2,w6,w4,w5,w100],[68,1,2,71,10,8,5,79,120,4,67,0])]
noncomputable def stop_G7x2:=[([w0,w3,w65,w6,w4,w5],[67,19,11,15,14,75,118,117,1,2,6,4,68,78,0]),([w18,w0,w49,w3,w6,w4],[68,13,2,67,17,6,8,3,249,21,47,20,30,7,5,10,69]),([w19,w0,w3,w2,w98,w6,w4,w5],[1,12,17,19,10,3,14,11,68,2,18,6,82,4,76]),([w0,w3,w15,w6,w4,w5,w141],[68,1,2,6,11,19,67,85,188,21,15,4,3,71,0]),([w20,w0,w3,w65,w6,w4,w5],[68,18,2,67,15,11,16,7,118,117,19,14,17,12,1,4]),([w20,w0,w3,w15,w6,w4,w5],[68,18,2,67,11,5,16,103,270,19,14,69,17,12,1,4,27]),([w20,w0,w3,w6,w4,w5,w83],[68,18,2,5,7,14,11,16,8,141,146,1,13,15,67,21,4]),([w19,w18,w0,w3,w6,w4],[68,1,2,137,7,92,21,5,3,18,12,16,13,4,67,75])]
noncomputable def stop_G7x3:=[([w0,w3,w1,w15,w2,w28],[68,67,11,232,1,43,70,6,20,28,72,95,80,0]),([w29,w0,w3,w1,w2,w28],[68,67,8,205,23,70,43,6,20,31,21,28,72,80]),([w39,w0,w38,w3,w6,w4,w5],[68,1,2,3,67,6,33,25,12,303,301,4,22,8,32,14]),([w39,w20,w0,w3,w6,w4,w5],[68,76,25,12,11,15,8,269,268,2,1,4,3,67,75,0]),([w29,w20,w0,w3,w6,w4,w5],[68,18,2,67,8,3,5,272,273,23,9,31,69,12,16,4,22,14,75]),([w84,w0,w3,w15,w6,w4,w5],[68,18,2,3,19,8,14,177,85,11,71,5,6,4,67,103,75,0]),([w19,w0,w3,w15,w6,w4,w5],[76,1,12,7,11,67,5,19,318,317,2,68,18,4,10,27,14,319,0]),([w40,w0,w3,w15,w6,w4,w5],[1,2,75,5,3,19,14,93,96,67,18,12,71,4,11,68,69,0]),([w39,w18,w0,w3,w6,w4,w5],[71,25,12,6,68,8,125,124,13,10,21,3,4,2,67,0])]
noncomputable def stop_G7x4:=[([w168,w0,w3,w2,w6,w4,w5],[68,1,2,3,6,8,67,25,12,246,247,4,22,32,14]),([w0,w3,w1,w2,w230,w5],[67,278,15,287,9,5,286,27,1,13,10,8,30,37,21]),([w18,w0,w3,w97,w6,w4],[68,13,2,17,6,160,3,11,47,67,21,20,30,1,7,5,69]),([w149,w0,w3,w1,w2,w28,w5],[101,80,5,18,9,37,6,15,13,211,10,133,1,21,28,67,70])]
noncomputable def stop_G7x5:=[([w112,w0,w3,w6,w4,w5],[68,13,67,10,15,306,7,305,21,3,1,4,6,34]),([w0,w3,w2,w98,w6,w4,w5],[68,1,2,3,6,11,19,14,21,313,315,4,82,76,7,0]),([w0,w33,w3,w15,w6,w4,w5],[68,1,2,3,19,14,6,293,295,71,5,4,67,64,10,70,0])]
noncomputable def stop_G7x6:=[([w20,w0,w38,w6,w4,w5],[67,200,192,6,33,16,5,3,2,12,23,18,77,4,22,56,54,55,8,34,90,202]),([w104,w0,w3,w6,w4,w5],[68,13,2,3,67,6,8,17,271,21,20,30,10,16,7,5,74]),([w0,w122,w3,w6,w4,w5],[68,1,2,3,7,307,5,30,71,10,20,67,21,17,13,51]),([w0,w3,w79,w6,w4,w5],[68,1,2,3,10,104,52,21,7,14,5,20,13,30,17,67,76]),([w0,w3,w2,w6,w4,w100],[68,1,2,3,79,36,120,8,18,71,5,4,34,0]),([w106,w0,w3,w15,w4,w5],[71,67,129,5,7,62,1,6,8,20,3,39,36,28,69]),([w18,w0,w3,w15,w6,w4],[68,1,187,6,185,11,3,67,22,36,19,4,28,34,7,69,0]),([w20,w0,w3,w97,w6,w4,w5],[68,18,2,67,17,11,3,5,7,21,19,20,14,8,265,266,15]),([w0,w3,w2,w139,w4,w5],[70,67,106,107,6,20,3,1,2,68,22,5,36,34,74]),([w152,w0,w3,w2,w6,w4,w5],[68,1,2,3,67,7,5,18,12,11,165,166,4,22,14,71]),([w0,w49,w3,w1,w2,w28],[68,67,8,252,5,13,7,43,1,6,9,30,10,28,21,70]),([w18,w0,w3,w76,w4,w5],[71,72,10,191,35,1,70,39,6,20,3,69])]
noncomputable def stop_G7x7:=[([w107,w0,w3,w1,w2,w4],[68,67,8,135,23,70,43,6,20,31,42,29,69,80]),([w19,w0,w3,w78,w6,w4,w5],[76,1,12,7,67,5,11,19,140,108,2,68,18,4,10,9,14,3,82,308]),([w19,w0,w3,w1,w2,w28],[68,1,12,7,136,5,9,2,26,37,18,30,80,4,11,10,21,67,97]),([w0,w3,w1,w2,w228,w5],[68,67,8,3,25,253,15,7,13,6,30,21,9])]
noncomputable def stop_G7x8:=[([w0,w3,w2,w6,w226,w4],[68,1,3,67,8,6,176,7,5,19,4,9,34,79]),([w19,w18,w0,w3,w6,w4,w5],[68,76,1,2,5,137,92,67,18,7,12,13,10,21,4,75]),([w39,w0,w3,w15,w6,w4,w5],[71,25,12,6,8,67,190,180,11,1,2,70,19,4,14]),([w19,w0,w3,w79,w6,w4,w5],[76,68,1,2,7,104,302,10,3,18,67,12,4,5]),([w144,w0,w3,w2,w6,w4,w5],[68,1,2,76,3,311,312,6,11,25,8,7,12,4,9,67]),([w0,w121,w3,w6,w4,w5],[67,19,14,75,158,5,2,184,3,1,16,6,4,11,32,40,8,143]),([w0,w3,w2,w6,w140,w5],[68,1,2,3,79,6,168,13,11,21,7,9,15,34,71,0]),([w19,w0,w3,w2,w139,w4,w5],[76,1,12,26,7,11,67,5,25,107,2,106,23,4,10,68,82]),([w19,w0,w3,w2,w81,w4,w5],[76,1,12,9,7,5,67,10,25,2,281,282,4,11,44,70,91,68]),([w40,w0,w3,w2,w6,w4,w5],[68,1,2,3,67,11,5,18,12,93,96,69,4,22,14,71]),([w40,w0,w3,w2,w81,w4,w5],[67,14,1,5,11,9,25,3,2,225,72,213,71,12,68,4,22,29,69,93])]
noncomputable def stop_G7x9:=[([w0,w3,w212,w2,w4,w5],[67,163,8,81,162,26,3,20,2,9,12,16,1,22,5,29,34,74]),([w0,w123,w3,w2,w6,w4,w5],[68,1,2,71,5,3,153,154,4,67,8]),([w0,w186,w3,w2,w6,w4,w5],[68,1,2,71,5,3,215,216,4,6,33,8,67]),([w20,w0,w33,w6,w4,w5],[68,20,2,3,17,6,264,263,13,14,11,8,15,5,73]),([w0,w3,w78,w6,w4,w5],[67,19,11,14,75,108,140,1,6,2,3,4,9,68,98,69]),([w0,w3,w202,w2,w4,w5],[67,24,81,173,9,172,20,6,32,3,1,16,22,5,2,74]),([w40,w0,w3,w6,w4,w5],[75,1,2,5,3,93,96,12,71,67,18,11,68,4,22,14,69,0]),([w39,w18,w0,w3,w6,w4],[68,1,2,125,6,124,8,21,3,25,12,16,22,4,67,0]),([w0,w3,w207,w2,w4,w5],[69,70,1,2,6,5,242,3,20,8,67,36,7,74])]
noncomputable def stop_D7:=(BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BL stop_G7x2))) (BN (BN (BL stop_G7x3) (BL stop_G7x4)) (BL stop_G7x5))) (BN (BN (BL stop_G7x6) (BL stop_G7x7)) (BN (BL stop_G7x8) (BL stop_G7x9))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LL stop_B stop_W stop_I6 stop_C7x2))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4)) (LL stop_B stop_W stop_I6 stop_C7x5))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7)) (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9))))
noncomputable def stop_G8x0:=[([w0,w3,w1,w15,w4,w5,w44],[67,69,1,5,2,27,10,7,72,35,20,134,39,6,3,70,0]),([w0,w3,w15,w6,w4,w5],[1,6,2,19,11,130,83,14,5,3,16,75,67,4,27,40,69,78,89,0]),([w20,w0,w3,w1,w15,w2,w4,w5],[68,67,11,12,16,5,7,19,274,24,275,18,69,1,4,2,9,70,0]),([w29,w0,w3,w76,w2,w4,w5],[71,67,23,8,31,6,139,3,131,4,36,17,28,69,74,70,0]),([w0,w3,w1,w2,w4,w5,w232],[67,179,15,13,9,31,182,169,181,10,1,6,41,4,7,32,17,38,3])]
noncomputable def stop_G8x1:=[([w29,w20,w0,w3,w1,w2,w4,w5],[68,67,8,12,245,5,235,7,3,69,23,31,18,4,2,27,84,70,0]),([w0,w3,w1,w2,w4,w5,w83],[256,1,5,2,9,88,142,259,24,10,13,59,15,68,35,4,7,16,67,0]),([w20,w0,w3,w1,w2,w65,w4,w5],[68,67,15,19,11,24,7,16,151,150,9,18,5,26,12,1,4,2,27,88,0]),([w153,w0,w3,w2,w6,w4,w5],[68,67,13,10,79,218,16,3,1,4,6,9,5,7,50,34,86,70,99,0]),([w19,w0,w3,w1,w15,w2,w4,w5],[69,67,19,24,11,7,5,26,12,25,279,280,283,68,1,4,2,0]),([w40,w0,w3,w1,w15,w2,w4,w5],[67,19,24,11,5,7,9,3,12,25,16,100,122,123,69,1,2,4,29,68,0]),([w20,w0,w3,w1,w2,w4,w5,w83],[68,12,18,5,16,8,7,9,11,142,88,2,27,1,13,24,67,32,4,56,15,0]),([w0,w3,w1,w2,w65,w4,w5],[67,19,11,24,15,84,262,151,27,150,1,6,41,4,7,26,68,0])]
noncomputable def stop_G8x2:=[([w0,w3,w15,w2,w6,w4,w5],[67,19,11,14,83,130,6,1,3,2,16,68,5,4,75,17,9,42,78,91,0]),([w29,w0,w3,w2,w6,w4,w5],[67,23,8,31,155,157,6,3,1,2,68,5,17,71,94,4,22,36,45,14,69,0]),([w39,w0,w3,w2,w6,w4,w5],[1,6,2,68,8,17,3,214,217,71,67,25,12,15,10,14,4,22,50,78,83,0]),([w0,w3,w15,w2,w81,w4,w5],[67,19,11,14,72,121,128,3,1,2,16,4,132,9,5,17,29,74,70,83,0]),([w29,w18,w0,w3,w1,w4,w5],[72,69,5,10,113,9,35,26,39,1,6,7,20,3,70,0]),([w0,w49,w3,w1,w2,w4,w44],[68,67,8,250,5,69,1,6,7,20,29,10,16,17,9]),([w0,w3,w1,w2,w28,w5],[114,8,5,9,66,68,2,10,15,1,212,13,119,7,67,30,101,0]),([w18,w0,w3,w1,w2,w28,w5],[101,67,13,10,15,68,114,39,1,70,28,38,72,95,0])]
noncomputable def stop_G8x3:=[([w19,w18,w0,w3,w1,w2,w4],[68,1,7,2,97,112,15,9,26,18,12,3,84,13,41,4,67,69,0]),([w112,w0,w3,w1,w2,w4,w5],[68,67,10,13,15,289,27,288,9,33,3,41,4,7,8,6,38,0]),([w19,w0,w3,w1,w2,w4,w44],[68,12,1,69,5,10,284,3,29,20,7,51,285,42,35,9,73,67]),([w18,w0,w49,w3,w1,w2,w4],[68,67,13,15,8,251,3,7,111,9,41,4,10,28,38,6,73,70,69,0])]
noncomputable def stop_G8x4:=[([w167,w0,w3,w1,w2,w4,w5],[67,69,23,31,8,241,243,3,25,33,35,32,12,9,4,6,36,28,74,70,73,0]),([w18,w0,w3,w6,w4,w5],[1,6,15,2,126,7,89,10,68,21,13,14,67,3,41,4,74,70,83,0]),([w0,w3,w1,w2,w79,w4,w5],[68,1,2,5,3,10,109,52,7,102,26,13,69,4,38,70,67,0]),([w0,w38,w3,w6,w4,w5],[1,3,2,14,148,40,99,77,5,23,67,21,13,10,15,33,4,8,26,68,149,304,0]),([w20,w0,w3,w6,w4,w5],[77,1,3,2,5,116,115,16,12,13,21,68,8,15,14,6,4,11,74,0]),([w0,w3,w1,w2,w222,w4,w5],[68,67,8,3,240,70,1,6,20,69,17,32,9])]
noncomputable def stop_G8x5:=[([w0,w38,w3,w2,w6,w4,w5],[68,67,3,1,2,6,33,148,20,30,7,5,22,8,17,60,9,149,0]),([w20,w0,w3,w2,w6,w4,w5],[68,18,2,3,116,5,115,8,16,13,14,17,73,12,4,58,11,9,67,69,0]),([w40,w0,w3,w1,w2,w4,w5],[100,5,122,68,9,7,26,3,1,2,16,11,67,123,18,12,69,4,22,29,24,0]),([w143,w0,w3,w1,w2,w4,w5],[67,23,31,98,174,294,9,5,7,32,16,1,2,3,8,26,37,4,22,17,24,147,0]),([w18,w0,w3,w2,w6,w4,w5],[68,67,13,10,15,89,126,7,17,3,1,4,6,9,45,34,70,0]),([w0,w3,w2,w81,w4,w5],[121,8,5,17,2,14,128,9,3,70,20,10,16,13,67,132,74,1,72,73,0]),([w0,w3,w2,w97,w6,w4,w5],[67,19,11,14,164,167,6,17,1,3,7,68,5,2,4,9,78,48,83,91,0])]
noncomputable def stop_G8x6:=[([w18,w0,w3,w1,w15,w2,w4],[68,67,11,231,233,3,16,70,22,29,1,19,4,6,28,38,72,0]),([w0,w121,w3,w1,w2,w4,w5],[67,19,24,91,224,159,16,5,7,8,26,2,3,1,4,11,32,37,9,29,100,0]),([w19,w18,w0,w3,w1,w2,w4,w5],[68,69,12,18,15,10,67,112,9,97,13,1,41,4,2,84,70,0]),([w19,w0,w3,w1,w78,w2,w4,w5],[69,67,19,24,11,7,26,5,12,105,82,138,18,68,1,4,2,3,0]),([w0,w123,w3,w1,w2,w4,w5],[71,1,2,5,9,16,7,147,3,199,68,4,67,8,17,44,0])]
noncomputable def stop_G8x7:=[([w0,w3,w2,w6,w4,w5,w44],[68,67,8,13,6,2,152,20,30,40,7,5,10,42,17,69,3,71,89]),([w0,w3,w2,w6,w4,w5,w141],[68,1,2,6,79,156,21,15,13,10,8,4,16,48,34,3,71,87,67,78,0]),([w29,w0,w3,w1,w15,w4,w5],[69,72,5,230,9,26,35,39,1,6,8,7,20,29,36,3,28,0]),([w84,w0,w3,w2,w6,w4,w5],[68,18,2,3,298,33,79,11,13,5,14,6,4,9,17,15,310,99,67,77,0]),([w18,w0,w3,w1,w4,w5,w44],[68,67,10,13,197,35,39,69,6,70,20,29,1,28]),([w19,w0,w3,w2,w6,w4,w5],[1,2,77,299,316,17,7,68,3,10,11,76,67,18,12,14,69,41,4,13,9,110,0]),([w0,w3,w1,w78,w2,w4,w5],[67,19,11,24,84,82,105,5,16,138,1,6,7,4,42,26,68,69,0])]
noncomputable def stop_G8x8:=[([w0,w33,w3,w2,w6,w4,w5],[68,1,2,3,291,17,292,6,13,5,14,4,77,10,9,15,81,74,67,0]),([w0,w49,w3,w2,w6,w4,w5],[67,14,13,77,234,248,17,8,3,6,23,2,4,10,69,9,68,143,0]),([w0,w3,w1,w15,w2,w4,w44],[68,67,11,134,1,43,70,6,20,30,42,29,16,3,69,72,0]),([w29,w0,w3,w1,w2,w4,w44],[68,67,8,196,23,70,43,30,6,20,29,17,28,69,71])]
noncomputable def stop_G8x9:=[([w0,w3,w93,w2,w4,w5],[77,1,3,2,9,145,14,144,40,46,23,10,67,13,15,27,4,90,81,0]),([w142,w0,w3,w1,w2,w4,w5],[68,12,18,7,3,8,258,15,257,9,13,10,24,5,26,16,4,2,17,27,67,88]),([w0,w187,w3,w1,w2,w4,w5],[68,67,3,195,33,6,9,69,5,1,7,20,17,70]),([w19,w0,w49,w1,w2,w4,w5],[69,67,237,9,238,8,7,20,25,35,12,33,2,44,73]),([w19,w0,w3,w1,w2,w79,w4,w5],[68,69,12,1,5,7,26,10,109,102,11,2,3,18,4,67,0]),([w29,w18,w0,w3,w1,w2,w4],[68,67,8,113,206,3,16,70,23,31,22,4,6,45,28,72,69,0]),([w20,w0,w38,w1,w2,w4,w5],[67,23,90,16,201,204,5,7,6,18,3,57,2,12,4,22,46,54,55,8,44,29,9,38,73,0]),([w0,w38,w3,w93,w2,w4,w5],[67,14,23,77,3,145,144,40,1,6,9,33,2,4,22,46,90]),([w104,w0,w3,w1,w2,w4,w5],[68,67,53,13,8,3,255,276,5,10,32,16,4,6,9,7,38,0]),([w0,w3,w76,w2,w4,w5],[139,8,5,131,10,71,2,3,1,16,31,27,23,70,7,4,22,74,28,24,69,81,67,0]),([w0,w122,w3,w1,w2,w4,w5],[68,1,2,7,3,5,26,277,9,208,13,15,4,72,69,10,38,0])]
noncomputable def stop_D8:=(BN (BN (BL stop_G8x0) (BN (BN (BL stop_G8x1) (BL stop_G8x2)) (BL stop_G8x3))) (BN (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BL stop_G8x6)) (BN (BL stop_G8x7) (BN (BL stop_G8x8) (BL stop_G8x9)))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2)) (LL stop_B stop_W stop_I7 stop_C8x3))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)) (LL stop_B stop_W stop_I7 stop_C8x6)) (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9)))))
noncomputable def stop_G9x0:=[([w19,w0,w3,w1,w2,w4,w5],[18,7,9,12,254,110,309,73,24,15,26,13,3,69,1,6,5,2,23,4,10,11,17,29,0]),([w0,w38,w3,w1,w2,w4,w5],[1,5,31,3,73,210,219,222,37,2,23,67,9,13,15,27,24,4,8,10,7,0]),([w20,w0,w3,w1,w2,w4,w5],[18,5,12,3,68,209,9,8,7,267,16,73,300,24,27,13,1,6,2,4,11,15,0]),([w0,w49,w3,w1,w2,w4,w5],[13,53,9,24,236,239,2,32,244,73,5,1,67,3,23,4,10,8,17,7,0]),([w0,w3,w2,w6,w4,w5],[1,6,2,3,8,290,14,40,178,23,5,17,77,13,10,15,74,4,0]),([w18,w0,w3,w1,w2,w4,w5],[13,6,15,2,68,119,7,26,207,10,1,87,9,8,24,67,5,27,3,4,37,28,73,86,94,0]),([w0,w3,w1,w15,w2,w4,w5],[1,6,5,2,221,227,94,11,19,24,16,9,84,67,3,7,4,15,27,37,29,78,87,0]),([w29,w0,w3,w1,w2,w4,w5],[23,6,5,31,198,203,78,8,69,16,1,2,27,3,10,7,67,9,37,4,22,17,28,24,73,94,86,0]),([w0,w3,w1,w2,w4,w5,w44],[1,6,5,2,68,8,193,35,194,15,86,10,13,7,27,31,69,4,29,37,9,38,3,73,67,87,78,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
noncomputable def stop_G10x0:=[([w0,w3,w1,w2,w4,w5],[1,6,5,9,2,3,170,95,74,37,24,13,7,8,73,10,15,27,23,4,17,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (18389529011332347765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 339226935308104856013047825526062086005
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨1, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨1, by omega⟩ ⟨5, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨5, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨1, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨5, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨7, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127795__k13

theorem PEqualNP.Outside.V_meta_127795__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389529011332347765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389529011332347765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127795__k13.Main.upper, PEqualNP.Outside.V_meta_127795__k13.LB.lower⟩
