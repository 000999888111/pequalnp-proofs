import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130395__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x7722772277227722772277227722772277227722772277227722772277227722
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x3333ff003333ff003333ff003333ff003333ff003333ff003333ff003333ff00
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf0fff000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff00
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xaa00aaffaaffaa00aa00aaffaaffaa00aa00aaffaaffaa00aa00aaffaaffaa
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff0000ffffff0000ff0000ffffff0000ff0000ffffff0000ff0000ffffff00
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x5702570257025702570257025702570257025702570257025702570257025702
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x3333772233337722333377223333772233337722333377223333772233337722
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa2a2a2a202020202a2a2a2a202020202a2a2a2a202020202a2a2a2a202020202
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x22002277227722002200227722772200220022772277220022002277227722
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xaa00aa5f0a5f0a00aa00aa5f0a5f0a00aa00aa5f0a5f0a00aa00aa5f0a5f0a
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff00aaffffffaa00ff00aaffffffaa00ff00aaffffffaa00ff00aaffffffaa
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf0f5f0a0f0f5f0a0f0f5f0a0f0f5f0a0f0f5f0a0f0f5f0a0f0f5f0a0f0f5f0a
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x303ff000303ff000303ff000303ff000303ff000303ff000303ff000303ff00
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf3f3000003030000f3f3000003030000f3f3000003030000f3f3000003030000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x3300003333ff00003300003333ff00003300003333ff00003300003333ff00
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff00000f0fff0000ff00000f0fff0000ff00000f0fff0000ff00000f0fff00
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x303570203035702030357020303570203035702030357020303570203035702
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa200a25702570200a200a25702570200a200a25702570200a200a257025702
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xf3f3a2a203030202f3f3a2a203030202f3f3a2a203030202f3f3a2a203030202
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x33002233337722003300223333772200330022333377220033002233337722
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff00aa0f0f5f0a00ff00aa0f0f5f0a00ff00aa0f0f5f0a00ff00aa0f0f5f0a
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf300000303ff0000f300000303ff0000f300000303ff0000f300000303ff00
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf300a20303570200f300a20303570200f300a20303570200f300a203035702
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (3, 1), (2, 10), (11, 9), (11, 10)]
def r1sG : List Nat := [0, 0, 3, 2, 11, 11]
def r2sG : List Nat := [1, 8, 1, 10, 9, 10]
def mpG : Nat := 0x3f
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30f34
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3aa15
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

def isoMv_13 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_13 : Lower dom_13 roots_13 goal_13 4 :=
  lower_iso isoMv_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_26 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_28 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_41 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_41 : Lower dom_41 roots_41 goal_41 4 :=
  lower_iso isoMv_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_56 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_13

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_26

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (5, 1), (5, 37), (7, 39), (32, 33), (35, 33), (35, 39), (36, 37), (38, 39)]
def r1sG : List Nat := [0, 3, 5, 5, 7, 32, 35, 35, 36, 38]
def r2sG : List Nat := [1, 1, 1, 37, 39, 33, 33, 39, 37, 39]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000f0000000f0cc000000ccaa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831cb48de
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe398a43ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (3, 1), (2, 10), (40, 8), (11, 9), (41, 9), (11, 10), (42, 10), (32, 33), (35, 33), (41, 33)]
def r1sG : List Nat := [0, 0, 3, 2, 40, 11, 41, 11, 42, 32, 35, 41]
def r2sG : List Nat := [1, 8, 1, 10, 8, 9, 9, 10, 10, 33, 33, 33]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x36835fef
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00f0f00000000c0c00000c0ca0a00000a0a00f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x7114
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9f0f505acce460f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fae00188e65e05
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbc0e117b8d8199873869959f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (5, 1), (4, 12), (5, 37), (40, 8), (13, 9), (41, 9), (13, 12), (44, 12), (32, 33), (41, 33), (36, 37), (45, 37)]
def r1sG : List Nat := [0, 0, 5, 4, 5, 40, 13, 41, 13, 44, 32, 41, 36, 45]
def r2sG : List Nat := [1, 8, 1, 12, 37, 8, 9, 9, 12, 12, 33, 33, 37, 37]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 21
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd69d61bfb545d4df16f66d2a69388dd977cfcbb96742cca95b0734f8bd349dd86e53fdb8325b32f81bc4b2e80b37b3d6fd065af6105323b604178c05d45a58f5c81ec144a244add37649c762d41973007618990
  | 5, 0 => 0xddb0cf78b77acba7b229b2e9a8aa46bba69388dd9877aea990d2d7508c23bb3080b37b3d8009a0d87fefc1c271248e4e6d6501a26be951bd5044673d1780e5a3
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80800000808333300002020cc000000cc0111100001111cccc0000c0c33330000000088880000888803300000033
  | 0, 1 => 0x8080000080a2220000202088000000880313100003131c0c00000c0c03030000030300000000cccf32200003322
  | 0, 2 => 0x323200003232cccc0000888b33300003300ccc00000ccc000000000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x12c8042ac8941216d4114e441148a411581412c204584094104e04284e94105404285494120a74308a14188a44188204
  | 4, 0, 1 => 0x1143041142f41142e4115644115844
  | 5, 0, 0 => 0x1168b0a8c45585445585aa22ac245008ab224c455854022ac292115615009610208ab081405585280114274008a15209055854512ac2a0188a14
  | 6, 0, 0 => 0x115614
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x8553ff4af8162bfff3ea0a75141f
  | 0, 1 => 0x22029d4a70377fcd70ca3057ebf4
  | 0, 2 => 0x3bdcffd3fe0eff0003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc043c100fa832afc63c10f357c15
  | 0, 1 => 0x3317c10030333acc60ce70fbffff
  | 0, 2 => 0x3fddf357ffacfe80e7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 18
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbaae5a5fa516518f4648a34ea773f6abbebc898b619c79db1f91fd690f4249c90d2d7507fefc1c271248e4e6d6501a266b0c1bc5d674b9b561e0fef43fba32d1780e5a3069dd015
  | 5, 0 => 0xda2fe0ca6f5bcf9547453ff3376cf2bb1ab71f56111e74520d5ee7a6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x24137
  | 5, 0 => 0x38
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 0, 1)] (by decide +kernel) (by decide +kernel) low_56

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_30 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_54 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

def isoMv_58 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_60 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 7 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_30

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (3, 1), (5, 1), (2, 10), (4, 12), (5, 37), (6, 14), (7, 39), (40, 8), (11, 9), (13, 9), (41, 9), (11, 10), (42, 10), (13, 12), (44, 12), (15, 14), (46, 14), (32, 33), (35, 33), (41, 33), (35, 39), (36, 37), (45, 37), (38, 39), (47, 39)]
def r1sG : List Nat := [0, 0, 3, 5, 2, 4, 5, 6, 7, 40, 11, 13, 41, 11, 42, 13, 44, 15, 46, 32, 35, 41, 35, 36, 45, 38, 47]
def r2sG : List Nat := [1, 8, 1, 1, 10, 12, 37, 14, 39, 8, 9, 9, 9, 10, 10, 12, 12, 14, 14, 33, 33, 33, 39, 37, 37, 39, 39]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 8
  | 5 => 97
  | 6 => 118
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb27cc295acebd891a336aa00864d5b8b63f947ae3e4638303c66c6280dceae54
  | 5, 0 => 0xb371c3aaad398331acf9a60eab8006afa78c522f9fe509039fbc9ef999c0d1c2977e2cf19725645b965ead8592f67796929daf00926e719391d6f82a8e0dddbd8d4a392c8c322c8f8a8ca6be8842abe785321a0b826ecba0813791a57b0f546c770e328a74d1507e740f5e8f73e08cad7050732170499b236b9134b1677147786658f89464d39b41611226aa609723715e495eb15c0f6e165ac1016b584653a95782af18504383644fb1a4e848bdf19b48b7199d465417d6459891d33ba04c2738a43437371896cc36e4258f2cc0eefc1b8af34b1b13ed9d18227aa9171b592b1650205a112f477a0f8615460c678d7c0ae04f58065899fd052e6d7600a6b81b
  | 5, 1 => 0xf8df4076f823fef6f3b8b91ff336fe24eebd9ed4eea3818feae74cebea35e979e9932b91e7b08ef1e69d9803e48a8095e3bda8dce3010d45dec61877dba790add5ac9317d48c2794d0917d70cd45b705c8be01aac7110009c354cb65c05430d2becd160abeb7e5e1be0a35fbbdf12f0bbda1d84bbd5c0f4cbcf9dc1eb9c0d36eb70a2e66
  | 6, 0 => 0x86e3004080538a1c7fa40e6c7cb1d1a97c1ba1ea78fd1a20759fbe6d7459c62973774c1c71f6c4627167d63b6eef96c16d13ab906ce020e0683a5af2643bcb1262887910626ee82d60e5074d5f507eba5ac8c95f59b5b701573077e954ddcc1a4f36a8fa4d81105f4c17aa6e4bf1d4da4a9c29114986315f4970cc8e45dc8d8144dfc19e443e8d7143aa6ef040a7d96c3c699caa3c2024113b28c1d23adc66a73865a6a33654b14c3602a4dc33bd1423337bce43315a125c30e710b82deb890a2ac1145c2a9fc29f28fe883823941d5b21de4b0820aed6ff0e7023560d8a78630a68c5030a53b1a809e86dfb09c790d6053fdb7b04e47804030151790248eeed
  | 6, 1 => 0xff34a24cfb1f86a4fa8c0fccf9eea73ef4d8388bf47f6ff5f3b8b91fefb05c7beba23452e4de95fbe14790c3df321008dcbcbfbbd7c2ee4fd4683e24d22b5c18d1e22b2ccfed79fdcf99e309cef53eedce74a57dcd6708c2cc52e996caa52767c9cc12fdc6644f4ec3e012bcc019abdcbdf12f0bb98a0a69b79f8e82b5e2d600b56b9880b4931f91b37fd439aed0c2c4ac6dc0fdaa98da92a892be35a835d8cba8076183a6112537a58c2fe5a3ae23709fa9b1759d6ccf699c2082a898fa57c18f21860d8bed52b38ba6cd8389bd03a78932a25c87659d58
  | 7, 0 => 0xe9475e4de2354b11ddfd62dfd975ad84d0d157b6cec1e1d5bcaa8a54a7be4e76a2db35a49e01e506983672417f3856a26bca2ef067219c7014f99a1c07f2e62c058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff000000000fcfc0000fcfcaaaa0000aaaa00ff000000ffffff00000000ff000000ff00f5f50000f5f5a8a80000a8a8
  | 0, 1 => 0xffffaaaa00005555ff00000000ff030300000303555500005555f0f00000f0f0cccc0000ccccaa550000aa55
  | 0, 2 => 0xff550000ff00fff00000fff0ddcc0000ddccffaa0000ffaaaa000000aa000f0f00000f0fa0a00000a0a00a0a00000a0a
  | 0, 3 => 0xfdfd0000fdfddddd0000dddd00000000ffaaffff00000055f0a00000f0a0ccdd0000ccddff550000ff55550000005500
  | 0, 4 => 0xfff0005500005555ffaa00000000f5f50000f0f0ffcc0000cccc005500000055f0f50000f0f5ff000000ffaa
  | 0, 5 => 0x555500000000aaa00000aaa0000000005555dddd0000cccc020200000202faf00000faf0ffff0000aaaaaaaa00000000
  | 0, 6 => 0xffff0000000fff55000055550f0a00000f0af0f00000f5f5ffff0000ff00ff0000000000cdcd0000cdcdffff00005555
  | 0, 7 => 0xfff00000f0f0cccc0000dddd0000000000ff000f0000000f0f0f00000a0af0f00000a0a0ff0000005500f5f00000f5f0
  | 0, 8 => 0xaaaa0000aa00ffaa0000ff00ffff0000f0f000000000aaaaffff0000aa00fafa0000fafa00aa000000aafffc0000fffc
  | 0, 9 => 0xffff0000fafafefe0000fefe00000000ff0000ff00000000ffff0000ffaa050500000505ffaa0000aaaafffa0000fffa
  | 0, 10 => 0xffff0000fcfcffff0000fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe082804042848e41a2848540e0828c40e0830b4062848840e18284406080804
  | 5, 0, 0 => 0x65810518a0848b243d418214682a8304245905066450930a583820c15419714245a94142498f5065810616a0c10a2a2d448524107a8328249925062488b08a08491163d41890a402282121480f5
  | 5, 0, 1 => 0x68c10a16a0cb020a01418a124d12830224584506090890aa08089163d41a014242a83047c08b50608f1116a085090a754e0214242a83362428450c282841ea2848b083d41940c289a83122c9045
  | 5, 0, 2 => 0x608f0522a0850950b541820c045a8304785925060852c16a0c10a0aad4194042802830419505552284a808a0c30a1611410a12153a8304284a650608d8916a0830a163d4a2514249a83049048b5
  | 5, 0, 3 => 0x609a090aa0c1013c2d438a121422b3642848b506085310aa0c11f142d580214257a800e0830540628f0b08a0c5051811418112142282147858f5042828c1ea0c1060ab9410112147a83047c0855
  | 5, 0, 4 => 0xe0850916a945090a11418a3c142282147828f506e848508a0c505001141820c042a82141400f5060850b18a0c11e0a49418202245a83722848b50609c0916adc10a121541b604284a8304242b55
  | 5, 0, 5 => 0x4a0850916a0c101121541bf04245a832c1828450609d0916a0c10a002d4b020c147a830429f05564284857aa0c1060af141821215da83286c4935060809e0aa24291083d4194124c8a83047c5055
  | 5, 0, 6 => 0x20142428f5
  | 6, 0, 0 => 0x6085090b0580030428f055000df821215418214242ad60628485083d800304282805520c5090a118199042848560608485221180070428485552085090a3d81941424284628085090a3d81946428485606085090ab981c004185056
  | 6, 0, 1 => 0x608485264581941424293604284851f11800312148845860c10a12158002121488f50608485241181c214242846520c10614158142142428f6520c10a122d8194041850560608485222d8194042848b6060808a1215802504284855
  | 6, 0, 2 => 0xc1090a414182842848b6060850916bd8196142428462c085090a3d8a250428485606085090af1948304e8485606085090a89818214242c76000cb020c15598304242916071810a1215a2832c0848560608509163d810a121420f6
  | 6, 0, 3 => 0x65810a122d810a121498f6600c10a122d9983042429260028485083d4003282849350608485264981820c28284606284851611818214245846000c4852411410a121458f6060990a122d8002121490f5000c109222d418212145926
  | 6, 0, 4 => 0x60850916618003142458458a0c5090a1180020c2828f506085090b118002142458f552085090aa181820c2828b6000d1821415400304245925072410a12159983142428462c1c10a121581c80428485606080890a2d9982142428f6
  | 6, 0, 5 => 0x520ca021425818a121424c606501090a45998314242936000e48214254182147828b6000c101122d65830428485606284855011998304185056600c10a1215818214242ca6660c10a122d81820c2829360608509262d80030c282845
  | 6, 0, 6 => 0xc1011215418214242bd6060950a1215a8030428485600cd90a12154182142540b69e0c10a12158199042848b600a410a12a14003041850b5065011b121581829c1850568a0c10a122d810a12147cd6520c1090a45818a12142416
  | 6, 0, 7 => 0x520c1090a498182022848b606501090a49a88304185056000c10a3c2d4003042828c5
  | 7, 0, 0 => 0xc5090a114002142428f506085090a2d800304242925065810a1215818214242846060990a1215800304242915060a10a12158182142428f6520c10a121581940428485606085090aa1800304185055000c10a122d628304284856
  | 7, 0, 1 => 0x660c10a1215818214242936
  | 8, 0, 0 => 0x304284855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf4aa401f5fb7f2b95ea62d801ffffaa40149ff803c7e5fdd52ad4c
  | 0, 1 => 0x55bff5c042ce92a9ff828120351a8567e1e27a32b32ca7aabcb3
  | 0, 2 => 0xf5ffc01e9fffa32bb3ca577ff4ca4578001e1d85e8144a40703404
  | 0, 3 => 0xfbfdfffb7d9edc0156a67fd52b3a0f1291b7996dfd7ff598054200
  | 0, 4 => 0x55bd0a2002cebaa90078fcbe8eeeef28a2002cfc7c4fdd27ff4c
  | 0, 5 => 0x51a840148af520000059edf67940402001e9ef7a3ffffa65701000
  | 0, 6 => 0xffaa42feb54acc383b0278789fbffffc0149548032f33cbffd52b3
  | 0, 7 => 0xf4fb7d195996dc0000ff85800170f0ec09e1e252292a900787cbe8
  | 0, 8 => 0xae578015dff803ffedf4002ad4cffffc01fdef7b02800a67f7fffc
  | 0, 9 => 0xfffffd9fdff7f00156002d80000ffffe98021084ebbffa67f7ffec
  | 0, 10 => 0x3fffffe7ffffe8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf800281f1f87c3fc0ea6ff8014dff0028001ffacbe3f1f97c00140
  | 0, 1 => 0xffd7ffff8fc80000068381e0f00fc565f1e07832330c80001c00
  | 0, 2 => 0xffd65f1fffcb23f1d97ffffff00038000e1f87fe000a00381c0d
  | 0, 3 => 0xf8fc7e591f8ec803ff5fff80140f8f03c1919864003ff59007e2b2
  | 0, 4 => 0xffd6401f8acbfc00a07c781e0c8cc3200000003e3c0f0007febf
  | 0, 5 => 0x1f00750003f1596466190070381bf1e7783fc0ea6ff80140
  | 0, 6 => 0xff0029a01f8ac81c3f0ffc7e3f2fffffe400000032331c97ffe3f2
  | 0, 7 => 0xf8f03c191f8ec8000006838000d070381bf00050003f1597c7e3f2
  | 0, 8 => 0xff03a81fffffcbffc0f00001c0dff03a81ffe77b7fc00a6fc7fff2
  | 0, 9 => 0xfff3bdbffff7f403ff597f80140ffffffe001884bfc0ea6fffffff
  | 0, 10 => 0x3fff0f87fffff2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 82 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 82 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 82 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 82 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 197
  | 6 => 243
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6821867f39c58264
  | 5, 0 => 0x574a86185729e68256cac91d524313c251974a2c517a5e2a4ee863a64bfc22cd4adae0e14a2496634933e63f467bdbf34557fea74442936944363c40440e78bb43f20750429c5b874210a4f23f837ae03f2177e93ec6770e3e034dee3d41e6783b576e793a3ec1b3397b989338e54dd93712b4b135570f2134d5d2a5343fe8582f8af6042deb890a2bd85e3c2a9fc29f2927cb6728fe883828bc1549268a89492384d839230353b721cebffc2076a1591e0a5f821d67f77f1d3f517d1bb2d4161a720e0c199250a118dd5d5318cf6efa18874a97183d1b9214ef6d5d14ad8f5d11fb318c0d43511f0cfd36fe09dba8d008bb9bc407f2e62c058fe465046741f5
  | 5, 1 => 0xb0ddff9faf1d4772ade30876ad675019acce6adea8c18a2ba8608824a7f796cea7677beea6c57291a68df1d9a56f379fa559302ca4cfe5d7a3c4e7bca30fa849a10feedaa103b5d7a0d17ad1a07541ed9e01e5069dbe25049d7d970e9bed8c9298ac17c6972f58b3959eb08d931cd630923e919b9095ff97907b8a6f8fde066c8f2009d187e9e351878ac5ec867ce0f0860c744783594d8c83031091812f08a57e5d4aa37d3d64517ca7534a7a0a1d7d78b5aef678ab68c174b2041f72b374e86f130c416e72b8436e01e3476d7b1e896cfe28356a11d46469d035066985b771683a5af267d2b180668607226595cf746288791061fe51c75e79f2c15d24e09c
  | 5, 2 => 0xfa8700bdfa23f5bdf95958b3f7facb67f7bf9541f76aa158f76a8074f4d8388bf369625ff1068356f0a277ebef1eb05aedf22c48eb8d48c3eb440563ea8b2dd5e8bd0804e56ab578e43552a9e0e3001dddfd62dfdde198c0ddb8e447ddb8521adbd590bdda03026dd98186fad975ad84d9248029d8b46665d6ef295bd6413f02d62f346ed48fef2ed4141ebcd2917437d262f0cdd24569e3ceeeaa82cec1e1d5ce09bedccdbdb488cd2b8a7cccebb1b2cc6a28b0cba47c9ec85013f4c807c373c71cc743c3e012bcc2894aaec155fc66be58c87cbd7bdb4ebca2d123bca066bcb9d11321b9844959b6742d4db625d094b4194a5bb2f2c237b24c6776b1ef0574
  | 5, 3 => 0xffc0b616fecaf935fe785e44fdcf4d87fbf256b3
  | 6, 0 => 0x4b8a6aaa49ad0c0e4617139e45e89c5645812a0a42c4c11242be05b740f974af3f84ea353b576e79388ee98c3752c90a3645a90036255c0235ad773a3468e6843321440530d6ffe22feb7fd12f9f757d2f3d66202d532f8b2ba0e59d2b63d9e72b1c89cd29ce8d8627ff3301246b0ba323f7e92422bc7a4a21c360111facb8561f7033c91f5500e11e8492181db20a241cb071271bb2d4161b845cce19fcdcbd1720d1bf14bc681a14abc546137fdc2e12a2c9fe12550207117b9b0a115886ef0ffda3820f7bb9480f49110e0bf0396e09bd6021097b227806a6168f06619de20641460f0628cfec0585ac3105427a1e0514ee4f03a449d30352024a02b33bc6
  | 6, 1 => 0x99f2ef8598cbe07998c5d9dc96ac9161958f6af2955b4653934b6f3190824f638f6d2d8d8ebfa1028db76d598cca83998aafbc5e8a37eba78a2872cb8a25308789460207870a39e1855cdd6b84db3f77847ef68281ed1ea1819f81f97ffebd7f7fec20777f3856a27df175d97dd631057d448c217c3a39737b0c15be7a2ae742794e7baa78f553a77855a13877a410a97788e3917620d9db752a9aed7436c2fc735d5bff73378189719924806f76ad576dfce96c6ccdcd166a9d5cb96a6fe81769753411680be3aa67243b1366e558d1662cdfd164d1e9f46199633c5f8491825e850c2e594c624d5929e4ca5580c95550ae33c75014fdb04f45f8dd4bd3ce55
  | 6, 2 => 0xd6bab829d6b34f7ad628af5ad3ae3228d2cd7a05d2ad1fe8d223bf7fd1fce4d0d0d157b6d08351f3cfd813ffcfc0bdb8cf73437fcf0cd2a7ca851d4cc8a5e75ac70e3ce8c6174aa0c13068fdc066cd23bfeb6912bfbf85dbbde13e27bdcaf761bd1a7810bbd3fe5bba3560b2b9c6c625b942854cb8fe2555b88456d4b83c4765b784616ab751b9acb6522288b424d4b7b317d927b2fcac0fb0ae5d8cb0165ac6ae962dd4ae5961f2ac515e29ab087c5aaa0e7879a8640d78a848e060a82e3c32a7cbb452a7be4e76a7a8cba9a617fd35a568b28ba3a686d7a37fac28a1ed23199f1817309eb346b09dfb7ec59db35b619da81bad9d0893a99bc5e5059b5d5988
  | 6, 3 => 0xff6a4dfefe6d716efdcf4d87fd811e5cfd31b98dfae0e8cefaa79ad1fa629f43fa30de8bf93e1e1ff90255f4f8583ac2f71d06d6f69f542df5a92930f4205290f3adac55f34f8eabf2ac3561f1ebed43ef989d35ee27fc4eee03d179ed5a32ebec8120f5eb7fc965eaf55d81ea4fba2ae8457dafe7827e65e6f44767e4e4d186e3fc6b4be36264dde35cd0e7e34654cee1e8a0f2e1e2cd2fe19511cfdf16e2f0df139509dee4b000deaec489de89143fde5a4849dd60eb97da976febda8bdfaeda270f2ed8bda17ad88bb121
  | 7, 0 => 0xec19ac9cdb303c9fd37ae575cb56f5068151f4be7bde9db2578aea25517a5e2a3f42ac8c3c6da0a33c08d0233b576e792c66de4114de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4081c4048101880800030809000a2022001c40400320406084090134081202829904050430480820031010000000500000006000084059264101340852020000000c00018408000108100000001000000088120080982601012044020200014202c1008808a2011010000e101000000040203880a026410100000000
  | 1 => 0xc8102001802040032440800400810000a1020018a2040021440800408810000e102001822040010440882011010008510460814404c103880982031011040a2022081c40402028808002008080806202608804048100880814071010180a202000802040603880880011012040a202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x4cb58d55451348345010f38d1cc2cb0ca2480c7185103081
  | 5, 1 => 0x4dd71b2c36924121c364d4d84cb5005d41c80cb10d4d3485
  | 5, 2 => 0x28e90b4a389c8606c37d54cc51879468c51749351230b1d0
  | 5, 3 => 0x4e84e23217530d43279263d50538876da3c44cb4cb9534d3
  | 5, 4 => 0xb6916c3c7522ac46285144922d44d3a9394b08a2c7a4fa64
  | 5, 5 => 0x4f12cb2c444d50c3c0c124c9aaf0ae943012241a253cb683
  | 5, 6 => 0x144c5307
  | 6, 0 => 0xd0ce388cddf430e50c4f42cd53638e34d3753434f4cd4c8e
  | 6, 1 => 0x34c37750350b0c33cc4e3d8f3140cc537314efa2cce3934b
  | 6, 2 => 0x1370d38f8ec32f3d13e0c30cd0cd0e4cc33c2cc0fb30c513
  | 6, 3 => 0x30c10b3740d453833233450c30b5143f3e433344c7d4ce0b
  | 6, 4 => 0xe143632f43cb1f2cd4113387338d4c4844e38e30cd3380cc
  | 6, 5 => 0x2d448bd8e30c3753923871122ce0cb4f4e0b30c8c733c8cd
  | 6, 6 => 0x53468d30c30e53850d3a3f0c3384d33783388d4d03d34c8c
  | 6, 7 => 0x3a30c2f630c0f84cce7a4b4e0e0cc
  | 7, 0 => 0xcc0c30c30c30c30c330330c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 5 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 6 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 97 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 97 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 118 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 118 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 0, 1)] (by decide +kernel) (by decide +kernel) low_54

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_58

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 16), (5, 1), (4, 12), (5, 37), (40, 8), (13, 9), (41, 9), (13, 12), (28, 12), (44, 12), (20, 16), (21, 17), (20, 52), (21, 53), (28, 24), (56, 24), (29, 25), (57, 25), (32, 33), (32, 48), (41, 33), (36, 37), (36, 52), (45, 37), (56, 48), (57, 49), (60, 52), (61, 53)]
def r1sG : List Nat := [0, 0, 0, 5, 4, 5, 40, 13, 41, 13, 28, 44, 20, 21, 20, 21, 28, 56, 29, 57, 32, 32, 41, 36, 36, 45, 56, 57, 60, 61]
def r2sG : List Nat := [1, 8, 16, 1, 12, 37, 8, 9, 9, 12, 12, 12, 16, 17, 52, 53, 24, 24, 25, 25, 33, 48, 33, 37, 52, 37, 48, 49, 52, 53]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 7
  | 4 => 168
  | 5 => 225
  | 6 => 87
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x851712d1795f45636ccb44d738fe69312f5a15f02118fa2e1aae14e7
  | 4, 0 => 0x678ba681651d0f32619defc85e0e7f295d80702c59ebf8ba559241225548ecaa52b7e5e451a1659250d5939b508d205d4fdf60b14f81c95d4ea614e34b53efd149c3c7d448e94d284489fc0542b45e0c41dc9a253fc4c4303eae23823ce79b743c3f68dd3bb8c0cc3a6d02b03684b6c4358e74e335048c9733aeaffc31863951310b69ff2a252fd62934e1bb25da6bac2585fe0a24b842a8246d05cc221738801ffa9a941ed870f41d95db9f1d5d2db117d3e47016cb06c3155d400b12ab88df12a8805411c058b311a149460f389e310dfd24eb0be940be0b9827d80b781e410832e6ee0795342e053eff0d047eaf05030c164e02d80ac901ad4f95007f4994
  | 4, 1 => 0xcab1bcc4c74597f6c663bb5fc6150babc3e2a7fac2f68d7dc27f4314c20e2ff7c199e962bdae75e3bcd46428b9c4f5b8b93bd12eb5e969aab53a0bb8b3e5a3e0b156e638afe9eaeaadd8dd06ad3b95e7abc394bda9dc7a33a92ad6d6a54b737ca1c7dae3a17f49dea0c4156f9975f090984502b7983337529722d91796cc56749494d0a0939ed89b9107403a8af2e87789ddcf9388bcad1287028ff08599358a84bc65a783bed5a18382e1437f19f65a7cd1ed497a5960a37a070c2179e5219778aea5cb76ff398675c61c067590ebc274261f377270e595708af74e70785a216dcbc5546cdd33576bcd9ba66a80fdce69e158f768a672846840d69f682dc6f9
  | 4, 2 => 0xfea95f51f858bc9ef78e8490f77f6734f6cc1d38f6ad1d16f636e67bf47f0e4df20fae9cf15ddc4af15522b4eff66e7cef413e5eeeba964ded875f9fecd2a70fec8eebe2ec70875aec347b25e66a241ae6691fd3e61d822ee5c41706e4edebefe442cc8de1872458e0b968f6e06e2c1add74ca42dcfe8487d99701edd7748acad4e8cafdd369cc1ad2458500d0ff5a51d0a259e7d046e5fdcdc17f01cb17e4e5
  | 5, 0 => 0x4b190b9d4b1695344af27bd847eba3f747e8e85a47d6785046f40ec545b969a244638d0740ff1d843fbffbef3e63aec93c2757ae383ca6ea37003d3d35e647e5347f54d03352bd9c32cc158b319212102f8d0fae2ed5ee352d5f00e52b9fd1ae2b1688432ac204bb2a9f1dd22929f0242797dd982771f82225cb0e1f2441fced238ccccf21e2c53d211e358020df5cfc1fd335721f6041741eef2aed1eb201f61dfaa2761c5aaf421bdb21481a0fa5771905a3c516cf889315dc74fc14cdc51f149ff3a313b644c31204b1af11fd3bac11c058b311ac7d34114a12f80e84f56b0dd4d5da0c1188c20be086ff0a624705067a38a3037865130212b955013bb956
  | 5, 1 => 0x935853b691db8a0691a6e8a9915814099076e1599003ac318e26dd1f8ddfab338dad4a6b8d931a4f8d74ee898a67b37a89eb679b86cb20fa84d8aece842aef22832092bf82acaf2881fac57a81d6fa9981697bcd7e15e4af7e0f56457db50fec7a96360278d58a76783eccba741052a170ca96ae708af74e6fbce0ec6ea0cb006e7fd7196e128e456ca440816ae1f9cf69da0354698d91f7687a319367c4bb0b675f832e66a42e93649fa01b5fb9c7435d80702c5d1fed625a30dfe158eff59a58b1448758372e69580384db56e96f02565b318b558267eb54ccae1c54462905542f4e375323ff65510b972d50673131504427884eb60a7f4db6c70c4c7807a7
  | 5, 2 => 0xd3ac8ce1d30c3b32d2cc2d11d254eeccd1729b2ecf8c102dcedb6aa5cdc17f01cd45bc18ccfb19f6cc1476cdcbe17b08ca640b25c910f195c8acf433c85376f6c812af10c7ea670cc625682dc4e88bc3c37c0d68c365851ac23b8a7fc22b39a4c214be61c1e21f57bc34ecadbb3ae68cbaeb5487ba4591edb9e556c0b91c8cd8b742a78bb5b50a3eb521168ab51498c2b3e7b8e7b254b5afb060959caeb1eeaaacfcbe69ac7cac0bac7b375dab9d25bfa9dc7a33a871ada8a6fd3fa9a410471fa3e36942a3d0a9d8a360f066a2a1ebe5a281c3b09e9d4b659ddbc54d9db7f1b39db3fa099cf200f59b6bdca09a8fdc3499813da198cbaac89800278694f2af6f
  | 5, 3 => 0xff463badfe861ff1fe446b9ffb6afae2faf67945faaf49d0f9982e15f97b3602f75b8258f4d7bd94f17f7faef085cb22ed875f9fed81ce4eed5c7a78eb87a701e92d9879e59da808e598ee6ce3b33c7fe311f395e2af5506e1e677bee1872458e09cdf98e09cb756e00f232edd6172afda64c1ded99701edd8042f66d6999482d496629b
  | 6, 0 => 0xc7a5af52b76c2130b5b50a3eb2b79cd3b0b46aecaf2a4383aeea3562aaf972f6a6821376a52ef9e6a4086f5da0efcef29f9a15b99c10497c9852f4fe96035f11940555b49360afdc9132a1138e72be008c7e9ded887adca8848fb5f9802e4f707ebff43679d2025a76ade48569cb52bc679e4c0d6685bbcb66096fec65dda0815f6216b45f3e9b1054ccd116545cd50b4a9ddf6a4a28036d4700022045f80ba545ab9a48449839e443e2c35c437d8b7f40bda86c402c15703eadd576393df5b3345536ba327939dc31a0703c2f4207b62d299f7e1d1d25d51bde04401a81b71a1632062f145aaf3b120450360c68577f0717bb8203d79e9e03b5e5e90060053e
  | 6, 1 => 0xfbf13dc3fb7e49c5f62dadc8f1fa7d4df0bdfbf4f0807b1eee1b43fded681b49eb8e35fce9602733e7fe8f50e6a04420e6804f56df966d64dd59c1a7daa42842d85bd590d6cd5221d5b63666d3798aa9cfb76b11cd173939c99fd69f
  | 7, 0 => 0xe8865fd0e335c3d3cc9e836fc7ac3e4dc57e2f84c2be4c71b479dde1938a298189185f87782e51cd30ead96726460bbe1c4a1dc11acbddc7
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc448800cc448b003300330033003cccccccc00000003300221133002211c0c0c0c0c0c0c0c3333222233332222cc00cc00cc00cc03030303003030303
  | 0, 1 => 0xc0c0c0c0c0c0c0f333333330303131000044440000444430302020303020200000000cccccccf333222200001111c0c08484c0c08487300330000330033
  | 0, 2 => 0xcc00cc00c000c003330332000000000c0c08080c0c0808333333330033003300cc00cc00000003030303130303031cccccccccccc888b333222200000000
  | 0, 3 => 0xcc008800cc008803330333030303030ccc0cc80c0c08083333000033330000888888888888888b333332233333322cc00cc0000000003330333033303330
  | 0, 4 => 0xcccc8888c0c08083333333333003300c0c0c0c0c0c08080033003300330033c0c0c4c4c0c0c4c7300330033333322cccc88880c0c080b333333330303030
  | 0, 5 => 0xccccccccc0c08083030313030303130cccccc8800000003333333303030303000000000c0c0c0f333332233332222c0c0c080c0c08083333333333333232
  | 0, 6 => 0xc0c0c0c000000003330333000000000000c000c0c0c0c0c000010103030303c0c0c080c0c0c0800000011000000110c0c0c080c0c0c0b030203030302030
  | 0, 7 => 0xccccc8c8ccccc8cb333323230303030c0cc8088c0cc808b00030003000300000000000cc00cc0000000003030303000000000ccc0ccc0303131303031313
  | 0, 8 => 0xcccc8c88cccc8c8b333332230303020ccccccc8cccccccb300330000001100cccccccc0c0c080b3003311330033110000440000004400303030303030202
  | 0, 9 => 0x444400000003300330033002200cccccccccc00880000000000000111100cc008800cc008b030313130303030cc00cc4400004447030303030303131
  | 0, 10 => 0xcccccc8b333333300000011c0ccc0ccc0ccc0cc030003000300030000c000c000c000c0000101000001010000000000cc00cf333333300001111
  | 0, 11 => 0xc0ccc0ccc0c0c0c000000110000111100000000c0c080833332233333322330000404000004040000111103031313000000000c0c4c4f330222030302020
  | 0, 12 => 0x8c888c888c888c8b322332222222222ccccccccccc0ccc0000000003030202cccccccc000c000f33333333030302000cc44cc00cc44cf300331133003300
  | 0, 13 => 0xccccc8c8cccc888b330332033303320cccccccccccccc88000000033332222ccc08880ccc088803030303000000000c000c000c000c03333333330003000
  | 0, 14 => 0xccc0c8c0ccc0c8c3333332233003300cc00c800cc00c803333322233333222ccc0ccc0cc00cc03333222233002200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa020cc2811260840330a0c39850418c284066080803
  | 4, 0, 0 => 0xa092a440a0518d4048818b40a0908144014d1f40a7808d40a08e8140a7031b40a68c9540a08c17404580954280819340a080924224008f41c1408d4040460b4
  | 4, 0, 1 => 0x5a0809540a080b140a093a440a0982445e1408d4028c68b40a0570d434b4f8345a081a44400920b40a046ab458080ab40aa80a940a3d20d4501538144c08c954
  | 4, 0, 2 => 0xa09c244382019b4045520b422400a540405bab40aa81a446c0418d40a080b540a68aa4434b409540a080b44040598b4581412440a7c1b240a68f9540a0460d4
  | 4, 0, 3 => 0xa0598d40af808d422400954023c68b40a093814040528b40af41a440a046ba40461e0b40a680a540aa8095422401a44401520d40405dba40a04ab2404041b94
  | 4, 0, 4 => 0x4d808f40b1409540a0a20340a5520d44009ba44861410140a680954049c08b40b081c140a080c04580809945e088014347c18b40afcaa4402345ba40a693814
  | 4, 0, 5 => 0xafd38140a08f2440405c0b40a0528d40a05e8340a680b840a0519540a0650d40b2408340a61e0d43404a8b40a080c84580808b40b1c08340b1810144c6418d4
  | 4, 0, 6 => 0x461b3c47e04a8b4581408d45e141244069068b40a04a8d4a0041cf40a0922b40a6a70340a9c08d49a8010140a091a445a0418d420041cc4400468b40a5524b4
  | 4, 0, 7 => 0xa080da40a080d9404d81a440a0ac01404041d74ac0808340a0aad440a05c0d40a09e5341c141014025468b40b1018d40a0862440a04ad2404641d144c08c8f4
  | 4, 0, 8 => 0x4045dd45e141014040518b40a080ae40a8d20d40a0923a40a080ab404d809540a68f8f40b701cb45a0808f40b0809540a051db4221538140a080a340a04acb4
  | 4, 0, 9 => 0xaa808f40a68fb34c414101404905ba40a099a445a080b340a0808c40af8124404045ab44005b8d45e14d0140a681e140b8018d40a0afa44043d20b40a041de4
  | 4, 0, 10 => 0xa0910340b1c08f4ca1411740a080e44380401b44cbc1014c60808345e0808b4
  | 5, 0, 0 => 0xa0808376a44281063542bf04047a850404b83500140a31a8b029c369140050405d2053404f8350a0938106a16101063540200a092205040dba450a733011ea80101062d429a04059aa00a080bc5
  | 5, 0, 1 => 0x1410166814e01ce3d40057c080a0534041955281410106a08083482d4282023c6aa00a6810153805b9b56a1409906354282023c6280040478b40a7009b6aa0809f062d428206f122a80a080835
  | 5, 0, 2 => 0x40140831aa14d0206914d2d04041a800a08aa444c140831aa70c3c362d428106345a9c026ddba50a0880348a14d023e0d4298020c6a82020ca8b5040418b76a7008336e542dc04041a8004045ba4
  | 5, 0, 3 => 0x4015f8202a002811e35028106367aac3804c9b50aa810106a1409f0635400504052a0504041b250a681012aa8028202ad40050461e205040d21350a088012aba0282020d668504041a804c08c834
  | 5, 0, 4 => 0x220880106a08c36020d500504046a800a68f8340a080991ea141011fa94e36026c7a805a0808340a7330348a01002022d0282023f4a85020d20d54071b9b48a141019c0d488504047ad00a080835
  | 5, 0, 5 => 0x40141011ea16282020d428206906a8504041d1500b028202898282023d4282020e9a80040d20b40a0808f16a1416b020d428230047a857e081a45001412702808083782d428106546aac3804d8b5
  | 5, 0, 6 => 0xa0818f48a140836e354282020f62850404f8f50a70da456a14101460d40050405c2050404a8d5340808316a001012a2d02823c041a800aa808340afc1012aa0029a0255029c3c6d22af0a080955
  | 5, 0, 7 => 0xa08083c2abc282020d768504041a9c320cdd15a0140831aa98e19363d428106f06a85040d24b5ca8028202a4428202954e186cf0da8504047a450a0808356a450050405401120041a00401408d4
  | 5, 0, 8 => 0xa70083cea140831b6d4290020c6aa64014101538d819b48a14e5537514282020c628538f0dd35401411802a002bf02550885040d228505541a450bbc10106a0028348350282dc04aa82020c5ec5
  | 5, 0, 9 => 0x4c1410348a14e0136ad42820264aa85040d20b5040418d16a14118069142820692a2a60a08f8350a08083a4a4428202554282e0041a85340418d500140951a80100202dd1f82020c5a8504641a45
  | 5, 0, 10 => 0xa0a10106a002823c05028202545aa00a093815401410148a141180255429cbe6d228504041cb50a051831aa70d8f482d5005040d228505b8083540141013ea1410107054282e2041a85386d23a5
  | 5, 0, 11 => 0xca14e1736a1410107a54005043d2263380419b50af810106a1411f0691428203541a800a080a3440141012aa17902020d4e1b482dd2a840141015040418f16a80282025d4e01362d5aa60a080955
  | 5, 0, 12 => 0xa681011ea141014635429c305cda8504041cc5220808316a141032a91402f0a080a050404f955287019b26a000831a2d028220047a910a680835001410156815f810635728504041a82020c5ba5
  | 5, 0, 13 => 0x4c0808316a140831b054281063c6aa0386d20b50009b0106808c01062d561c026d5a8504600bc50a0ba8106a16e02069142f404041a800a0808c44c0809906a14101e60d4a05040d22850404aa45
  | 5, 0, 14 => 0x53408c835
  | 6, 0, 0 => 0x3861b01066d829c0264d8f60a7009b1fa980203804d8b50a7009b1fa590053804dab60014e18786d429c066d2136001410106557405380419b60098e19066d400504041a450000282023d00050404f835380419b16ed801c026c5ba5
  | 6, 0, 1 => 0x14110020d429c066c7a4600002820691029c3c0419b64014e01363d800504041bc50a700833745802c0a7009b54c14e01363d829c020cdd36007019b482d429c026c78b60a70c01363d800040141014001410106dd4e0106f0d8b6
  | 6, 0, 2 => 0x15f82020d5305380cda460a7019b482d829c300cda460a7019b49518005399808350080e016e6d429c320cda464c8029c026d9005386009b60a72a833691b2a00a7009b60014d02020d429c026c7a460a7008336ad80000a080954
  | 6, 0, 3 => 0x2814e0336918005040418f50014e0136ad7285380419b6380419b16e9829c020cde960014e1b1e91429c035419b6380419b1e2d90053804b9b60014e1e026d4005040418d54014e0136918000040418b44014e033691829ce20419b6
  | 6, 0, 4 => 0x14e0136e940260a0808350014101062d40200a70da450014118020d429c06dcda464070083362d90053805e1b64c70083362d80050404c8350071b01066d4e18020cd8b60a70c01786d80110a08083500002810635131c026419b6
  | 6, 0, 5 => 0xa05380419b6380419b482d801c026c78b50a701bc3691829c020cdbb60080282020d429c025c19b6
  | 7, 0, 0 => 0xa70083369180053804d8f54014e01066d9305380419b60a70083362d829c300419b60a70099066d829c020cd8f60000282020d001c020cd8b50014e033691429c020de1b6008029c026d429c020db9b6
  | 8, 0, 0 => 0x5380419b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e1a32350e87ffe82503fff0797ce17fae3e4ff7a8f93c3f033800807
  | 0, 1 => 0x31e8051ffffffff06c0215cc4a01000017daffe4a0117c8d7dbbfe4af97f
  | 0, 2 => 0xf93c3f03e4a0940c817daa3ffaf97f06c000033b5febfffffffa3e4a0100
  | 0, 3 => 0xf93c1e03fcffff8f93fffa3c0ff400a9328ea3e4fffe8f9282503fcffff8
  | 0, 4 => 0xf93fdea3fff0fc0ce17faa01b0f03fced7fbffe4fffe8f9280403ffffff8
  | 0, 5 => 0xffffffa3385fef8f9282503ffa09470000001fe4fffe8c817faa3ffffff8
  | 0, 6 => 0xce002003fca094000c0001c0300047c817faa01b0001731280503385f6b8
  | 0, 7 => 0xff3ffee3fcfffb8c817daa32050e8000141a00005f6b80017dae0dfa0957
  | 0, 8 => 0xf93fdfa3e4fffe8ff3fffe3e4a0940ffe82503fff0fd700002100c7a0140
  | 0, 9 => 0x6c02103e4f0fc0fffc3f0000000170003c0a33b5fef8ffe8255f385febf
  | 0, 10 => 0x17daa3ffa0957ced7fafc180f03800c0001c03000470003c0ffffa0957
  | 0, 11 => 0xced7fae01b000170017daa3ffff7bf060020401b008570000005fe4ff7a8
  | 0, 12 => 0xb93a8fa3e4eabe8ffffffe00000000ffe8251ffffffe806c3e1fffff0fc0
  | 0, 13 => 0xff3ffea3e4fffe8ffffffa0005f6a8f93fdea0c7a014031280503fff0fc0
  | 0, 14 => 0xff3ffee3e4f0fc0f93c3e03e4fffa8ff3c3f03e4f0780
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc3f9fcc703e1dffc3008000f0180ce0338c3ffff1ad003c3f4b38ff1ef
  | 0, 1 => 0x31fcc73fff0ce7200003948c7f318d003cff7fff0ce72ce030188000300d
  | 0, 2 => 0x3843380c020ce030083ff0f02dffc30083380ce30ffffc6b7ff0c020
  | 0, 3 => 0x3c0603380ce30ce030083d2ff004ab7286a7fffffff0000000338fcff2
  | 0, 4 => 0xffc30083fffcff2ce030083ff0f02dce0339c800f3fdfffffc6b7ff0ce30
  | 0, 5 => 0xffc30083380ce72ffc30083ffff1ef003cc73fffff1adce030083fffffbd
  | 0, 6 => 0xce030083380c02031fcc73c00f31cfce0338c0000000031fcc73f380c020
  | 0, 7 => 0xfffffef7ff0ce30ffc3c0b40000e10003c3f480000e10003c3f48c7f3fdf
  | 0, 8 => 0xffffc7bfff0ce30fffffffc0000e52ffffc6b400f0fd200003948c7f318d
  | 0, 9 => 0xf0180ffff06800000e52ffc3c0b7380ce300000394b380ce72
  | 0, 10 => 0x3cff7fff0c020ffc3f8f7380c02031c0c03400000420000c037ff0ce72
  | 0, 11 => 0xffc338c00000e5200000003ffff1ad0000384000f3fdf003cff7f380c020
  | 0, 12 => 0xab7e87aeadca1a9ffff3fc800f318dffc3c0b7ff0ce30ffc3f9fc00f0fd2
  | 0, 13 => 0xffffc6b738fcff2fffffffc00f318dce3f0680c700000003c070bff0ce30
  | 0, 14 => 0xce3f3ec3fffcff2003c3e43fffffbdce3f3fcbfffc1a0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 118 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 118 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 118 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 118 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 72
  | 5 => 130
  | 6 => 125
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd92fd5ead5e7c537d238612ad14ae298cd173939c7ea670cc70c9ed6befa2652b523b6b9b1c2ffb9abe3f659a6c8708ea26de8e29c10497c991cd4b487083c9685fbb82883f241347e0f56457a2b711374b84f6a741052a16e0d32e16af4d20669da035465dda0815a25fa1d54ccd11654462905525f211649ccbc9048796bfa46f40ec5402c15703f3e1c1f3bec64b73adddd0b3981515534161f7532d636b3302fff442cdbf1562b6250d82b24088a2879be132441fced238ccccf211e358020de3aff1ce4f70b1cde84c718a14ea714a4dcb8145a9e5b133dab4a12fadba5129faa34114a12f80d9f660e0b59deee07816d7b0717bb82043d68a9007d0805
  | 4, 1 => 0xfd0a2c17faaf49d0f023cb3aef2c29d8ecf9fdcee3aa1ae9ddbcb18fdae25101
  | 5, 0 => 0x6155af06601049855fd1d026596f3fbc594ea65258c6135657395e0956b6c2155558c17b51a5bf6b50d657bb4fe2d42a4d4666a34a2b3b32486d0f4647ff27874712da5745f80ba54298a26340a16dc83f8e92913ceaea35383fb0523548c5063440799833724d4530f6ec1130ead96730549f552f349eed2e63bbf32d75a4bc293bfdf82726b5af26ed4467267aeb4b255aeae32547c65d253250402497744b2293deb71c4a1dc11b7316701a2e6902172ddd151675cc9d159f59a614d6a05313b69feb1285fa091082c08c0ef43f040c68577f0c4e07950b28fced0aa448dd098448750780592906f3a226031b255302c6710101deb65e00beb5f60060053e
  | 5, 1 => 0xf7487473f5c18b5ff4fb0b46f4bf56f8f014619def5bb39bef18e3f6ed681b49eb53bf85e99506b4e9602733e504e420e4ac240de335c3d3e20ad561e2032151e05b70fadf931cd7dca068a8d7830bf0d6cd5221d3e1327dd2288c85cb4281a3c918061fc8275f68c4e1b635c353c8aac1ca251ac19e78a6bcad3171ba114474b76c2130b7005952b6938509aef6480caedd7675ae56697bab478e66a4086f5da19606bca0efcef2a073dd1c98f8fc91982dc4fd9431622a922e27b58f6f8b798de1080a89185f878801feaa874c61b08336259c79e642b7782e51cd72af3d3a725a00a97191daa46e59f66667d3a84c679462af6689feaa653667d862ba89ee
  | 5, 2 => 0xf902ff5cf767ecad
  | 6, 0 => 0x61c1332d5f542ded5cf611805b9ff6d75b72442058b410995791265b5636ac864ecd458b4e2ffb6d4dafe2f54c06e7864b29f2c9494068f647dcd74c4637ada744417414441354f344099ede43008fa7428713274149bbcb40a3b3863f11fd15399ca66b37bbfe18358d480d34e41ba734d6177a343d686b332976b233054d3b30c0b8d62fa0b86e2f9ed8a72f4278dc2ec86fcd2e2278742dc3c7bc2d3836de2c3cc133241d2fd823b7f5d721232dd12100ebab20355bd41f9cacc51ddbc15e1cbf76191a404ce9145db8a3142ecbba121598db0ef334200d14f4620afefb050989fe1108f8b39004c36f2001fcf090018aaa500165ceae0030e67c00006513
  | 6, 1 => 0xf64c7153f34be566f09884d1f022b37aeca0c8dde8865fd0e2065f60d7f91da1d1df93b0d1191397cf0e756bcc3269eecbca5223c771c7d6c679b626c57e2f84c0ca2c5ebf6964e8be2129a2b8be70f9b70e598cb447dafcb3a11441afe275c2ad8e852daaf030a0a9550c6ba8c221d7a7cef30aa6023ec4a5e25b97a44567b9a0ffbe869ff788ff9dbc80f798cb39c29816f00697bdd03494b450c5938a298190b5a53b8b84ec7a8b14505d8afb7ec68af95795857113ac827b89de7d1812c87c91e56d7c198fe07c14e99579b80d74794d838576ce1bd4761bee36747577fd744bcd4e70d058066b8d93ca6711cf2a653667d8
  | 7, 0 => 0xdda09adcc50133ac8cff9f0a788d02856921a5eb653667d8487a5a2b433ec291390efd9136487f012f8f29321944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4202110188040005080b040620100000002d10188141407102b40412016281c40b093108050a421028080620168804402c93208160262100b040e2010000c202060388140000001b04c020100000004500388141407100a000e2010301c4021230480400408818400e2010000000802038804006088100000000
  | 1 => 0x10a20a000384140060880800c510100082202002104140062080800000050018820a003144140005082800401010019220a0032041400030828000e101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1460c10430430400010c4143041045045045144003042040
  | 4, 1 => 0x51402430c51430451491410c0005043045008007043140
  | 4, 2 => 0x411400430c1
  | 5, 0 => 0x4c715248114d4461450412ca29004b3cb14e38d0cc2ca284
  | 5, 1 => 0x4d0006856436012c114b14334d5c12c104b196147555154
  | 5, 2 => 0x7cb0c514d78b0dd0461455012db2d10431c304158c15c6c3
  | 5, 3 => 0x104d14b3440458050020412db1432c005c2c5141140158
  | 5, 4 => 0x2c1
  | 6, 0 => 0x9a6a276e72e080b6df6e69a62db2cf7e536191f3cf8cb8a1
  | 6, 1 => 0x7cbb5f8259ee2cf2e0b60a6c96682182b7cbaa134d965a29
  | 6, 2 => 0xaed34db8d36fa6d7e5b8d35b94f7cbba6b687db3cd98b3db
  | 6, 3 => 0xd2e0b4b3e0b8b2e034f2df80da8b35f7cbb5fb0f82d
  | 7, 0 => 0x6e8a28a1b6e86db6db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 4 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 5 => checkCutEntry dom_45 roots_45 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 160 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 168 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 (range_split z4_96 z4_112)) (range_split z4_128 (range_split z4_144 z4_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 225 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 224 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 225 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 87 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 87 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_62 : Lower dom_62 roots_62 goal_62 9 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 16), (3, 1), (5, 1), (2, 10), (4, 12), (5, 37), (6, 14), (7, 39), (40, 8), (11, 9), (13, 9), (41, 9), (11, 10), (26, 10), (42, 10), (13, 12), (28, 12), (44, 12), (15, 14), (30, 14), (46, 14), (18, 16), (20, 16), (19, 17), (21, 17), (20, 52), (21, 53), (22, 54), (23, 55), (26, 24), (28, 24), (56, 24), (27, 25), (29, 25), (57, 25), (32, 33), (32, 48), (35, 33), (41, 33), (35, 39), (36, 37), (36, 52), (45, 37), (38, 39), (38, 54), (47, 39), (50, 48), (56, 48), (51, 49), (57, 49), (50, 54), (51, 55), (60, 52), (61, 53), (62, 54), (63, 55)]
def r1sG : List Nat := [0, 0, 0, 3, 5, 2, 4, 5, 6, 7, 40, 11, 13, 41, 11, 26, 42, 13, 28, 44, 15, 30, 46, 18, 20, 19, 21, 20, 21, 22, 23, 26, 28, 56, 27, 29, 57, 32, 32, 35, 41, 35, 36, 36, 45, 38, 38, 47, 50, 56, 51, 57, 50, 51, 60, 61, 62, 63]
def r2sG : List Nat := [1, 8, 16, 1, 1, 10, 12, 37, 14, 39, 8, 9, 9, 9, 10, 10, 10, 12, 12, 12, 14, 14, 14, 16, 16, 17, 17, 52, 53, 54, 55, 24, 24, 24, 25, 25, 25, 33, 48, 33, 33, 39, 37, 52, 37, 39, 54, 39, 48, 48, 49, 49, 54, 55, 52, 53, 54, 55]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 142
  | 5 => 1219
  | 6 => 1769
  | 7 => 663
  | 8 => 137
  | 9 => 14
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x81f999fe812d45a67aa0e9b1799b281f78f0451077024c9f757d054d7549d36e721c2b4370a16d016f815d836e1a86776d1045f66870a5f067ba94b567243408665bcb2a631a5c0a60ca8fad5d1a6dba55ee81cc526677ab4fd0be9b4b4bb5af4b3fdc00486b8c1b4206d5334204bcaf41816e5e3f24df643b8fb27137d0aa91379aa78737215ad036e721bd3373bf65333f8a2c306e70172caa43fe2bfd22bf2b0443f82afaafbb295e20ef273530cd2604131f2507c2bb1fc0be691f3d5dde18ca6bfa17b2774815c0c3ee14892931116a53d8108e999c0fab673f0f4f03b80e53828b0c7367290c26247c095f2b4406e0b86005da72e103be356901159381
  | 4, 1 => 0xec6e6068ebc99c53e98d3ca8e5f5aec2e5b1c01ee4e5c21ee3995036df09e265def7d3abdda7d496dd91778dda709f8cd9d01982d5b47ca2d4f18733cbb667e2cb480299ca1067dcc818250ec74fbc30c15cfb0fbf39b17dbefb350fb959767bb780aad3b750d905b6ca6dfeb6be9b2cb315c3f1b2cd8e03b2c150cfb28a0e37b16fc3ebb0546db7af09b759aa8689a3a8e51b86a7eba39ea7ad80c9a3e41902a1f24a7ea06743219fc8f48f9e1df73b9be6e2919999a40e9625125c953f882894e0b0a4947f125693e35dfd92abc3409264cf7e913e4d6a8f69fa9d8e0402588d7ea7728d5772618d2831638b7c08048a2a144289e97a7f89ac813d82d1b0c2
  | 4, 2 => 0xffaf1684ff426828fc0ec9d2fbe88540f8a05948f3aa2f20f1988474f1964bbcf0bb841cefa4f810eec7e638edcaf4f4ed21e632ec6ff90a
  | 5, 0 => 0xe72c1360daee1860d400b9b0cc183810c710bcc0c3c93e70c3370da0c1abf690bfe7a340bcff69f0bcb09c90bb014840b835c700b615dff0b0ad4ba0b0ab5830aece9f70ab28c7809d7094309c5ccc5099252ed0973733b091cb94e08c2a8b108ba3c2908b98d1008545070084bd30c0803b23507e6a87207d0497d079e0d85079b0ebe079219d9077225d807563d2306eef035069f8f89068dd44505408682052efbe104f9501604f78a840486ac06044fdbbe0425e55604173ad5035407c10305b232026c150c02272cdd0187922f015fb22c011d5bad00fd278d00df29b800d4335f00c27ee700864c390073dccf0068dc9b0062aca200451dfe003862d7
  | 5, 1 => 0x1c161a6a1c11797c1bedfaae1bc762811ba07c521b9595641b4ad6d21b405f341abea5521ab768661a5cab3e196fbf09191ab00318fd913c18ca6bfa18b71d1c1871c835185b6b2c1842d45b17d77da1177ee5ea17710f25171d6c1716f50fc916963f7516801f7f1678f3451670fa5d1652287f164abd01162940961618a93115bd7f8215a5d8f2159b392015973737157e4858152dd21314e1acea14cac28e1436f56e13f7d20813c3dded131265e412d6bd3912b6110c1214bd5611adcc7311a0842f117e4b0b117310e7115811ea11535b1310ecff1010c524b010908858108d6f1f103ecfef0fb4c9710f9e93520f7b61560f60e7790f602b8e0f18dd6a
  | 5, 2 => 0x28732767281171ac27e868d827bc63d1278c51e6278460e3273eda3d27140a9d2705eeb326ec1f42269530262653904b261ca7e4260763682604131f25faf96b25e2bbc125d8e1f825a8354d25750f27256e5c562552364d253eb0fd2532528324de996624daf78a24b27fd5247963d42476481f24726608247008d32462a502242771c023df95d023a400e623a23d73238bfa5223666ba6234f7ba3233e5c3622d8462122cdd75922a8f1bb21be5a1f219b539e2176e1e02027bab31fcd59981fa765f81f9b2b201f102b031ebf5d8d1e83a4131e4b032a1e3fd9a81dde98db1d90eb131d6131961d4087281d3b2c691d084fd01cdfc36d1cc994e31c72c38b
  | 5, 3 => 0x389b1fcf3815bbc53808286137af42cb37a5998a379c66d73799339237829d51376ef4be36f27f06365cd1be364b9bd335d4b357358d339234d6fff733eea0ef3373bf6532f7d8a432ef65c132e2a23632d91cb7329e27bb326048753211490e319148a6315c813d3153adb43118f73c30f10e6d30f0337930a83afd3066a74330086eab2fe772602fa5bdb12f6f6a0e2f5da5f42e9f7ac32e68041a2e5105f92dcd92602dbd0d442dabb9e12d89f81d2d748d4a2d35d7172d0ea5ca2cb3f0e82caf1dd72cae70602c9262b22c8c70112c00180c2bda41e32bd7482e2b598dac2afaafbb2ac1ef9c29dd3c4829a38d38299f694729857a8c294bdd0028eafb4a
  | 5, 4 => 0x4425f36743d80e5643c9ca5243b5d47c43a33ae2438a43744371c1b143241bae4318bf6242fed5b542c10df3429163734283002c427c6e74425b694341baf58241930065415550d2413657444131b65640fff91a40c0b92c40573b1240319de4402bcef93fc0833e3fb7912c3ef99f483ec12f113eb691253ea73a293ea2c49b3e414cfe3e34aa5e3e117b303dcf8b343d7c3f943d71460d3d353ba33c914bff3c6d6ca83bdc903b3bb08c8f3b9cc3af3b95e08c3b7eae9d3b5c28333b597c633b40d41c3b2ddb903b290dc33b1f3e233aefba923a54dc193a4e0eed3a3cdec03a1e63ea3a1c06203995a3de3962193639363274392e31c238fc748638ce12ad
  | 5, 5 => 0x5057d89d50283daa4fe15a3d4fd2e5f24ee014474ec9650a4ebfa6214d31ae864d21ad364d0961b04cea63e04ca733734c80b0984c3447774c1fc0714bd873814ba6bf764b8411c54b613dce4b27a0424ac872274a5eedd74a01b16149d67c5449d29706499684f949767e65496d478949639399495cae024942147649366dc94935e4a248eb07ce48c43dc04879e386486fb87d486b8c1b486089b2485e9910480cf1f047f065e747e4267347cf615e4799b7194796fbfa478218e64755d1014737ac7f46c58c1546c26108469b3c6a46937b3a460f7eb745d30fc8457e00b545557c3a4538c03745154cef44fd317944e9e98f449470cd44565a86443067dd
  | 5, 6 => 0x5c8f31985c707cdc5c54ad225c41df6e5bc0ffd65aad706c5aad28605a8ab2085a8331f85a77d9425a77a0a15a7487775a304a945a09dc9259b4be3559a943df598614c2595e60935931daaf58df5c7158a0f6715872f270585fc706583f09045839597357d4cd5557691aa95764596257529e99573185e8570e911d56a59b1a565d7a4355b50a9155536ceb55061a3e54d5834854a89bde548bf24b5468881e542d1ac75360a61e5354cdfc531de3c352dd4a1e52cbf6bb52a9a3cc5292c1a2525613f151eb828d51dffa5251b139a1519411f3518ec0ee517d85a8517a02f95145990a51426780513969365134d498512e561b50da75ee50cca11f50732a97
  | 5, 7 => 0x6b1e14a56a61c4526a212a8f696df1be6942393568d871a36891fe8b67df434667d05d8967c6e18e679cab4e67380dc16724340866988e3e662035f465d8adf865c81e5b653f19ed65379cd364fdff4764bf071c64bcf50064ac4feb64776a9664645b8a645831b6644a797d6446d7426415c10063c1495f62dbb35c62d57b2162bd5550629c7c6e62497ec5620d61266205b29261c425f2618da982616d743a61522cc8613eb4a1613141b761308547610fd91a60bd008960b234af607e6df8607c650d607b0293603d925a600794815fe7cba05f56232d5f545fba5f3ea0c45e5b14025e1cb1605df85b605dd703375cc5d6645ca34d6c5c980e515c932b7c
  | 5, 8 => 0x76dec20576cd14f676bf36f97683fe2676704cff761926857606fe6075ecddf9757738387566572d755fb6c175537896751860b475143b7d74f322cc74ed991174a2287f749aa01c748feb3c7489c4dc7400512173f72b1873e0ff2273b181e17399a84273727361734e891e734e80027334bf9872d8a66372cd4c04729c7f8e728139ce72400ed571d0feb571a75d137190fe1e7184ec987114b508705336c27034b4a8701cd9586f3b92556f21ee3b6e9c12d26e60e31c6e057d566d80c68c6d73b3a46d7182b86d2de8e66cef9e386cdd6c216ca255c06c63d6526c5d4ae16c1945946c0d1d876befb2396bd569536bb3b8146b9b3e9e6b9a4f366b860ddd
  | 5, 9 => 0x840164f283f7c3b083d7a0d483c141df836431ee831509598305a3028274834f8229fa8e822587a0819832428174e9fc81621c4881226d7281094ddc80d3786c8080a320801b191c800b9b037fe03aea7fa36ed27f97dd7b7f63ee2e7edfcd227e7e9d6d7e73d1937e73303a7e405c2c7e2e90bb7e1205f77deab98a7de46cd67dba36a87d84928e7d6d17c97d59964d7cfaa4327cf942d17cc378ca7c8446357c72db737c53b3647c48b5b47c382d2d7c0625687be3c02b7bcb8ce07ba516a97aebc0b57ae464a47a8d3c2f7a73a9c57a6033b57a31103c7a2179db79fe767c79bb60fa791bb7aa786d4d18786303707856ede778393d8577be2dfd76dffdd7
  | 5, 10 => 0x9160d65d913e4d6a911ad601910fef139101b51790ec464290d08b1f90c79c3d90bb829b90a373fb907db3ca902294f48ff8fa788fb4d64f8fa248108f8b7e648f4767dc8f0b87b88eed01e38ed1d9678ece55688eb327c28e7a672d8e11593a8daf611b8da356c58d9246d28cff80208cf9d7e78cf1f5ce8c7d979a8c4470e28c3a51898ba85aec8b22060d8a9ab23a8a2051238992ae198957c09289508ade88dadcab88d217ae88c16763889c9891882353ae87fbf03687b0fa568751a4da86ee8b9086e462cc86551e0a864c4be7863015f485d4622b859fd23185738ebd855d04d2847f59f384766007845cd5108446b90a842f8057842adf0284089e84
  | 5, 11 => 0xa004a17e9fe810589fe7f0359fd3cb079f8b0e259e7797a59e7319739e564c889d597a5f9d36bd809d046b599cee935e9cdde1b09c3d71c89c06b9139bbe83259b9be1a99b94834c9ad4fe619ac18f5d9aabb71a9a8f271d9a3af5779a0a52989a00878499bb05dc998168509980f28d994562d9991e5a9598eab6a298ea732198b9e51c98b8b5e598a6f88f984a309897f04d0797b85ae3977a6a3d96af9db496aa4fe2967debc1953d16329500e6c594b34e39945caf949415e8a593e3a97293c8760393928845935c0e72933ac3519316649c92e6c6a792de7d0b92c744ad92b02294924ae28e920f9c8a91ee53ce91ccddf291c8467d918c1d9b917b0c2f
  | 5, 12 => 0xac26508bac1524b7ac0ec86aabe08f1aaba51ca0ab21ea88aafd157aaaecf38aaae93eedaac5d4c0aa953616aa84c3a3aa1ac7e4aa0b8ff9a97d11eaa900e94aa8f4dc8ca8e47a16a89c1582a893b5bca87535f9a8344135a80e8643a7d1f227a7c0d2baa794feb8a78ba2bda76790f2a739247fa6d83446a6d036eca6c339dfa6816094a673a0ffa659d11ca633aab6a5531bbfa53b55f6a51d87eba4e16644a4c41b5aa356587fa34ecd95a304a9b0a2e5ba59a2ae1ddba292abb1a25a0ac8a20cb23ba1d3c130a176460aa168f28ea1321e3fa125bec9a0f240e7a0f13c34a0ec89b0a0e78236a0d2a1b6a0a042dea078b01ba06e07b8a03db66aa03acd8e
  | 5, 13 => 0xba98328bba918edbba730da2ba68e0a3ba651a8dba346190b9e7b590b98302dab97cec6eb94f20c8b91f2746b900722bb8f8059db8861324b82ddf48b8088de9b802b0a3b7dbe65cb79c0143b6f7ec58b6ac5a75b69b4909b5ec2cb2b5a195efb5869c40b51a9022b4ecc47cb4d92d11b4c25b9db4ba20f2b4abbb3eb424c97db4124cfeb319f053b316bd0eb2f69943b2acabaeb2a35f7fb2a09f50b29ee44cb21e4c78b21b116db1bb51e6b1a43d41b130e6e4b1171d5eb0f86120b0ee2856b0828e90b0544ac6b02bce8ab017a2eeafc4574eafc293dbaf3ca913af09b759af03536fae8e2874ae4be4efae2603bcad9896faacd0462cacc79feeac93e830
  | 5, 14 => 0xc5926a90c58c66bfc5826f9ec54f678fc526dd04c5221118c4e93169c4e31292c4353de3c3d4b0f5c3d2025fc3d10046c3a2f3b9c38d0dcac34ceadac328a4e1c2dcf9d5c23ac730c233a711c22ec43ec21c6a13c212a51fc1bb3f8ac15b0163c0ec319ec0c01f75c0ac569bc05c27b5c05a59a8c056e115c0012521bfeac62cbfe6a3bcbf6ea85cbf419275bf20c45ebf0a580fbeb9e0e8bea1a52abe8e7cb6be1743bebe0e9ed3be043f7fbde2cbd9bde27c55bde1fcfbbdd8f2bfbdc9279dbd47fb00bd453a12bc9aa717bc859ab3bc40334abc31b94fbbd214e9bbcdd5d6bb9e289bbb87b0f4bb7dfc5cbb7d4135bb4f758fbb262b6bbaf60e71bab03042
  | 5, 15 => 0xd40ccf28d4081b7dd3e1df30d3af57ffd370ae1fd3421ca5d2fcf833d2d92201d2d02815d2ad2194d29579cfd25c7229d228d982d21ca24bd20c57dad2007e2bd1b4250ad0b6bdfbd075d02fcff1fa50cfd99a9ace9cc4dccdca9ae1cdc150f4cdbc525ccd7fb950cd7f0039cd5ec46acd5bac44cd547e0fcd2a6198ccf22f01cce10f94ccd8657bccccf848cccb7a6fcc79be84cc51f44ccc500840cc2c2371cbe376b9cbde5a9ccbba10f0cb93ddd9cb8a2d2acb8a1b2fcb34c24fcad24e2cca7b6d1dca2554eec9fb0d90c93c3776c91e2f9cc90455dcc8c7775ec8c3a409c8583e8ac770c967c73de4ecc645fba3c6232f85c5e5818fc5af6147c598ecf5
  | 5, 16 => 0xe2367a9ee2360049e1e60ad5e1b5d680e16d976be1484ce8e115a200e103dde6e0d9e216e0ca2ab8e09e3936e05918a8e044c464e03c9098dfd9133cdfd74daadfa50830df934a7cdefa4fc6ded399fadeaa88f7dea07f47ddbdad2edd951c60dd4e1c22dd1416b9dc2e991cdc182932dbfd1ed3dbeaaad8dbbeecdedb539ff5db45a139daf90be1daf3e7cada989abada91333cda2d6e0fd9dac7b7d9cc2611d9b7a99ed9ae4d1dd957f9ccd92719d6d9005952d8ba428fd8925734d7b8db5ad788e183d6bb6b07d6b9fbb5d62c8e5ed6157340d5fffc2cd537dfc8d4e49428d4d07cdcd4c1fa1ad45f20b3d45ce5edd4538cd4d449e983d43736e8d4239049
  | 5, 17 => 0xf0810a8aefde3f2fef75c326ef71260eef4fc9eeef28222fef20ef6aeed7952eeecc129aeebc4033eeb62293ee7b36e0eda88492ed75e4faed24e68fed249707ecffb455ec49d6c2ebc23e12ebb3426deb5e3367eb2dfb12eb109adbeaa2ac78e9cc0e95e9bbf3b7e9557abde952845ce9442d90e93f6b84e92ec66fe928d543e8faecafe8c33093e8b864b9e88ea4ace88e4065e82f8a3ee8054f36e7daba9be7a59e3be7998fa2e792b161e78b31d8e7713000e718cf3de709914ce700c09de6df2b97e666acabe6189932e61222f1e585e0e4e57a9682e55c1390e4b294b2e488da28e41b71e9e36c7af3e34caa6ee2a93981e27dd0abe23dd32de23b05a9
  | 5, 18 => 0xff47f064fdacc575fd709b81fc719b82fc56a506fc0a7599fbe3a9e4fbb68351fba7e953fb2a0e3afb2167fcfaf7bb9bfae84c68fadc1c94fa913fc0fa67f879fa11ad9bf9d8e1d3f9ab2f0af9759950f93d33ecf9021c0af8fca0aff892db9bf890eaf9f83c7ea8f7f25591f7da0ae0f7ca82b2f7a60ea5f7a40fbdf7961d6bf7620f2cf757354af73cdf25f7371971f675588af636dae3f5972b8cf55fa9ccf53f46d6f5307b66f3f01f7cf3bd01b6f38e08a3f37bc815f290a194f27f0144f27c1a8ef2745ce4f26feabaf256f4a2f1fb3922f1edd67bf1d7d5d6f1b0208df1a203e8f1723126f1324b03f1096776f0ec73bff0da4dcaf0d25134f091c4f9
  | 5, 19 => 0xff5e8c71ff552a50ff52292e
  | 6, 0 => 0x9bcd6a009708937090e685808e325a108e0581708d5c76f08ae17070858d46d08314bdd080e455c0803af9207dfc919075b2651071071f5070ea3b1070e89e806d6135a06cc3d2e0690698406875eba05f728e005f12aad05d7dcd605a2b04205a06f4d05699d6f0547e93d0525184405101d2e050fb3e304d54a0e04ab5bb5044534b903b21bab03841af5036edb87034db9e303023e9f02f8cf5802e86d4302e4a7db02e215c902cf6a9102c1a15a028c2f0b02884be60267b7d30263c20a0235f664021e7d7f0213a0f301f60a2f01d303ae01867c2d0152872f011d5bad010d5a5400eb50f200bf18a700be134f0079b7ae0073dccf003d04810034250e
  | 6, 1 => 0x154971bb152496bf1511ff5914fe7c0914aa0dc714a77945148410b51431567513d08aeb13ba7a1213abac43133bbcbf13176d331305130d12faf3b41240d72e123e6f8011f284df11be97c11190409a117b8de511747f09115887641102402c10e0f34e10d37f4710c54c0910b04a4d107f9b10107e70411030d7b50fcf20ea0fc900c80f196d780ecf05060ec8922c0eaf5f880e93ee180e93c9a50e4f03490e455fe60dc4aa070dacb0f10d8457800d4b6dd10cfaf7750cd85ea20ca0c7f00c985f7d0c70447b0c390c170c30218b0c20fd770b3ffc1e0b325fcb0b075b350ae3f09c0abc78860a9842ff0a81e40a0a54fcf209f7f0a909d5ab8409cdf02f
  | 6, 2 => 0x1e509be61e1dd9871e1cef001e1b79571df6ec961df26a2e1defc24d1dcf63ad1db318751db13f351dad68fa1d7981861d703fdf1d47c44a1d12926b1cbd7f461c73551d1c52ed7a1be9fff81bc67aa51bc62ab21b9f059f1b985f0c1b73f0641aeb1b4f1ada82a21ad68ad01a89182e1a748ed019fb657c19d3d60419c4b93e19a7f9051940b5b619109d1d18fdbfd718ebc3a71872b7d7185b6b2c180898fc17f1219617b880ad17ace86d1787dc3d177c24c61764d5bc175ff50d172b0e2b171cf20c16e9d9a216e3371f16d05d6716b99ca31675787a1662ea3b165287dd1637535f16294096160cb09915ba3c7015adbaa115a9e466159efd781595b443
  | 6, 3 => 0x2722a61c270341992700db8626a8926026a6b907269bc0a02690db6c268f235726709e2b267065c12635afd0261d646725ec532c25de502925c597d425b8c125259ef79f25985160251e42292511cfcd250c08f02476d9b1247266082468e03424682d3e241c16f5241a1c8a2411350123ed848c23df970d23a44f3423a111362343be95233e5c3622fe13f322e53f6022b6adfb228655b5226f91da22552577224ab8642237d64f21eb52c221dbee4021a83c582195a08c21678db921629922215ff0c62108182b204a4b142041a4d6202af00e1ff8334e1f4676021f2e92bf1efd56f21ee958fc1ee612e81edeea391e8f95e91e8780ec1e78fd0e1e6343d5
  | 6, 4 => 0x30a4331c3062365630522bcf303585fa302af25d302215f9301a52d12fefd0292fd74fd02f4d878a2f4389592f182d832edd137a2ec97a772e7422bf2e616c1e2e2adbfa2e2a352a2de2e58b2ddebe312d83eaf12d5188b72d3ee44a2ca566fa2ca2b3522c68ffbe2c5718362c2ee08b2c1cf3232c1ab1222c00180c2bbfcc632bbd93dd2baedb1f2b6077212b53cc932b30c6122ac17ab52ab3d4262a8888fb2a6e952a2a583d8f2a324aaa2a2900cd2a16faaa29c497d3299b488c295ed50e28f7421f28e44baf28db5b5e28cd546628cbee5a288d9655285305ef2836e8352825911527ee8aa627bbedca278c51e6277e73842760e509272801d02725340f
  | 6, 5 => 0x37dc8d8237cea1dd37bca82537af42cb37aeca8137956e9237879e3a3778666937604dbc37450a633712c1b936ec70b536eb20dc36952a533694bbe3367397ed363ff684362b2c283615a83c3610cefa35e2e68535b6935635b409ad35adabf935876f85356e5d68353c336f352e426734ef5dc434debb5634b2c15034a2746c348a3ae134593925345908c43456d4f1344aa51d340f849333da748533aca8df3390e857338cbf593357512733238c9032ffeceb32f53d1c32e421d932ca06ed32c7717632b5122132a3aff7326baaab323fad843227a55f31d8d99831a83912319c093e3192a24d3165d130315c813d30f8d12030dd684130dc724130c34199
  | 6, 6 => 0x41cb3ab341b6b09c4158d4b64154d289413d9101413b55dc413657444130674f412982ce40fff91a40dda29b40d73a8b40a466804069de5740679c5640609c0e404a15994023b4c1400c4f9a3fe6763f3ee28fec3ec930143eb2ffc13e76c3f53e4f185f3e30d9f73e2eb0bc3e12113f3df8ec5c3dbe64473d7fb1413d489f213d1aa53b3cb645e43cb1041d3c979c4e3c91bf083c6f9c7a3c473e6b3c3da8f13c1242753b9dee5d3b0fc8683b0ac7c33ac6c9223ab5f11d3ab2908d3aaf50b13aa3af4c3a21a1863a0e3fdb39eede8039c1009b39af724e39ac2850395f86773904f1c438fc748638c96c7738b3d7e238a78e5638a27e16385fbf9a38282444
  | 6, 7 => 0x4c7a2a624c6af6e34c626c944c5723e14c4570e94c3447774c0c5c1c4be35e164baee6ca4ba9d3944ba3b4bd4ba05b154b74261d4b09caf449d0e0be49c5299a4980c9eb4941db0e4925c638490779be48f4493c48d4aa00486fb87d486d62eb486b20ea486110c4485e9910484a81c4482c6ce948057c3a47e9fad347cd91bc475be418474c31d5471cc9e04717834046cd19b946c2b5764647d75845e5ae9145c4c07645a2de6a457a8313454f2dda454c1831451e9d0d44f1017744ee70e844e87696449033864479d4914469bc804460394e43b5d1d943afd2c3439cd6814311e00d430fff27430dac0242adec5442680124424b206d4208d49941e6cd96
  | 6, 8 => 0x5616243655fcaf1b55e37e7355d91f1f55c8a0c955b9a3ef559e073d5576db85556a3a03554252d3551591c554ff4fd2548fa6e8547de2ce5450f0ee53e5018f53b0bd84537442a6536cc20553697bf1535b743b5352dbfc534b18d4530962df5306528052fefb0b52d5ebf4528a731e52666e7b51b82be551b806e0519c66745195fb74515c06ad5150a517514d36e6514959c950f3e4e050d29f41509552cf506d6901505ef47d500fbc154fc4f8074f8ed2044f665d584f5dce8a4f14721d4ef6973b4ee689a54ebfa6214e9c9ebf4e71eeda4e3147724e17b90c4d9364414d8ff50f4d59cfae4d52b26e4d31ae864d2db02c4d0aa9ab4cfbcb3e4c98e822
  | 6, 9 => 0x5fd81e995fd4af9e5fcf8d8b5ed87c6f5ec8709f5e8256105e68b1615e6732e85e1cb1605e14a55d5de708315dbb5ca95da239c05d8f9cec5d7c0d325d35f89f5cfff10f5cfb28da5ccf7fa55ccbb6c25cc870ae5cb9706c5ca2da2b5c74b8c55c0b5db65bbfe4e05b4a796c5b4a02165b310bd45b1fc2de5b13948a5af4f0315ad1d8365acd71535a77d9425a39a3335a02bed059cc5dbe59c2b146595f8b41594c4dd9593e8c50593a6ef358c6454d589bdd8d58778e015870ed955843d4865827b83d5825776458050fc15802df1057f9599157d12b0a57ce824557925698577cd7d257683066574480ba5716721556daab1356b13b9d568ca4e9566253cb
  | 6, 10 => 0x68fba7d468c7445f68bd135b68aa804e67f6105e67ce609f67ce292e67a7393c67a083b8678acce367764435676cbf2f676a777a67533db4672f939366fd32c366cce19266ca140e66c50eae66bec15e6665aa5b664ae9a466361f37662035f465f87d3465dc01b66576ba1a656b2b226551dabe654d1391651cca5864cf9bf364cb9efd64ac4feb647e4f59641f137d640bc9e1638488f063815340635844176317191e62efc80e62d8cb5d62ba9f26629d6c25621e05ac6206436461f1b0bd61e9280061cfe2526186acfa61591ef56151d56760ee103a60d0bd9d60be2b3760a73333609eeb776079b93d60428a3d603f7afd602b049d6028fbf85fe0f656
  | 6, 11 => 0x71b3a56c716ba5107168b59d712b82207114b50871039af070f98c1f70ee55b670b0dfb970897a4b707c95e2703a9279702a07ce702205e0700b2b0b70000daf6fee62e46fcf20816f79c8c96f72a86c6f56c2486f21ee3b6f1424196ef11d986ed5aed76ea106c56e6251506e56217c6e27b6986e0b44a86df4e6da6de7112b6dbe1d086d8afbdf6d88fc326d885acd6d10a2c16d0dca476cef9e386cbd17356c74a3716c34aca06c2e0b7d6c0b07436c06515a6b906a936b84a6156b7336dd6b497c536b2fd94b6b18b9426b0858f36af34ca26adc14146adb7e706a77a9b66a71db586a361c096a113e516a0d4c996a08b37069eb21f569ba609a68fe7558
  | 6, 12 => 0x7b67d07e7b315da37ad5106e7ab0c1a77aab3ea77a8809207a6cf2a079e49cae79bca99079ab0ea37980fa9d793e017b7934ff0f791796cd78e3a257789878017889b8cb78393ae27821288777dde01c77c9e0a677b25231779000f776f5aa1176eac81d76e74f8a76e6030776d95ce576bca34e7665d5e47659a61076437e8c7636655176106c1975b58fa9759ac684757815777576c4be7569fc00755aa3947501971774f322cc748f5ffc746c810d743c2c3e74368725742252d9740051217400261373e73ac773e588ba73c434467393ef2773922bb4732a88b0730a78ed72ee731072db83b372d0a1bf724ded0672474c9a723792f772055e2771b3f4f4
  | 6, 13 => 0x83aeca828378e3398334e23783323dad8318983a82c035d782afd9c68243495082429714823bd3da81f9e9d081e8214281982f9f819411788176e2bd8151e1eb8115507180e5d59d80c35cf3809983fe8072b849806bd1357fcd653a7fc2be357fa199847f94c4517f7eaf9f7f59c4097f4d94357f4c00707f37304f7f36bd887f2a8db47f2a196c7f204e257f03f1ef7ef9540e7ed2bb3e7eb998517ea4ef987e7e9d6d7e64b1e87e5f9f457de710f17dcc42517dc40a707db385cb7d912a6f7d8dfe2d7d6c94e17d50ac4f7d3bad847d30c82d7d1b8e7f7cf77d0e7ceebf1f7ced78237c9d14ac7c2f967c7c204bf77c11e3557bf11d917b7db71d7b73dab0
  | 6, 14 => 0x8b107de98b100df28af8ead28aed07718ad7dd008ad5ad0d8a96f6f48a891e678a5834378a44ca5a8a2313618a0d30628a0262d089fa448e89ec54d589ea259989e3712a89cc8cc589b939d689789ee9896e4eff89520777892f00f6892253d288e7cf0888deea2388c8115d88c1535f88a6493a889e4cde887b69948848345a8834922f87f1fc2087c8f0e087b0fa5687728b928767bfb8875ddacf874f85118746ee6487347efa872d9e0087234ecd868bf3dc863015f48615cc7b85fface285ee600a85d22e77859b3f6d85786d548562c7178556b44184ff671984f1bb078498e27d847655f1846d67a084313dac841129fc83f99ff883e1379383c6e6b8
  | 6, 15 => 0x92f7bfe292db619492a897a7928ca2fb9280ec809270b6af926c5cb592635de4925320da924de4fa9216dc009214761291fda8fb91c8467d91c306aa91ad8c2291aae3c391940950916c5d9b91438676913b7827912b441d9125d8669114c0b390a9cdce905a182e9037842e902502c190218c2590126ad58ffbbb4a8fc11e3e8f9f491b8f62dfcb8f4167698f12026c8ec454608ebd0c3c8eb2c4d18e8e2e988e6617a88e5066b38e4b490c8dfa7ad48dabc7b38d9246d28d7bf1e88d6a4e2c8d402c508d164d388cf09a638cb3c2618ca8e06d8c8878ca8c4470e28c0c227e8bef9e0c8be54b888bdd9cd58b5c272c8b4bdef58b474e318b377cfe8b1dc9d1
  | 6, 16 => 0x9cdb5e9d9cd28f0b9cb03dd19ca2d3529c71811a9c57bb729c537c5f9c2ea67d9c15e6eb9c0b04f79be93a109bac7a7c9ba24f159b6c50269b19c4bd9ae136e49acfe29b9acb5afe9a7ff39b9a7ae06e9a34785799fce9689979d832995c691898e50ace98b8b5e5986ebcdc9854fc72984ea54098403df9983eed369833b312981c00f998080f7e97fbc08d97fa2e5d97f04d0797ebb34897a176a89765e2d4975a8c60974cc9ae9744d38f971e05ce96c72af996c4e8f89643c2e1963c03819634f1e29620cdb99607d52a95db0c8d955433159534121f952f885f951c7d849501bcb994b746f594ac6501938225ac9360d6239359394b93164029930465b3
  | 6, 17 => 0xa6a39789a68c02ffa670368da64d6884a62a6203a624abf0a5fda5d1a5ec1ea6a58a8dc4a574b4b1a571bebfa544463ea50ba555a4bce6bca4bc1bd9a48e9414a424cd30a4012953a3f3a4d7a3b10943a36fd4baa35917e0a328667ca3172030a3055ffba2985728a27a5555a2197faba20e64e8a20a8592a1cf958da1cf6cd3a1ca3acea1a4830fa19558b2a17d5cc6a125bec9a103fd05a0afdbffa07d0913a05439d49faa6d259f8b5b249f8b0e259f77bf479f514d169f4858239f2c674f9ee7febc9e6761c19e3f88159e3bf4849e1844199e0b59be9dcda1899d9be44d9d8709309d597a5f9d505f499d4fbd549d40c1aa9d154d749d0b413c9ce558d4
  | 6, 18 => 0xafb87f05af4b1363af3fe357af229faaaf0c91afaf0c50cdaed0b37cae8e8bd9ae8da5faae82c406ae77fd6cae5a0a99ae329b9dae2e77acae23b544ae068e92aded88d1adc690deadb7806ead8d01a0ad6ae405ad1238faace92dbaacdc1e1eacd13730ac87fc92ac77773dac630200abd42827abcfb54bab94fd18ab8142c8ab6d59a5ab2beb10ab23472dab08e48faa67f05daa5c8d98a9dbc776a9cdbf62a9a3d625a998e84ca99692cba96993e6a9033a67a901746da8e20797a8db11cda8d64237a8b63857a89a3d1ea826c5b8a82387baa81b08b7a7f8edfca7d30daca7c38b75a7adf1b9a75ce5bea7543096a731d57ca72febe3a71178ffa6d1560f
  | 6, 19 => 0xb94d14b0b91eb728b8f9c910b8f8059db8b322b8b8b2c51fb87c2252b86b315eb8438ef5b7feb9e5b7e1b8c3b7d05f6eb78d6c69b748e834b72fd964b727496eb6f31b17b6e34384b68d95ecb65b501cb63b12dbb6282004b5fa4bc6b5e4ee3bb5d74545b5601ceeb53a1569b534fa6ab5331ce4b52f082eb4f880bab4f023c2b4dfa2b2b4abbb3eb479fe02b4447f38b42f4fc3b4210424b3ada087b30e3345b30b489ab2f819d7b2b283acb29ae40eb273a430b2158ff1b1d3ff3bb1c91d47b1bb51e6b19db42fb16ced4cb12c5f58b10ce676b0f6447cb09dde73b0695048b0550264b0461cb7b04619b8b04242e7b03b9d7fb029aa60b0270c4eafc9b9ad
  | 6, 20 => 0xc28e7705c2503fa4c23a04c5c224d6c8c1cab0b4c1c9c8f0c1b05cbdc1ab4c5ac18450bec181fe77c17a99e1c12a8f9bc0fd80ebc017ad3cc00dbd02bff6d49fbff207f3bfda3574bfb30451bf8eb4d8bf7ec8f7bf73c458bf6f7025bf60ecc9bf5a82edbf594083bf2a8f72bf2625d0bf20c45ebf1a5ffdbf0dfe09beee2b05bee3ea7ebedb42b6bea1a52abe945a87be46ffe2be3e976fbe1e7a7cbdd8f2bfbdb08a56bda1969cbd4633bfbd2a2e34bd1089e1bc962264bc861faebc3e42a8bc17e516bbe2c440bba95875bb53bbcbbb48e7eabb1e4143bb124b58bacfd5e9baa7bc4aba651e1fba601968ba346190b9d783cfb9cca1dbb9c948c4b95ec9e6
  | 6, 21 => 0xcad53c73cab6d50fcaaaca9eca7ee774c9fd6b53c9f4a7cfc9d65146c9c9d419c981b01ec952059ec943a257c92e142fc8b530c7c8b4f508c88af5bfc8324947c81e7d97c816719ec805f733c7fb7716c7e8805fc7e16c95c7dd4e4bc7b2de17c7aa28e5c78f37d5c77b6f45c7501c58c74f72e6c7328594c71cb3a0c70f7f13c7002cb1c6ea77a8c6e6c6edc6b5958cc697df1bc65ef81ac64db137c645fba3c60cc68ac60be227c5bd4221c5b6305cc56b5c1dc55d9d9fc53324f3c4f54c89c4f407e1c4bf9df2c4b36e1ec49216c0c4522240c44f91a3c3e648d4c3c41cb5c3a41e67c34ceadac33d2a37c321c5d7c2bc2127c2b580bbc2b3507bc29ba354
  | 6, 22 => 0xd3ca03dbd3ade2d4d36c21c9d3674b31d34eb486d301c117d2f59143d2ef7b16d2d02815d280dfabd244b3f0d221dff9d18f0dffd18eaa45d16ba3c4d0e63466d0cab52ed0c366add0a5f4f7d083a3bad065d49ad045bbaad041e950d040df37d035cddbd01d5254d01050ead0097bc7cff6d3d8cfe6119acfaaa443cf76a7c8cf3b04beceedfc3ccedbfa08ceb7e160ce5a5944ce272d48ce04b6f0cdf67f11cd830333cd7a1633cd5db9fdcd5c4717cd453d91cd2ec31dccf22f01cce671f3ccd8657bccc6e345ccbb3007ccabdf97cc9576e7cc84ed25cc5d6ccdcc596159cc260a5fcb5c816acb530156cb44e8cacb1d2f09cb16fcb1cb0c5b80cadda013
  | 6, 23 => 0xddd8824dddc0e914ddbca7d9dd6f2059dd50d412dd2dcd91dcfa0485dcbc3e1ddcaa2ec1dc95b72ddc75acbcdc69506ddc63dbbadc182932dbf8290edbd5b9f6dbd1ca47dbadd2c6db9d9f82db6acfc5db40e676db318635db052b15daed9f02da5baf8bda4418f6d99a3adcd96491add95363cdd945c0cad8fd69ecd8e63cb7d8da636bd8d1ee6ed8ce39c2d8a9798bd869592ed854f599d83ff134d837135ed816d61dd7fc0e3fd7d2369ed7989266d788c904d7452f91d73e8952d73b4e47d738b231d72ec13bd710bdacd6911e06d6375a38d6168156d5bfa681d5bd6480d587660ed580484cd4c794ead49559cbd46dfc1bd461654dd45ce5edd44386ea
  | 6, 24 => 0xe609237ee5ba13bde534c018e52161fbe519a9c9e50b0306e4d31e12e4cca0bfe4ad7b21e48d3414e476da05e4685a9ee45543ebe3d9ae4ae3cd3baae3c98933e3985d2ae3852ff3e363ef97e33736b5e333f0a1e3311f07e324c2b8e2e800f6e2b5973de23ae977e2271799e21617bae1bccc33e1607024e14b5433e13b1a98e10ac442e0e7bdc1e0e66b09e0d0edd3e08dd43ae06e3e20e06924c4e037ddb1e0327777e00f70f6e004abd1dfefe054dfe1a550dfd841c3dfc7f924dfb86840dfb23943dfa46e7ddf934a7cdf8c4d98df7fa074df758152df3c36c5df0395dcdeffab2fdea30cfcde701c0ade58d50dde385244de3828a2de1a05eadde1bb45
  | 6, 25 => 0xf07ec09ef07cbe44f0295d9beff1c27fefd724d4ef89d0edef4591c8eec0558cee691450edb87a67ed787b64ed3844acecfe0383ecd6dc99ecb0ffb5ec803a1bec7003c0ec66f16eec6521ccec58c87febf6a754ebb3426debb33fcaebab87f7eb99de34eb7fa947eb7d972beb4acb05eb3e9b31eb380cc1eb07796deaf2c363ea6ee52eea4719deea0c2ce0e9ebbfefe9d817ede9b685ede9738ccbe963a08ee94e1581e93ba684e90e48d6e90a20f0e8f369efe8f13d20e8eb4255e8e769bae8de9531e8c45b41e89158cee88e4065e86d27b4e83b6245e8212371e818ed96e7f22cede7d5bd95e75b040ae6eaed8ee6e3627de69ad6bbe69a3e23e62cfeea
  | 6, 26 => 0xf9f0b9b6f9eec526f9e286fbf9a76f19f9a0568cf99d21ddf9941bb4f962ac9df9021c0af899cda2f867ff3ef851a049f80f2db1f7f95edbf7f064eff7b5b6a9f77b69daf749165cf70114eef6f4052cf6d0638af6aee71ff6a8aa6df6366b78f6200c83f61cddc0f5df1905f5adf8a4f5861174f5430e73f5308dc4f5163816f512372af4e5cb0df4b25a5bf496e4a2f487bc2bf482905ef3af0c8bf3a20c95f3969a9df363928ef34685bff324787df2fb0a7bf2d28188f2aa2d1cf2960b7ef24a9e72f24968e2f23fb833f20d7263f1f8a255f1edd67bf1ed3522f1deb6d0f1c99cc8f1b5fb1bf0fe9776f0f2e4b7f0e71cb1f0d5d081f091c4f9f088c7de
  | 6, 27 => 0xffebcc16ffc6b55aff6bc70cff66ae84ff4b26e1ff48a35aff0ced61fefbda1bfef0f827fed3e81efe80d45cfe206254fe06d4f0fdf3a44cfdb590c4fdb17d38fd8db721fd899608fd7fd924fd52cf7dfd434a8ffd0f7563fd0c2f4ffcf27378fc87ff7efc425c48fc129321fbd57bf3fba2ff3cfb9a1f31fb4e455efb49a418fb3e8c97fb289185fb1b8616fac0f34cfac02050fa960cc5fa94e217fa33158cf9f56592
  | 7, 0 => 0x1149c09210d37f4710d37ca4108d2ef01079dc010ffc9cf20fe2f5fd0f9f8c4e0f88b3880f8770120f66eb650ed6c2c70e93c9a50dee402b0dae7d3f0da078970d5061c40d4c96070d2d5b430c5be1980bb25d320b61c3970ad1cc270a8faf6b0903393f08fc760508a8c36d0858d1ca08314bdd082669e907e1138c07dfd88f075b2651068e0765067d842d06623baf0655667c063f51ca0606a7e305eabb9705e0f05005c4941a058e7afa0577ce0a0524e8ab04cf90f304ac8a72049fdd4e045c739f0451cc9a0423d2b603dc30aa02f038a702dce4b302d28580023e594802347cdb01ca6b9b016f12a7012d94cb00f5f6d000bea4e100a53ed900419cc8
  | 7, 1 => 0x29f586e8296a19c6293af78028ff385328ec13f028da21d6289037b82865253a2859a79a283dfef12752c04224e6f23424cbfbe92486eb5e241a1c8a23a111362363757d22d1ba1221da66e8219084c6218bfd29214095c6203a7a5d1f0f02001f00e0241ec8b1a91eac55731ea5eff81e82e9771e1b2e8b1d47c44a1ccf4c5e1cc877551c5c0c7f1c1442061bf4b44a1b4c6fab1b27f6a11ace357e1aa9f0cb1a19db761a0607e719d6e254196939d2194d4526190492ac18be4b261854c9db17fc1a5217e67a91176a6ff916e9d9a21681c06916688d0e15b201d3154ed0c314f761ae13b9f12f13b13c8e1305130d12c25d0b12ae333911b98cfd11855ea6
  | 7, 2 => 0x408d44063f73c4e33ebf5c103e9101993e5857293e4e0e943e30d9f73e24cf863e0c00813e098a5f3db3bd423d28d5d63d1bf2473cfbb5063ca819173c70c7283bfab7943b82297c3b5f98d03b0521633aeff1ee3aca21403a6e42b23a11e40339c7b61f39c22b4939b8bc0238d38d9d3889bf72382d8f7737cd88a137604dbc3729f2733715a48f36fc3faa369bcabf3679213035ccf2f8359155a735389f9734c730bd344da3cb3409a4e333e11ac432a4945a32559f43322dfbd031f89b7c31c104ca31b89c57309c69a12f76da822eb196fc2d5188b72d4ca52a2d30d8b82c73cdf82c02fb1d2bc5a8372ba2a1b62b7d88e72ac2ed1c2a89da492a71ab6e
  | 7, 3 => 0x55929e83556f980254c5591b5463c63353945f9953878570535619125306528052b63bad51eb557c51940ad2513f899f513d2ffd513aedfc50b549fa5074096d4ff54ae64ee4d4ad4ea20ec04e83b6344e3c11704e10be834d0e53624ccd68b54ccc84524c9eb05e4c7de44c4c6c5cb04c483eaa4c237e734be35e164bc193f94bb118464b9e8d784b90db054b12c46b4abf34794ab88e3a4a8ac2944a84bee04a356adc49fdcc62494f19304910e1cf4863fb6f4854072847d6ead54658d755463f6b224634668345eb319d45a270e1459be4e144ff399a43afd2c3438380af4370d8c042cda5d4426801244231e64841b323b441351dde4125c04a40bf4279
  | 7, 4 => 0x719a673c712b82207107bc0971039af070c097ef700eb7ac6f9f375c6f1424196efc04706e27b6986da404a86d6da3966d6abe9e6c7c20f26be204266bcba5316ac31b446abc0d4f69b07060699a116b68e7b9c468bd135b6821124f6729117366f87fdc66750f6365c4a35a65197738640bc9e16402ccc662d8cb5d61f22860616b7c26614875a561327f4f6104bb2160f85ed260b24994609d1116602b049d5fd2cd675fc0949a5f8edbed5f00935f5ef7b5895ed778485deb7acf5cb5ab6c5c884dbe5c8048ac5c65473d5c0b5db65bb5672d5b0429155a90fdbf5a2cc3f45a0f56b1590ac3ca589bdaea58778e01582029c5578b575956ddf47f56b77603
  | 7, 5 => 0x8a96f6f48a4127ca8a2f7db28a0e5c0e89cc8cc588df1faa88d4431e887880f18813295a87cdfc7f8773b6408750afbf87347efa868518948662121385d2866e84f1341c841371a8839cc6b9836fb0fb82944ec18263a167820ee789820df30080c572b97fc2be357f6da5457eba01067e7fc81b7e7658d47e09b8877d912a6f7d47f5177cf70da37ce0aeae7c9fbb307c886d407bd6da417bd2d9557a8a76dd7a0727ea79b48614799323b379917f9379712dc8794168c0790b409d788cfedf7889b8cb78769d4677d5942477bf39a177b386e277496a0976b6384e767c4387761421ba760633f3758da5db750f0509750dd05074391d8f7394c7a2724ded06
  | 7, 6 => 0xa6fa7f23a6f784bba6d1560fa6ae4f8ea6061277a5ef34eaa4de7bb2a48741b3a477aa6aa473baa0a4576d29a448e8dca35154b8a333f748a2c78c72a1ee27a7a13530fba0855b699fbe62029f6991079eb1c3c19e7922d89e03df319debb0569d90ff929d8cce3c9d5977bc9d51ef2e9d132a089cfe1cf69cf7f58a9be5d0a79af8786c9af1f8a09a7ae06e99fc5eea97f0de9997c2e25797b6af33979421729785ee349767897496f179e095893457957001b395546bd0954242ba950fa57495060211934c4de192f9ae4292a897a791f301f6912b441d91276de290312b628fcf0a838fa3c7cc8f96699a8f6eb9328ec451bd8b6b267e8af63de48abf2da0
  | 7, 7 => 0xc47f0672c44ca429c3583e79c300b2f0c2cb71f4c2c09000c29d897fc2709c23c24d72acc1d06a93c191bdf4c183a57fc0ccb756c011f421bf9ed6cdbf1a5ffdbe390894bd343a18bc9fcb20bc6e4e24bbfcd59abbe767d3bbe525d2bb9f5d81bb63ffbbba4d6184ba3cba5eb9cca1dbb9645222b9004fafb8e8478ab8997bc3b7b29af5b79e0a6cb6eb9488b6b07254b548394fb5453f9bb4f144bbb4a387b6b479fe02b3dd4916b1c91d47b1a8b5a4b0e9a2f8b0304accafa4eddaaf1a8168ae7c8ff5ad9ba66ead5c62cbad4fc582acf651fbab377bdcab28cf69aaf26b51a9a91b02a946f7e0a93a9b91a90b5a8fa901746da8f8787aa89c906ba70aed3f
  | 7, 8 => 0xdfd0cd6adf5c7fb8dec3813bdeb9fbbcde91cd35de6d518ade141d40dd22f5f6dd1f91ccdc8942f4dc7a461adb1bb34edb1a88a0da682d84da2d15a2d9ffdf8cd99a3adcd8114742d809fbf4d7e1ea61d793416cd6911e06d5d51448d5c21cb8d580484cd549e73ad54416e2d454066cd3a300e0d39eb8c3d34eb486d1fc5af8d0f46501d085cbc5cf7cca72cf2e0516ce5437ffcd8357a1cd5c8322ccd99029ccce2e93cc774bb9cc5028bdcc03e04ccbeaf27dcbdf3f38cb0c5b80ca91fb99ca65ebfec9dc58b3c9ce4e2dc9aed0eec88bdcdec87954bac7f1097ac79e44c6c72ea1c2c72ac26cc72a8082c7213e39c50fba8ac4caa9ffc4b98e87c4a34fb4
  | 7, 9 => 0xf3d81e3af3c445d7f364bd3cf3476a22f2c6f385f29a530df27df6d7f2761f90f1fa73d3f1f8a255f1d95b6df1d76d52f1b3eecdf1acec53f07b02c5f03d6be3ef6b2279eea3cafaed8d83bded8ab639ed36ae78ecb91f5fec9ca3e1ec127ce9ec0703c7ebb81bf5eb8c4128eb6bec60ea5361cde9dfdacce9d3aaf8e9b06a39e90685aee890847de86d27b4e75f8da2e74513a2e70df40fe7001d28e6a48d98e69551c9e542f83be537ea16e52df9dce529538ce4f1da93e47bfed4e462dbebe3f69acae3bbcb05e3b49761e37a1297e2f3cdb1e2d0c730e24a6b0ee20b1b97e1b5925ce18a373fe13821f0e103011ae0c2b91fe08cffe9e00cf004dffb111e
  | 7, 10 => 0xfffea3a6fe8a82d1fe100902fda7f1b5fda6a532fd99ff10fccc0c5ffca905defc58ef0bfbc23942fb2d2338fac0f34cfac0c83efaa7a2e8f874971ff77181e4f6fb34a4f6aee71ff581e759f562262af4cbe6d3f4ac0a1af4890399
  | 8, 0 => 0x793e9902784995db78268f5a77d678877278be20711403f86f55a7b66e05b5cd6bf88c416bee9c076a75398c690b0d39684ad96a67522322652df3b563e033f760c081b75f3220dd5c808a965c0a89655a0f56b158bcfd23563d6c9d5514da2a538ed0be5310cae851529dc4509cfade4def43ed4d79e4744b8b4c2a4b0d4654490e14d7465f78f842a809fe40fd5c89408d44064048337b3fca2da53c05e1c63889bf72381d549c35db239331b30d7c3069bd2d2dbb214e2d46a6c32b384c952b180f542a980ae424c4815c244d7067241a19e723bebf211eb180c41c02e4e5196939d2122bc8a911b6e00f117fcfcb1101c9f5108d2ef00451cc9a03490f6b
  | 8, 1 => 0xf10b2f57f071128bf05ab396ec854585eac36ef1e68136c5e43a9cd7e2760958dfcb65f5df5c7d15dee0cbf0da5501c4d7fdd228d544585fd35f5289d308e0d5d271ba71d2517d30cbf192e9ca317aebc98e47ffc70e6481c4cca2acc242cba7c18ac36bc088584ac018b546bf942fc8bdaf6fc4b9653685b8b93da7b8793e82b647aabcb1838f47b14a7c74b0b62913aba7945fab478d89a5cfa42ba38fee89a0c6aa129bb803d9984600d19794217297941ecf964bbefa959764f29595db7995546bd0915051968ea1b5b78cc74a0e8b607f798b1d15ca8ae474e1892c06bb877f470c84d0ab2d83199136816845137c22c8557a98c0657a080c4d795af538
  | 8, 2 => 0xfe96364ffd76da79fcd4c3e5fc4e4806fbcfa734f42e45c1f33cc31df1f9cd03f183bd6f
  | 9, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308e2cfac9ed43a869fc708d5a6c68acfd0b40748eeb158ad0f77cbd1824dcf06ac46d957713d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303030303030000555500005555fff0aaa0fff0aaa0fcfcfdfdfcfcfdfdffffffff00000000ff00ff00ff00ff00fcfca8a8fcfca8a8f0f0f0f5f0f0f0f5
  | 0, 1 => 0xf0f0f0f00f0f0f0f3333333333333333fff3fff303030303f0f0f5f5f0f0f5f50303575703035757ffffaaaaffffaaaa000f000ffffffffffff0fff000000000
  | 0, 2 => 0x5555ffffaaaaffffaaaa00005555ff00aa0000005500fffcffa8fcfca8a8f0f0f0f000000000ff00ff0000ff00fff0f0f0f0f0f0f0f0cccccccccccccccc
  | 0, 3 => 0xfffcfffcfcfcfcfcff00ff5500ff00fffcfcfcfcfcfcfcfc00000000ffffffffff00aa55ff00aa55cccc8888cccc8888030302020303020200ff00ff00ff00ff
  | 0, 4 => 0xfff0ffa000000000fcfcececfcfcececcccccc88cccccc880f0f0f0a0f0f0f0a00ff55aa00ff55aaff00ff55ff00aa55ffffffaaffffaaaafcfcfcf8fcfca8a8
  | 0, 5 => 0xffccffccccccccccffffffff000f000ff00ff00ff00ff00ff3f3f2f203030202ff00ff55ffffffaaf0f0a0a0f0f0a0a0f3f3f3f303030303f0f0f0a0f0f0f0a0
  | 0, 6 => 0xfff0fff5fff0fff5ccccccddccccccddfff0fff0ff00ff00ff00ff00000000000003000303030303f0f0a5a5f0f0a5a5ffffffaa00000000fffffffafffffffa
  | 0, 7 => 0xf3f3a2a203030202f0f0f0f0f0f0f5f5fcfcfcfcfcfca8a8fc03fc03fc03fc03ccccc8c8ccccc8c8000f000a000f000afffcfff8fcfca8a8000f000f00ff00ff
  | 0, 8 => 0xf0f0f0f0f0f0a0a0fffffafafffffafa030313130303131300ff00ffff00ff000f0f0f0f0f0f0f0fff00aa00ff00aa00f0f0f1f1f0f0f1f1ffffffaaffffffaa
  | 0, 9 => 0xfffcaaa8fcfca8a8fff0fff0f0f0f0f0fcfcfca8fcfcfca8fff0fff500000000ff0fff0aff0fff0a0f0f0a0a0f0f0a0accccccccccccddddcccccdcdcccccdcd
  | 0, 10 => 0xfcfcfcfc03030303ff00ff0000005500ccccddddccccddddffffffff00000055fcfca9a9fcfca9a9f0f0f5f500005555fcfcededfcfcededfffffefefffffefe
  | 0, 11 => 0xfff0fff000ff55ff00ff00ffffffffffff00ff00fff0fff0fff0fff0cccccccccccccdcdcccccccccccc8888fffffffaffffaaaafcf0a8a0fcf0a8a0
  | 0, 12 => 0xff00ff0000ff00ff00000055ccccccccfcfcfcfc0f0f0f0f0f0f0a0affccaa88cccc8888ff00ff55ff00ff550000550000005500ccccddddcccccccc
  | 0, 13 => 0xfff0fff5f0f0f5f50f000a000f000a00ff00aa00ff00ff00ffffffff0000555500005555000000000f0c0f0c0f0c0f0cf000f500f000f500ff00ff00fff0fff0
  | 0, 14 => 0xf000f0f0f0f0fffff0000ffff0000aaaaaaaaaaaaaaaaf0f0f5f500000000fcfcfcfcfcfcececf0f0f0f0ffffffffff00ff55ff00ff00f0f0f5f5f0f0f0f0
  | 0, 15 => 0xf0f0f5f0f0f0f5f0fff0fff0fff0aaa0ff00ff00ff00aa00fcfcecfcfcfcecfcffccffccfcccfcccfcfcfcfc000000000000000003030303ff00ff5500005555
  | 1, 0 => 0xf0f0f0f0f0f0f0a003330333033303330f0f5f5f0f0f0f0fffccffddccccdddd0c0c0d0d0c0c0d0dfcf0fdf0fcf0fdf00f0f0a0f0f0f0a0ff0f0f0a0f0f0a0a0
  | 1, 1 => 0xf0fff0fff0fff0ff00f000f000f000f000000000ffffffaafc00fc00fc00fc00ff00ff550000000000005454000054540f0f0f0f000000000000005500005555
  | 1, 2 => 0xf0f0f5f0f0f0f0f0fcfcfcfdfcfcfcfdffffaaaa000000000000000000005555000f000f000f000ff0f0f5a0f0f0f5a0fcfcfcecfcfcfcec0f0f5f0f0f0f5f0f
  | 1, 3 => 0xf000a0f0f0a0afffcfffcfffcfffc00000000ffffaaaaffffffffffffffaa0f0f5f5f0f0f0a0afff0ffa0fff0ffa0000000550000005500ff00aa00ff00aa
  | 1, 4 => 0xff00ff00000000ccccddddcccc8888ccccddddccccddcc00000000fff0ffa0f0f0a0f0f0f0a0f0f000f000f000f000f0f0f0f0f000f000f0f0f0f5f0f0f5f5
  | 1, 5 => 0xfff0faf0fff0faf0ffccffddccccccccffffffff00000005000f050f000f050f0f0f5f0a0f0f5f0aff00ff00ffffffaaff00fa00ff00fa00ffffffff00ff00ff
  | 1, 6 => 0x33003333333333ff0fff0f0f0f0f0ffffffffa0000000000000055ffffffff00ff55ff00ff55ff0f000f000f000f00ccccdcdcccccdcdcccccccddccccdddd
  | 1, 7 => 0xfff0fff0f0f0f5f000ff00ffffffaafffcccfdccfcccfdccffffaaaaff00aa00ffffffffffffaaaafff0ffa0f0f0a0a0f3f3f2f2f3f3f2f2f0f0a0a0ffffaaaa
  | 1, 8 => 0xff00aa00ff00fffffffffff0f0f5f5ccccddccccccccccfffffffffcfcfcfc0000555500005500f0f0a0a0f0f0f0f0fffcfffcccccccccffffffff00005500
  | 1, 9 => 0xf0f0f0f0f000f00fcfcfdfcfcfcfdfc0f0f0f0f0f0f5f5ffffcfffc0000000000ff00ffffffffff0000000000ff00ff0303030333333333ccccd8d8ccccd8d8
  | 1, 10 => 0xffccffccccccddcc0f0f0f5f0f0f0f5ffcfcfcfcccccccccfcccfcccfcccfcccccccdd88ccccdd88fffffffff0f0f0f0ffffaaffffffaaffff00ff00f000f000
  | 1, 11 => 0xffffffaaff00ff0000ff00aa00000000fffffffefffffffeccfcccfcccfcccfcffffffff0f0f0a0a0f0f0a0a000000000000555000005550ccccddccccccddcc
  | 1, 12 => 0xc0c0d0d0c0c0d0d00f0f5f5f0f0f5f5fffcceeccccccccccfccca888fccca8883333333303030303f0f3f0f3f0f3f0f3ffffaaaafffffffff0f0a0f0f0f0a0a0
  | 1, 13 => 0xf005f000f005ff0f0f0f000005050ff00ff00ff0fff0af0f0f0f0fffffafa0000010100000101ff00aa00ffffaaaaff0fff0a0f0f0a0a0000505000005050
  | 1, 14 => 0xff00ff00cc00dd00fcfcfcfcccfcccfcfcfcfdfdccccdddd0f0f0a0a0f0f0f0fff00ff00ffffffffffffabaaffffabaaffccffddffccffddcc00dd00cc00dd00
  | 1, 15 => 0x3303330333033303fcfcfdfdfcfcfcfc00005555fffffffffcfcfcfcfcfcfdfdf0f0f0f0fff0fff0fff0aaa0ff00aa00fcfcfcfcfcccfcccfff0aaa0f0f0a0a0
  | 2, 0 => 0x3300223333222200ff00aaffffaaaafcffa8aafcffa8aafcfca8a8cccc8888cccc8888fcfca8a8fff0faf0f0f0f0f033332323333323230000555500005050
  | 2, 1 => 0xffccaa88ffccaa88ff00ff00f000f50000000000fcfcfcfcfff0fff0fff0faf00303020233332222fcccfdddfcccfddd000000000f0f0f0fff0fff0fff00ff00
  | 2, 2 => 0xfffcffa8000000000303030203030302ffffff00ffff00000000050500000505f0f0f5f5f0f0a0a000ff00aaffffffaaff00aa00ffffaaffff00fe00ff00fe00
  | 2, 3 => 0xfcfca8fcfcfca8fcf3f0f3f0f3f0f3f00333022203330222fcfcfdfdccccccccffffffff00030003f0f0f0f000f000f0ffffffff000f000affccaa88fccca888
  | 2, 4 => 0xccfc88a8ccfc88a8f3f3f3f3f0f0f0f0ccccdddcccccdddcffffffff000f005ff0f0a0f5f0f0a0f500000000f0f0f0f0ffffafaaffffafaafff0faf0ff00aa00
  | 2, 5 => 0xccccccccccccccdd00000000fffffffaffffffffccccddddccccdddd0000000000f000f0f0f0f0f00000005500ff00fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f5
  | 2, 6 => 0xf555f000f555ffffcfaf8fcfcf8f8f0f0f5f5f0f0f5f0fffffffffff0fff0fff0fff0fcf0fcf03333223333332233cccccccdcccccccd0f0f0f0f0f0f0f0a
  | 2, 7 => 0x3030303030302020f0f0f0a0f0f0a0a3333222233333333fcfcfcfcccccdcdcffffaaaaffffffaafcccfcdcfcccfcdc00000000fffcfffc0f0f0e0e0f0f0e0e
  | 2, 8 => 0xffffaaaaf0f0a0a0fff0fef0fff0fef0cccccdcdccccddddff00ff55000000550003000300030003cccccdddcccccddd00ff55ff000055000033003303330333
  | 2, 9 => 0xfff0fff5f0f0f0f0f0f0a0a0f0f0f5f5ccccddddccccdcdcfcfcfca8fcfca8a8fcfffcfffcfffcff00fc00fc00fc00fcffffafafffffaaaaff00ff00fc00fc00
  | 2, 10 => 0x55fffffafaf0f0f0f00000055500000555fffcffecfffcffecffffffffff00aa0000000000fffffafafffffffffcccfcccffffaaaacccc8888
  | 2, 11 => 0xff00aa0000000000ffffffff00ff00aa0000000000000505fffffffffffffafaffffaaffffffaaaa0000000000ff55ff0300030003000300fffffffff0f0a0a0
  | 2, 12 => 0xffffaaaaffffaafffffffffffffffefeabaaabaaabaaabaaf000f000ff00ff00000000000f0f0a0affff0300ffff0300fffffffffffffffaffffffff0f000f00
  | 2, 13 => 0xff00fa00ff00fafffffafaff00fa00ffffffff00f000f0fffffffafff0fff0fffffffafffffafaf0ffa0aaf0ffa0aaffffaaafffffaaaf00ff00ff00ff00aa
  | 2, 14 => 0xf0ffa0fff0ffa0fffffffafa0000000000000000ff00aa00fffffafaffffaaaafffffaaafffffaaaffffaaff00000000fffcffa8fffcffa8ffffaaaa00ff00aa
  | 2, 15 => 0xfffcfefcfffcfefcffffaaaafff0aaa0f000f555f000f555f0fff0faf0fff0fafffffffffff0ffa0ffffaaaafffffafafffcfffcffccffccfffcaaa8fffcaaa8
  | 3, 0 => 0xff00ff05ff00ff05fffffffffc00fc00fffffffffffcfffc0000000000ff00aaffffffffff00ff55fffffffff000f000ff00ff00ff00ff55f0fff0ff00000000
  | 3, 1 => 0xffffffaafffffaaaffffffff00000505ffffaaaafcfca8a8f0fff0fff0f0f0f0fffffffffcfcececfffffffaffffffaafffcfffcff00ff000000000500000005
  | 3, 2 => 0xff00ff50ff00ff500000555500ff55fffffffffffcfca8a8fffffffffff0faf0ffffffffff00fa00fffffffffffffaaaffffffaafff0ffa00000550000000000
  | 3, 3 => 0xfffffefefcfcfcfcfffffffffff0aaa0ffffaafaffffaafafffffafafff0faf000000000000f000ffffffeaafffffeaafffffffaff00ff000303030300000000
  | 3, 4 => 0xf000f050f000f050fffffefeffffaaaafffffefeffffeeeeffffffff00005050fffffeeefffffeeeffffffeeffffeeee000005050000555500ff00ff00f000f0
  | 3, 5 => 0x55005555555555ffaaffaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x50203a184050483a1140d844201c40186c221a4050200419408840301740b0542210405050041340904420064050081e0e4050341002401808180b40500802094040080e06401814040440180802004
  | 4, 0, 1 => 0x186c5410405008521c40186c501040504822104138084c0640186c222540b0083a1140180802244018742223405020040740188822104108482210401808020c405020042040507c101840507822104
  | 4, 0, 2 => 0x4008080640186c00104050200433401808640e41884420234050205a1041802004014050bc241140503c201840b00822104170285a104050081e1a401828042c4018285218405020021841584420174
  | 4, 0, 3 => 0x18287811405048220e40509c0407401808643b401808023a4050e4100240186c3a114050d03a384018285a0e40507430094018dc040140f820040640186c223640509c3a184050d468074040083a064
  | 4, 0, 4 => 0x20020841d4018441c234010c8201c401808641a405020040b40186c221040180802414200d002134018085206401828043f40b0087c104050200404405020043d404008020640181404194050080e094
  | 4, 0, 5 => 0x1840862340b0088e104050200401401004181c4050b4201c42302004014018285a1a41a8d03a06405020044541886c2210408840880640504820434018c8201840103c200640b008220e4050204c184
  | 4, 0, 6 => 0x8840461c40184434234260083a064260080806401804941840192c04014010741206401004941c4050200e1840500868294138083a06405048221a40b008204340b0082249401808644840180418184
  | 4, 0, 7 => 0x18a020234050d4680140180802524018444a23401808a23240509c4c184040084c06428020040140186c220e40513c1002420020040140513824104050485410405020044d40b044201840b008221a4
  | 4, 0, 8 => 0xb008225a4018b4200642c820040140186c2043401808b055404074300640509c0445405008ae11401958545542a06c221040b0085410401808a6114018a8202340513004044
  | 5, 0, 0 => 0x5058041108280c043e080194145c0119438a030507c9c18501828221011a80c14020819140663010440ca03051582043501988541030a80c040c300194141108060bea2e050082210501844205e032974145c1a0754060a1780894a0305008225b5
  | 5, 0, 1 => 0x500854450e280ce270080194066f010400ca03050dc041d501828961037280cda11080194060a1b80808a6c01044c06b501828041d35280c1456089554060a1b9a420a0a34044206750507426180e2828221033071414350107438a031810850105
  | 5, 0, 2 => 0x5008f4113ca828041124071406020e91c0ca03179e0041153b008ea0704a80c422a08061406020e9d00ca0301040ee065019d878113aa80014080109900602021d00ca03051cc221850502020430c28280401390714060a0400802a0a0400818105
  | 5, 0, 3 => 0x1829080208a80c140221a0d40602411540ca03051380407501808208103280c0480080194047f0801838a03050d43a18536084041108280c0404218194060a010747ca0a17844301c501828fc020ea80c807d0e8454060a3e04430a033d80822065
  | 5, 0, 4 => 0x1808080c15282810020ea314148f0823838a0a1a044208d5019703a8c0329b11602088414060a0107474a0301074188a5018083a8903280c041d08a2140602438400ca03050a88a1850500822860e28000602190410ba0a0884088a03010410a065
  | 5, 0, 5 => 0x18092e1003280c14024b00152a020e84528a40210a0201c505008541046a80c0426060194060a1684126a0a010a0208d5019fc201803280c1402490414145c0100438a5405008001050182922280c280c1411240614e2110801838a030504120185
  | 5, 0, 6 => 0x18289e0208a80c80020084544202088413aa0a04008021150182822860c280cac2a080194069a010740ca0a2e020042654e254fa110828280413038714060a0104136a0a04008204a50182934420ea900842a08071406420884132a030084430985
  | 5, 0, 7 => 0x2a008221003280c00100c019406020e9c00ca0305170021850115486060e280c14023f9554a80a2104420a034f2302206505008680109a828ac11080714140215040bea40041082210501900844d08a80c040408a294000a04074308030507518935
  | 5, 0, 8 => 0x18828044d08a8c40411082514060208a940ca0a010a820a450182826070c280c14350101d40602518400ca03010303206501a10f00208a80c6005510414060a0ea8430a020e8300c1c52a02804111b280c04a0082214060a010413ea02020300c1c5
  | 5, 0, 9 => 0x1882850100c2ab414020884140655218600ca6c01040866b501828041d56280c1402082ad406aa088400ca0301030aa0650507c10020ea80c145c548755500a0810d4ea0a040083a0650502004420ea80c1471089554060208a980ca03201e022105
  | 5, 0, 10 => 0x1828040c30290014340e84d404040881838a54050083a11501918042a2428c48411082654061d060600ca0208ac40c1c53b048207521a8c4142a08061406210104560a03311fc2061501810181803280c14af01075406ae010440ca00018285a104
  | 5, 0, 11 => 0x1a8d0221003280c04112481956a0a2e0083aa6c01044aa6b501828043e0829006202008454060a0107482a03010443206505170101d0c28082210032d14061b2104420a032004086b3501988ac1108280c22360c0194000301004188030512c20b25
  | 5, 0, 12 => 0x5da54043d08a80c14aa0e8454060a3780820a03050085448501808221044280c14020e8e14060a5d04030a03050097219500028100203a2d414110806145c0a5104126a03050083ab85018083a9303280c140221add4060a010d886a035b00820065
  | 5, 0, 13 => 0x18c0b80200a80c80110808d4ec2d081d438a02610400c1c501808024303280c14c108861580033104420a035f958200650504420be0e280c04bd0601940604088600ca03050bc541850182804043a280c22b10c01940640579083aa035e00822555
  | 5, 0, 14 => 0x2824110821b00470081ad4060208b140cac4011e8220652e021441003280c145c168414060a01208aaa03011549406501828041040aa54041108251414023f84038a0301044aac3501828041158280c14020210d42c020884128a030517004865
  | 5, 0, 15 => 0x1874308e03280c0411648194060208b200ca03011c0200650184420c7032829541021871404113281838a31010408606501808180703280c04bd088194149a138084ca40189f4221052e8d03a11032b18047408019400030100494803388a820065
  | 5, 1, 0 => 0x69100841308280da21021a61462020884110a032e3402006501828041d67a80c80420e90d4060a0109818a0a0428820935018099c7f03280c041066819414cc0100422a10218600c1c505170100203a8280400080714040c0801838a0a0884196ca5
  | 5, 1, 1 => 0x3b020ea070c2828b808013514ec021a0a4eaa026a8440c1c50895430060e280c8042438414149a0109838a03051585410501809a80c03280c1414010454066f3c00820a3101044aa065018280a0213280c041d390194060208b4c0ca270104420065
  | 5, 1, 2 => 0x5008080c0e2aed2a02060414a80a0104420a030500020185018302018032828045521871406d72b0440ca0317808860652004420b30e29181408010754060a0835830abb4a91c201855d80c042a2aa80cc41d08985414080107402a0a0104420175
  | 5, 1, 3 => 0x180822556ca80c5e0208a214060a0125822a0a040a82018505014041d0e280822100481949802060400ca0a010446c1c50180802114ca80c1402060654141d2186038a03051380433501829a01049a80c04d821819414020e83038abb4a84086185
  | 5, 1, 4 => 0x18295e0200a80006110808d014340810d94a036e8080211501970040403280c04116e019406d5088600ca6c08840306b50188404112aa80c149a130615b60a01041b4a032e1a4200650182804b903a80c80020084d4144e0404030a030500822a55
  | 5, 1, 5 => 0x100422060e280c9c020e8194060a2a90c30ad2011d0200650182954110828002c02088410ba34060400ca03050081855520254fa11082b7c6811080195500a08841bca02081280c1c517028b8a208280c041d1401940602020a80ca031087422185
  | 5, 1, 6 => 0x18280a1d0c280c14020eb894060a088616ea03050446c1850500808110e280c141d0606140411080191aabb0b008221052a100841108280c140406061414021e84438ae155044209d501829c0100c280c040108955404261501838a0a21044208d5
  | 5, 1, 7 => 0x1b940411032aed2a02081294061f270080ca0308128300650104420062fa80c8002720454060a0107526a030500822495052a8681108282804117187152a020884110a4c010442006501808361108280c140208865406402109822a030506c22105
  | 5, 1, 8 => 0x182822b10c280c149a011154067d0884132a0a01044161c501988221061aaed2a0200845406407504420a03050f42218501898541803280cc40c0818540601088600ca03053a404105050083a4a0e280c040c2aba1406020239c0ca032010820e65
  | 5, 1, 9 => 0x40082043032aa014020e84d406560e8440cad108841301c501828041d7629008411082d1414260886038a0a51840301c5201083a110e2828041d08a35406402111c20a030100422eb50182804bd06280c1404088614041d0981838a0a2704c20185
  | 5, 1, 10 => 0x1884041103a8c422100c0194060a0e92830a0a08398301c501bc8041d08a80c140200a254000a138084c80a01074225f501bc422f003280c14020ebbd406020ebb80ca03053b422105010a8aa060e280c14022a9294060a258083aa03011cc22065
  | 5, 1, 11 => 0x1828040c03aaa014f308841404116c01838a0301074a40650511c20180e2b1814023a0414061d098600ca030507c2218501844206603280cc4110818541002089540ca031a8083a0650190084112aa8bc0411030714060a0882c30a03050d4841d5
  | 5, 1, 12 => 0x1828041169abcc22100319d406212e0083aa030104120065018c00a020ea80c54550c0194d80215040d6a03050099c7f554028541053a828040c0807140602151140ca03050140407501828221063a829820808861406780104086a030530820185
  | 5, 1, 13 => 0x188283a110c282822550c0714060a7b04430a03178443006501900541059a80c04f5088194060a0135018a6c010442088501900501059a8280411228714ec4e09040eaa0301244500650180822480328c41402089554067801044aaa0301041e8065
  | 5, 1, 14 => 0x182804fc08a90062420810d4060a010a96ea030500854365050083afb0e280c1411328614064e010400ca0a2e0203a8c501829f4020ea80c22d80c0194060a010a06ca03053e4221850500820240e280c14f808061406f7089540ca030501404d45
  | 5, 1, 15 => 0x17028041021a80c145c010f54065c010040ca5d178d0220650182822450c2aed2a02081914144c0103020a032b0302006501a3c208e032aec22100c3f54060a0136086a4601004221c500020041d0320081810740714060a0604030a03010450c065
  | 5, 2, 0 => 0x517004260e2828da11082754060a4884430a0a01040941c501808260703280c1402020a945c0a0107526a6c2b044206b50182820240c280c040c08401406020e9fc0ca0305045fe18501828b80202280c147c51861406020ea840ca03013f822065
  | 5, 2, 1 => 0x188085010032884621108061406710e8440ca0a0e9c8301c501828101d0c280c140200a4d40656088400cae108840309d501828e6470c280c04ce08819406460084430a0a01044208d501830201874280c80420881d40640548a820a5d050d018105
  | 5, 2, 2 => 0x1808c04303280cc4116c1854a8420884132a11080620c1c50500822102fa80e0a1d088614060a8204430a0a01046061c501971445503280c141f2e009414aa1504038a038100820065188085410032b6c1402082254060208c040ca0305170040b5
  | 5, 2, 3 => 0x2802810020ea82822070c0714060a840083aa0305008230753c00822100e2a54043e08251406402107454a030500808e7501828b8260c29001408010754b808010740ca03201083a28501900b8420ea8a82018030714060a0812830a310500822075
  | 5, 2, 4 => 0x1afc041003280c050a08819406024004110a03051583a11501900361108280d7402080194060208ac110a0a098403109501988040108aad40411080194060a0104c32a0a0104420a453b008ae113aa82022100c01948042088411aa03688a820985
  | 5, 2, 5 => 0x2e828680108a828b81d0c071576951504030a03053c422f0501828040c24280d820208819414080107526a03270bc040650500854550e29741434081295a402099540ca0a08b70301c501828041185a80c5e0215019414d40886038a3105170041d5
  | 5, 2, 6 => 0x1828021847280e1c0c08019414020e9ca1aa0302808181050182822103328281002089554060a012e422a0a01074266751882822100c280cf011080614141d1506038a0305430041d50180854d8032b006811080194ba0a0904420a030104506065
  | 5, 2, 7 => 0x10a5422100c280c047030019414023901c38a0305020040750182804013928289c3408329406400100486a0a1a0a820ca501828b80222a80c145c88075414080e84430a0a01045b01c501828041d2929740678088414070f01044aaa032104086995
  | 5, 2, 8 => 0x10f820060e280c14027a845414f3088411aa6c019c422105018280411242974f03408841414020819038abb0104420175018282210892828681d098614060a1515430a033883020065050d404340ea80c15110884140611082f80ca000104420174
  | 5, 2, 9 => 0x1828241108282a2e02008454da110801838a03180080211517028b8020ea80c040108a614b8a20801838a038704420065361c4221035a80c140208c5962a1208840eaa03010c82114501918b80200a80c14f708955406023f8400ca030144c20065
  | 5, 2, 10 => 0x5da54043e08280c807d23841406402124450a0301004181158c828041108280c0a0208129404113001838a0301041ac0655d82810020ea80c14103206140671088400ca0305158181051702822100c280dae02088194060a8c00822a0005020041d4
  | 5, 2, 11 => 0x19002210832800061b088410041d2181838a03050083a7f52e82974020828282434088414060a2700802a030518c044350528820930e2828042a038714060a010006ca0a4f331181158d828041d08a828b802038714060a0ec6830a030100020065
  | 5, 2, 12 => 0x5020041103a80d340213019414271504030a000507c10024230a820180e29d81a08011d5550110829c0ca03052688426527020041003280c140208c7541002150400ca03050087c49501900fa1021a80c804215041406028e0300ca0301155cc065
  | 5, 2, 13 => 0x1828b8a22aa80c041d060194060a1501c30a033c0085410501808080c03280c145c0386140602062c40ca0a010d02607501808204344280c22600c0194060a0133822a0a01134221c50517004d40e280c04472a8194060a014780ea5905020041d5
  | 5, 2, 14 => 0x182a40020ea80c1402088cd4144e0806038a0301470220652104420990e28280401098714060a8f84430ad2098403006501814041d03280c04115b81940602088d80ca0a14040301c54a8088e104a280c3a430c0194064e3c00820a03050083a005
  | 5, 2, 15 => 0x1828050a08a80c801d08acd414027d84244a03010f4220653b0203a750c280e4202081294ec120e844eaa5001004221c50502022100c29b0041d089ad4060a2684430a0301030545552000802110e2aa0141d08a9d52a020810d28a950104492945
  | 5, 3, 0 => 0x1828041d94a80c047f6c0194141f2e02004ad2050082655501858041108280c0404088194060a014a020a40189085410527008261003280c14af010994060a08c9c30a030500a4c075018082325032c9014021504148031210a020a030500a46105
  | 5, 3, 1 => 0x3b07c10750c280c04702a819406500084430a03050083ab95019e0ac1108280c150e060414061b0884132a03200042218505009c8110e2829981d088614060a010a9b0a0305008228350109822060e28286811084a94060a0084c30a03050d404015
  | 5, 3, 2 => 0x52bc041d0e280c3e02088194a811080600ca0a01044212e50180802118a2cb4041196019406020882c0caaa088400c1c501030aa060e280c041095819406020e9280ca5d458442006501041cc060e2ad480420884145c0a010a820a030101094065
  | 5, 3, 3 => 0x1828041198a80c041d47019414021f04038a540500820435201f422100e280c80055104158208010440ca03013082006501898221803280d46100c0194060a0104260a0305009f83e50111c20060e282822102f0714060a3883020a0305008232f5
  | 5, 3, 4 => 0x104420880e280c042a300194060a998083aa03013541806501830aa180329b0040c081ad40610730600ca000502004014018082332032829d4110819d4ba110832c0ca0a01075701c5050d410020ea828e4100c4894060a7204430a02089240c1c5
  | 5, 3, 5 => 0x18287c100c280c14aa0810d40602089940ca1d088600c1c50103054100e280c146308861406027c8440ca0001828042940191c201803280df002080194ec08011d40ea0310a0020185052a83a110e28c4041d088194060a5787430ad20502020185
  | 5, 3, 6 => 0x19180a020ea80c14022490d40602089140ca34088400cca501828051c06280c14022ab994060a2e0089aa0301074020c505330041103a80c140223925576950104492a0301010020c501b443a114c280d7802060414060a0100020a030507546185
  | 5, 3, 7 => 0x5020041d03a80c80340084540602080900ca03050403077501828041d9c29d82411081d54149a138083aa03050083b3750182804472aaaed2a0208955406020604186a03054d80411536008221035a80c22100c221406029a8400cb3405020041d5
  | 5, 3, 8 => 0x19008400082828b808010054060a0103162a03210a8209952e8d02043032808e01003071406421404132a032010820d650182822600c280c04910881940602008300ca03050748e1855da543a110c2828b8a20817d4145c0ea3038a03060a820185
  | 5, 3, 9 => 0x2e8d0221044280c144f27009406502e00802a0305014041d54e2f068110828001402078410060a010446ca03011cc8e0650182820810c280c040400845406400100450a0305200201854a84420184a29d804293a8714060a0107418a032017004015
  | 5, 3, 10 => 0x1918043208280c0504088194060a0ea2430a03014f0220650b254041108280822107ea5167602088413aa030521c201850180a741103282934020e871406d13104420a0a01074233952e8d02255032828681d08b294041d3901838a03040083a065
  | 5, 3, 11 => 0x360c4041108280c0404063a1418100c01838abb1884420185010440e060e280cc410219854000a088408880a4f230221c5019c020180328c41402000414060a0107448a032e0084c06518808181003280d78020812940602081280ca03052bc04075
  | 5, 3, 12 => 0x188404109f2809a811030714060a010c820a0331044aa6154e0c4841108280014351a07505c7616840eaa03052683a1850104c200684a80c42025004140640210446ca03050080811501808233d03280cec293a8614060a2e009c8a030500823255
  | 5, 3, 13 => 0x500818550e28c40411080194041d1501838a03201f45010501828c60215280c5e02060194042a0845038a030103020d95018280404252970041d03071406022410c0ca0305008e05553600c042a2aa80c140208cfd4060a0109926a401884420b35
  | 5, 3, 14 => 0x500822490e282804110c8714a80a3104420a080107422065108d0221065280c040c6c0194620a010446ca0310840861852a02822100c2aed2a020881d406403e8a820a03010102606501884040c082cb4140208cb140611038600ca0a55044201c5
  | 5, 3, 15 => 0x5020041d0c282954110819d4065c0e8600ca030500940105019380455032828041d498714064e0104110a021a0742606501808545503280c044215155406116e0600ca03010a82088501b50221803280c04282a8194ec2f09044eaa7607840ea185
  | 5, 4, 0 => 0x3638404110829741408010754060a010427ca033c0083a115018282210a0a901d411080714060a0135418a0305030aa1850187454180328295411082354060a0104680a0305041cc185018a820188a280c1402133bd576952e0083aa030500823325
  | 5, 4, 1 => 0x18283a1849ab481520010414060a4d0080ea4021040861c5018296c100c2b1014080107540671089800ca0a01040868d50182822490c280cf01108185414020ebb038a76040b4207550500802430e280c14110c861414110806168a95010a820945
  | 5, 4, 2 => 0x1828042d08280c1402080914c4110818438a40189083a1150500820432facec841108071414100c4ac38a03108080211501828053508280c140208d09406210104094a0a1a04420ca5018082064032800142701075006560810c0ca2e0104420065
  | 5, 4, 3 => 0x1900840c08280c6e020e8194060a0280802a27010a820065018dc0404032828221063871414c20806038a0305004861850182a881108280c148c08d0d4060a0100418a03010a8aa615018c1522a08280c14020ebed40656089540ca031b9a420065
  | 5, 4, 4 => 0x2a028042808280c221059a654060aa30083aa032e0080e06501809fc700329741434089554060a01074c8a2e050083a11562028f4110c280014020e8250a80a1a04420a0a0904420ca5018280411a2a820040c080194141d0c23838aa80507426185
  | 5, 4, 5 => 0x3610068110828c4140206041406780103020a030110d06065010a820060e280c804208091406420004132a02140400c1c51802810020ea88422100c0714a80a010a820a7604008ea3350180a0a1d08a80d441049819406402135422a03010a80e065
  | 5, 4, 6 => 0x509c22100c280c145ca40754060a0833430a080104420065018089a1103280c042a244514065c013500ca0a06040301c501d1c040c08280c1411648614060a3804030a03420082206501900849108a82822650c07149c020801838a310504086185
  | 5, 4, 7 => 0x202f0681108280c50100c019414d50886038a0305008024a50182a9611a5280e92020812940650028083aa03012482006501829542a0828c4140208091414020904420a761a8d0ea075019000a020ea80c140203a4d4060a0e9c830a0a04014041d5
  | 5, 4, 8 => 0x1900842615280c14026a24d406402100422a0a2e0083a0950190822364ca80cf002088414060a1790c30acc010742206501828b8020ca80c142f010314064e080600ca0320108204a501808021303280c14022410d40646010a8aaa031504030065
  | 5, 4, 9 => 0x3b074ea1804a80de4020881d4060a010a0aaa031080a9811501808fe5503280c149ea40454ac110801838a03050083b1e5200d022104ea82822100c0254142f1a04594a030500818d8501828042a24a80c80021e8454060a010a832a030500808135
  | 5, 4, 10 => 0x9202804110828286811080e14ba0a1a0440ea0a08128301c5018283a280c280c145c0e8614620a0100422a5d270d020065018289c022aa80ce210218194ba34150400ca03028082255501828054e08280c0411a681945c0a0810c30a3105008204a5
  | 5, 4, 11 => 0x690200410032828b8020e97d5880a2e008f4a030501c308e5019c422550329d8681d3a8e1406402107426a0320008220b505044201846a808e4100348940602720440ca03a7808200650509854180e282802110c0714060a2707430a032107422995
  | 5, 4, 12 => 0xea002089554060a011c80ea03578083a065
  | 6, 0, 0 => 0x4e2ed2a02088418060a015203a1160517022100c0718060a2e0083a06601828b80221075806020e830220660502004110824d800030500820645a880c14026a0458d80331008221063b04c20750c425806020203022066360280411082518002e05008221050182804d4088198620a2e00822106
  | 6, 0, 1 => 0x3b1703a750c0718060a55008221063b020041d3aa4d814020884c206760517010020e8458141115040301c63b045b8750c07180634088400c61601828041d150198140208840395260182a1802088418060a011083a2a63b35022750c07197603050082064601828042a0845193803050088e106
  | 6, 0, 2 => 0x284e02150414ec020e9c8eb0d600118042a080716a6030500854106018283a01088618060a011482210618828041108265806020810c0c1c63b0083a133a99d95003088403006601044200674071938030500820436019181402089558060a5e044201860000cb8a2080194ba760904420756
  | 6, 0, 3 => 0x18082255030718145c0104039226050d02213080618060a2e0bc041160500822104e99d81435010d0221065400c14020810d8ec080e844ea186019880411080198066201108221060182820430c29d806df050083a1162e80c144208841806460507422186018085410031858060aaa0084c116
  | 6, 0, 4 => 0xc041d218194ba0a5e0d0221060000c14a20824d4ba0a1a044200660000c14021501d4ec340e84cea1860000c145c0101d4ec35010d03a7560182804110855580602088400d0063b008e475038718067604008ea076050082210308718000301044c00653b13868103ab298060a08840309d6
  | 6, 0, 5 => 0x1828043e082519760a010a8201c601d2414020810d95003050742218617028b8020884180003230a8201859a00c1402088418000a27008201c501828054b0e8458bb5805008221060182804110855d800d20104c20065018442018033a18000a010a0201c52e808681108019807560104420066
  | 6, 0, 6 => 0x5d828100208841806021a030200663600c0411081ad8060a310083a116019000410218198060206288200660190004420810d8060a0107423596171d8b8020e9d58000a04008221055400c14110829d8064005108204365d80c22100c26180003050089a1150000c145c0135140602060400c6b6
  | 6, 0, 7 => 0x1d6c14020884180640051386810601828c4110818580003050a0201850182804112aba19e602088400c1c6019001434150418060a08c68201860190014341404185c7608840ea186018295e020810d8145c040094410601900145c5104180076040083a755019d82411081d58060a01044215a6
  | 6, 0, 8 => 0x5d80c142a08061ab80305008221063b279988c089d58000a660083a1158d9d8041d089d58ec5c011d40e1c6019d83b1a3a8618000305138201852e82804340e8458000321044209950000c14020084d40662010442061610828041108071804110810c0c1c601828047f088418064001044aa066
  | 6, 0, 9 => 0x5d9b0140208841806460500822076018c00411080198060a01074308e6018091e11080198b20a04008221060000c8002008454060208841300666900c1413080619a403050d4041063b0486811081d580646010a8200663b2882075498718064601108541063600c140215041814020884038ca6
  | 6, 0, 10 => 0x2e82804102187180650050083a43605170042a080719a440050082610601828047d238418069501074220665da54047d088418ec5c01350ea1c60182804110857580640050083a436019d8051e3a81d8ec0801044ea07601828b8a20824d800760f820047550000ca00200845414020810c301c6
  | 6, 0, 11 => 0x6900c041d08819ac003050082210601900155f088418060a0104421066019001402438418060a010a0200666300c040c080198060a011085010600174144e1a0414062105044201860184420430c0198060a01000221063b00868133a81d806020604420066001741434150416bc030504420186
  | 6, 0, 12 => 0xb080c1402088418ba031080822106000280472084894000305009c81150182a4002088418064605170041d6018289c02080198060a0884030ca64e028041108071806d1050a820186018297802150418060a2e0083a016018140411080198060a011f420436019d8b87503861800030109822065
  | 6, 0, 13 => 0x18082210598198000301030aa065541d83a113aa9d8060206040940660000c0410730195500a01044201c6018c014020e8458067601044ea33601828041d478458ba0305009f21165d90062020884181411080614e1c60182804112acb18ec4e081d4301c601828041d08a618060a0103020186
  | 6, 0, 14 => 0x18c4041108019800030111c200650000c4202400414ba21050d0221060182804112a90d8ba0305040861860000c14af010754d8030515822106003481408010414060a31008181063b02022103a8618ba03050081810601828b82a0806180762010742275601828042a08275806df0500822106
  | 6, 0, 15 => 0xc807d08841576030111c200664e00c1411080618ec027d840eb22601828041d060458060a014a4221060104420060e19d8ba0a1a04420ca6000083a11030714060a01044216360182804d508861800030518c041155d8280411082758060a01010181160510822100e19d8060a55044201c6
  | 6, 1, 0 => 0x5d80c14021f0418ba0305009aa116b300c14020e845806760107652756018293c020084597603201f4221066f8280434088418ec1f2e02004756019d80411b281d8060a028083a1160500823640807180003050087c105018442018030718067601498ea076018083a8c0881998c030104420066
  | 6, 1, 1 => 0x1828056a088418060a2b044200665d80c145c5104188002088400c1c62000884110807180769050082210601808fe10031858800a21044201c60104420060e2518a84005008221062e9181434088418060a0104086cf63b3303a113a8619760301040860660182822100c5a1807670500822106
  | 6, 1, 2 => 0x1a54040c080198000301030541050000c1402081dd5760301044aa066052bc0411080718060a31008221060182822100c37980640050084c11601828041d08acd8076b108082210601808ac11080198060a010a820616018082210590198060208840940660000c04110822140003051b422105
  | 6, 1, 3 => 0x180822104701997603050083a4762000822100e2758060a01040941860000c147b010454d80301074220663600d2a0208841814020e844386765d80d2a110806180715081d486186018095211080198000305008226050182804112a871800bb4a8083a1150000c3a110c0195385d050d022106
  | 6, 1, 4 => 0x5da540411082518140208ae0201c669028b808010418060a0884030e86018293c020e84d8143504008221060182804102199d8060a0109854186018280401088618076c05008221068a8d022103ab29800950104420945019001402083998060a0e844301c66900c040c08019806020207422066
  | 6, 1, 5 => 0x1db81402088418ec35040083a7560182820430c2618ba03050084c2a62e80c140200845976d2050082610601900140223841976404a808221063b1c820750c489ada0305044201860190022100c01997603050083a436018bc0434088198060a0111c209462e80c1402081299be310500822106
  | 6, 1, 6 => 0x5d80c1402438418a00a01074221c60182ae002088418064031044200662e80c8042088418060a0104086946018280411085bd80003050083a895018295e11080618060a0104492946018291e10218618800a0104420b4601828040c081ad8060a1a04420ca620028041d08871980030104420066
  | 6, 1, 7 => 0x18280a02510418060a01040946e66200c14020084580003011c020065691d810103a861806e10104420066018841402150418060a1a0408618601a540411080198060221074220660182804340604180676998083a756018082210034518065c010408606601828040c5104180003051703a8c5
  | 6, 1, 8 => 0x1cec1402088418060aa38442018601dc814110806192a02088400c6b6188280411080618060ab88083a11601918140208921800033b0085275501828042a0832980002060400c1c5002ec6202088414060a08a8c2018601dac1402088418060a012a43a11605008fa1108071806210513804106
  | 6, 1, 9 => 0x5400c1411082618064005074221864e00c143408841a680a0400822106019180a02088418ba3105008221063b33004113a81d8000305268041d54a80868110801980602088a8aa06601828041d09861aa60301044200660190822100318580640050082255601dcc0411080198065c01044aa066
  | 6, 1, 10 => 0x1828041d08c5193803050085010601828224708061ae80a01044201c60104420060e489a6876040083a7560190014110829d8149a13808221062e82822100c07180630050082210601940141d088618060a010442137601828041021a4d8ba03050083a1365d80c041108265806460513804106
  | 6, 1, 11 => 0x1829e611080618ec5c0ea30ea1c63b020041d3a81d80602150400c1c6018293442150418000310808204350015014020884158803050083a136019d820750c1dd800030604030065053cc04110819d9380305008541060000c041103819414020810d641c605008204325071800030527918115
  | 6, 1, 12 => 0x180822557381980472088400c1c601820041108019aa603050083a1165400c1402150418060a1504030a76018280a020884197602088400c1c62e80c147d0884198c030500818106018280411038718d803010302006601828040c088418060a011fc2006601a68042a080198ec5c51040ea5f6
  | 6, 1, 13 => 0xcb8020e8194060a010d0021163b0083a113ace58ec340e844eaca6018c08042088418060a08841121860182896020810d8060a010d0204a6200c414020810d800030135022065001d8040f081d54149a01044201c601b440411082658ba03050bc04116018083a110318597603050084c116
  | 6, 1, 14 => 0x1808181308019976030500820e668a84420750c071806401a04420066019d83a75448618067101044200660000c14aa088414060a0810d64186018282043250618060a01044202460000c14020615540003010745406501828e211080198060a01030204a601dd014110806180003010a821145
  | 6, 1, 15 => 0x19000428080198140208840388d6019001442150418064001108501066300c140208841800030500822195000280411082d14d8030104420066019001442140418007608840ea4453b27918113a871976030884030066540292a1108061a5a0301044aa06601808840c080198060a2e0083a1c6
  | 6, 2, 0 => 0xac00c142a080618064005008220760000c14020ea4d576030500822496360082210031ad8141108061301c601dd81411080618000a1a8d0221050500822100e5d58603105008221060182934110806180003050082249501900042a080198064001108541065d828041d0887180411083f40c1c6
  | 6, 2, 1 => 0x17468110801940411150400c1c6050d022100c0718060abc0083a1160500822100e17d8060268044200660504544100c0718d8021a044200662e00822100307180650050082207601828057715041800761a8d03a7550500822100e25180678010d022106018295e02150418148f08840301c6
  | 6, 2, 2 => 0x18292a102186180721050082210601b4422100c019806bc0104420066019006242088418060a0107418066018292a02060418060aa3970041060180884110801997603050082255601828040c084518060a01010180660190014340e8458060a01154860665a91814020884180602061a420066
  | 6, 2, 3 => 0xc80420810d5a40305008181060182804040e84580640050083a2860527998020e845a6803051714410601900145c010758140215040301c601918041d088198d803050083a1162a0280411082659760305074221860002804c208071400030500802435018083a01088198064005009a8116
  | 6, 2, 4 => 0x18082210032758ba0a010a8201c60194014020e8a9800c405008f411500028b808510414140208841261c60180822100330d8060a088403094601808181003185804340884c200666900c1405010418065005170041d6018280410252c9806d105008204360190014020e8a99a4030504086186
  | 6, 2, 5 => 0x18082269080198ec0801074ea1860000cc411081854060a011f4541063b0083a75498718145c01074221c66000c1402088418061115040300660182af2026a8458060a01044212a61700c140208841976952e00822106050200411080618064005044201860197022100c0198800a01044208d6
  | 6, 2, 6 => 0x6d80c1402088418060a2e0083a9360000c140238041406d105074221860182978020e8458000a01044ca1c5000c414020810d4060ab880802116018280411084518060a01010220662e8281002088418060a0104562066019001462088418067601044eb406000840411080714005d050d03a115
  | 6, 2, 7 => 0x2e9001434088418060a088403093601828b80208955af603050085410601b4414110829d8000a0810c301c59a348140209841af40a01044201c600028040c0807140611080600c99605009d811080718000305074308e5018283e020e8458063701030200662e9d810020e9d5800030500822c95
  | 6, 2, 8 => 0x19004234088418060a2e0742218601828041d08a758060a0104086996019d96c103a86198876040083a75601c540411082218060a01044545565d80c14020833580003050083a725000284e02088414060208df4200660000c145c680416a60305008221062e80c142a080618060a015f022106
  | 6, 2, 9 => 0x182804fb088418000327008200653b040ea18958718060abf8083a1160000c042a080194060a4a808021160000c04110841940003010a0200650000c4211080614000a01354221c53b0d022103ab298140275044201c66d80c1402081298060a4a808204a6019d83a750c24d8060abf00822106
  | 6, 2, 10 => 0x50442018470719500a0884c20186018dc041108019ab8d20500826106019d8042d081d59a4030104c200666900c1402008458000305030201850182a10020810d8060ac0044201865d80c042a080198ec02081d4865f60000c142f0110d40602089800c6b6019012a42088419a40305008204a6
  | 6, 2, 11 => 0x541d83a133a861aa60320108221065d8280411080718000a010442009501918040c080199a40320108221063600c1402060418800a79844201c6200c41411080618067646044eb436050082043030718060ac080822106052a822100e2758140221040861c65d80c14020881d8067601075f6756
  | 6, 2, 12 => 0x621d8f4113a86180640230085410605008221033c898064005044209860000c14d5088614007601074ea095018082210033658005d108d0221055d80dbe020884197776050082210601828041d089858ec1208840eaca60182804112ab9d8060a01044206460517004a2080718ec1d3a8611c1c6
  | 6, 2, 13 => 0x7082822100c0718060a010a8206760525422100c07180602088400cca60037c1434088415760a4a8088e106000280410250714060a2104420ca60500820430e2758600a04008221065d80c14026a0458062101044200660182822100c48981402089540c1c605008da110807185c760107422756
  | 6, 2, 14 => 0x1008411080715760a4a808204360182820430c019806400500922286018288410218618000a01044208d501828040c080198060a01108181065d80c14020e8a98060a0103026106000280426150714000a01004221c5019001434088418000305138041d501828e202088419760305170041d6
  | 6, 2, 15 => 0x50200a0208841806465e0082210601828042a082518064601044200660000cac11080194d803050082210601a2c0411080198060a478a820186018293c020e90d9a20a01044201c6019d82275648619a40a08840301c69680c140208955806020810c300660182854100c2618ec11329d4301c6
  | 6, 3, 0 => 0x1828b8020881d8060a0135422066019d83a723a8618060a01109aa1160182822550c0198d80a01044206b601828682a08061806762e5203a75601900144e010418066201040860662e80c04102181980640050085410601970042a080198064002808221062e80c14420810d8060a3904420186
  | 6, 3, 1 => 0x3b35422750c07180676a5844eb4a636028043408841938035e008221060000c14e5010454ec0209044207560188414020e8459380301044200660000c141f270094000305040941854e00c1442088418ba0305171441060180822550c01980676011d40e9365d80cc402088418000a01044205f5
  | 6, 3, 2 => 0x182978020884180611080614e0665d97414340884180602088419606600028041d09871706030104420066018081810033a18066201044aa0662e80c04112a8198060a0107422ca605170041108025b0403050442018601828040c348418000305098541850000c140108861406400504420b36
  | 6, 3, 3 => 0x18280411086118140208841321c60180822d8031858ec2f1a044eaca65d80c8002238418060a010440e19669028041308061814020e8440e1c60182822100c3f58060a010a82093601828041d21861a68030500820436019d804d43aa4d8ec5c01074ea0965400c04110801980676179d486186
  | 6, 3, 4 => 0xc424e01041576032000820436200c4143408841814bc010d0221065d80c1402398458bad20500826106019d93d48089d58060a0104420c360000c4202150414060a01030206162e80c14020e90d80676010763c756c300c14020e8458ec11081d4300960002810020810d70a03050083a116
  | 6, 3, 5 => 0x18280442008458000a17808221c5018289c11080618060a0e9e82218601828041108621ab803050088e1064e00c14020e845ab8bb4a80822106000c414110806145c76081d486186018280411085498060a0104094066018282228080618060a01108204a60182b0e02088418060a2e04420186
  | 6, 3, 6 => 0xa98292a0208841806402104420066200c41402140418ec3408840ea386019008411098418ba761a044ea0760000c141d09861406762e074ea1866200c14020e90d80003050d4041d5018283a110c5298060a0109854066018280401088198ba03050090e106018083a11030718060a011084c2a6
  | 6, 3, 7 => 0x18082043031ad9760323008541060182822100c265806763a81c308e60000c1402151154060a010a820ef6018286e020604180640052a4221065400c14020e8458145c01044205f6050086811082758060a0e8440e186018283a110c29dab8030500820436200c41402150418067627074ea186
  | 6, 3, 8 => 0x1828c41108265806021a0408606600029e6110819d48c0a01040861c6018280411be841806300517144106c580c1402130a98ba0a2e0d02210601e2814020884180602061d0200663b170041d3a97d988762e008f47560182b12020e84597603010442098601abc041108019aa6d20500822106
  | 6, 3, 9 => 0x52a8041108071806020604086066018082255031ad80003011fc20065188280411080198067801044200665a9001402088418620a01108221063b04420750c17d85c7601044207560000c142f088614ba762e0d03a7560182b181108061800030500822485019d804723a81d80640050bc68116
  | 6, 3, 10 => 0x5d80c1402140418000305138041050517010020810d806021a044208860180822a22a81981411080600c1c60510822100c0719a40a2e008201c63b17004653a8718141109840301c6b000c14020810d8060a0107426066050d40411080718060a011083a13601d1c041108019806760f938ea186
  | 6, 3, 11 => 0x3b07426750c0718064001074220660000c140208a1940640011083a1163b0d4041d3a8718060a2e015441065d80c1402150418149e01074221c601b8404110825180640051083a11601a5404110825180621230082210601bc404112a81980411080600c1c60180868112a8198060ac68083a116
  | 6, 3, 12 => 0x18295e020e8458064605008181060000c148f082394c402088400c1c62e808221003071806500107422066000001408010750060206044aa066019d8041d3a9a98060a1b808221062e828841108071976df4a80822106018280426088618ec6808840ea6765d80c144e01041806d10504420986
  | 6, 3, 13 => 0x18280410730618060a4a8a8201860000c145c010054800a4a8d0221063b020207521861806023e84420066a980c8002088418005d050bc68115018082247080198141108060389d601b7c14020810d8ba03050084c11601808e81108019800033884420065019181410218618060a010a8aa066
  | 6, 3, 14 => 0x5d8292a11080618078f0500822106c700c140208841ab0030526804106018283e2f010458062105008221066900c145c08061800032010850105018286a11080618060a010f822106af00c140208841806f30104420066018285e02088198060a3f0082210601828041108365b04030517004106
  | 6, 3, 15 => 0x5de08140208841806761a874ea186018280411083298060a4f07422186018280447080618ec2f089d4301c60182804116c019806d105008541065da540411080618ba030500820e66018280410253699a403050a8201860000c14020981d400032010854105018081810030718ec023d044ea796
  | 6, 4, 0 => 0xc1456088414ba7608840ea4462e828041d088719760a0104420fd6018280411080e99500305040861862e80c1402238418060208841120665d9752a02088418066208840300662e80c22100c0198067627008ea07601808221003641814020e844301c69a02804110807180602380400c6b6
  | 6, 4, 1 => 0x1828047d0e8458060a2e1380410601828c4020810d8060a014403a1160000c0404060194060a2e0083a7a6000c41402140414ba033104420066050086811083298079105008221065d90004110807180003011548606501808204359019806020810c9406601dd00411080198ec02089d50c1c6
  | 6, 4, 2 => 0x1828b8020e81d8060aa58742218600028b808010755380305008221060002854100c0714a803050082210662028041d088718060a01044aa186018286811082658000301074180650000c150201041400310500854105c900c140208841a680305170041d63b020041d461d58ec8f081d51c1c6
  | 6, 4, 3 => 0x18280410219b9b0603050082210601828040c083a18ba0a010d02043601dd80411080198060a010a02099601900140208359b2603050082210601828c402089558ba030500822556019181402081298069a0104420066019d85a103aa4dab80a01044201c69a00c1411080618060a4d10822106
  | 6, 4, 4 => 0x19008c42088419c20a01044209d6019d8227543061800b50500822105ca00c1402088418ba03050742218601900140200041806400103020066010442006358718000a0404420185ac00c042a080198064605008021163b0082675038718060a010442168601828042a08265ab9760500822106
  | 6, 4, 5 => 0x103022100307180003051385e025018082043034519880305074221860000c04040881940003050bc042a50000c041158819406023804420066108c414020884180434088400c1c63600c8002088418007604074ea185019d83a8c3aa4d80003052e8041055d80c80110806180411510400c1c6
  | 6, 4, 6 => 0x1d24140208841806760ea84ea1860190014d008841814110806038ca6ae00c1411080619760301074220660500854100307193803201082210605008842a08071b2a03050083a1169a1741434088418000305304041150180822100319d8069501040860660182822a1080618075b0504420186
  | 6, 4, 7 => 0x5d80ee602088418060a088403109601828041d08d0d814080104420066050200442088418069501044aa0660182804110865980602088400c946018442018031ad86246050082210601a3c22100c01980676099d40e186019d86a023a81d8060a4f008220766900c041021819806110806130066
  | 6, 4, 8 => 0x6900c04112a8198060a0123c20436ac00c1411080618140215040389d66f8280411080718060a0104420ac601900041d008458060a0104086986019001402088d980634088403006601828b8a90884188c0a08840301c601e5c04110801980611510403006601901780208841806400104420066
  | 6, 4, 9 => 0x1828041d0899d8060a15040300660000cec2d081d54060a210a820186200286811098418ba031a0442006601829e611083298060c08840300664e0c41402088418ec1f040083a75601828040c3a04195076081d486a7601884142f010458060a578082210601c543a113a861806300500820436
  | 6, 4, 10 => 0x18283a110c2618ec5c04074ea1862e80c1442150418060a010440e1860182aa802130a98060a01030204360182804112a9ad800020810c0c1c50000c14023f8414060a3c008221065a828b802088418060a4f0083a2a60180854100c0198064001044209d6051701011080619760a4a80854106
  | 6, 4, 11 => 0x1828041103d658060a0107422946018083a11032298060a7880822556018280434089559500a08840301c6018283a8f088618060a010454455601988042a080198ba03010a82006600028b8a2080714060a02808204360182804115c04180602088412606601918142f01045814110832c301c6
  | 6, 4, 12 => 0x1d810023a81d406405790822106018282043448618060a010302255601828681d0886180002089540c1c5171d944103aa4d8060a010442038601829825c0104580676011d486b764e00c147d088418000a36844201c52e80c14020881d8065c010742206601b7c14110806180611082cc30066
  | 6, 4, 13 => 0xc20430c0194000305008001050000c040c080194060a2e0083a18601828041103e618bb5805008541066200c14020881d8060a0104086b36018280410218918060a01045b81860000c1471088414067601074ea386002ed2a02238414420a4a80822106051880411080718ba0a01044201c6
  | 6, 4, 14 => 0x2e80c145c010758060a01030201c63600c041021819814020810c3867600028041d218716b8032300854106200c4041108019976030103020066200c40442088418067660844ea1862e80c14026a045800bb4a8082043501828041d150618803105108221065d80c803408841a68030500854106
  | 6, 4, 15 => 0xc04d5088195760320008541060000c22550c0194006c01044206b5051a0041108071800030526804265bd80c1402088419760320008501060182ad41108061800a80504420a752e80c14020e8a98000a270200410501828041d08a4d8060a0810c301c600028100215041406762e008ea866
  | 6, 5, 0 => 0x7080822100307192a02088400c1c60000c8011082cd58803050083a2a60180808112a8198800a01040861c601c5404113a81d80003108083a1153600c04112a8199880305170041d60180822100348980076090442075501828c411080618ba030504420186018295e0221075806762e0b420756
  | 6, 5, 1 => 0x190084110810d800030500822b750000c1402088d95a402088400c1c601d5814110806180003050748618501c8414020810d80003050083a0c501808841021819807990500822106ae00c14021504180611080611c0660000c1402020315a403052bc041062e80c1462088418000305008aa435
  | 6, 5, 2 => 0x1e6814020e8458060a01041124a6019004202088418ec11081d596ca60182804110833d8060a2e0082109601828b8a20801980602150400c6b65d80d78020884188031050083a116003481413080616760a01044201c60000c1405010755760301044200660182804a90810d9500a4a80822106
  | 6, 5, 3 => 0x50091e11080718060a01044219b60182822100c5bd8064e010d0200660180884112a819807152e0083a756019d8041d3ab3d8140208841301c601808682a08019ab00305170041060180822132a81988c0a010a8201c63b02144103aa4d8065c012882006601808e411080198ec5c04008ea076
  | 6, 5, 4 => 0xc14021e8454000301098540650000c0401088194060a01044c00666200c149e0104588c0a040082210601a5422100c019814020e844390d601808182a080198000301040940650182804340881d806400504086186019001402060418065c0103020066180280411080718060ab804420186
  | 6, 5, 5 => 0x1e701402088418140206044201c601b440411080198060a01040871466900c22100c01997603050087a116053cc22100c071800030500808115000289c02098414145c270200410601828048f0824d8060a01040941c605170100215041b2a030500802116c100c0411080198ec5c04009a8756
  | 6, 5, 6 => 0x690280413080198060208841fa066000280426088715a40a0110826106018280411082358060a0107422796018c0145c01075b3c0305008221066d80c14020810d8064005009aa1160182804a20824d814110810c301c601e741411080618060a0107486066018280401088718060a011083a436
  | 6, 5, 7 => 0xa980c14020810d8063005044201860182822100c1ad8060a0810c3093601b7c1402150418060a2e008681d601918042a080618064005009221163b074ea430c0718067627008ea336019d9a0103aa4d80646050a820186019001402080918064021044201c6018280400082658140501044201c6
  | 6, 5, 8 => 0xc40411080194060a01044205f60182804110868580003050083a4a50182822100c6818ba0323008541062e80c1411082618000a01041cc1c501808222808019806020810c0c61601e7c14020e8458060a4a808225560180abe11080198ec4e04040ea18601828041108251806400504420cb6
  | 6, 5, 9 => 0x280447080714060a06044201862008462020884180011080600c1c5171d8b8a2081d58000301074260650000c141f010455a40305008225563b0d0207521b298064e0104420066018083a7a088198060a2e014041d6018292a1d088618000305008220b5000295411080714140208841661c6
  | 6, 5, 10 => 0x50083a8c088718060a21044209965d82804470807180003688442098536008221003071806d1050083a116018083a11038198060a010a020186018280a11080618000a6082004115018082255780198000305098221856900c141d08861800030528c201850000c80420e84540602089540c616
  | 6, 5, 11 => 0x3b0082275718718060a31008541060017414110832d5760a01040861c60182804110824d80640050084c2a6019001402008458ba0305008501060000c042a2a8194060a010446c996019d8041d711d580676089d430b760190014020812980602088400c9960180884110826595003050a820186
  | 6, 5, 12 => 0x1044261003071807560517004106002ed2a1108061400031080822105000c414020e8454000a01044aa1c5050082210590718140208840941c60000c5e02088194067601074ea93605254047d088418060a0104086646019401402008459a40305268041060000c1410730614ba030513804106
  | 6, 5, 13 => 0x182804421304580640050d020436018283a8c08861976030511c201863600c22100c0198ba0a010d0541069a00c140250841814110806038676000283a110c0715760310808221060000c04116c0194ba030504420b36011082210030718063105044201860000c14470806140003053e004105
  | 6, 5, 14 => 0x1828041d088658d803050082043601828960208841976030504086186002ec0411083f54ba03050083aa165d80c1402060418060a0107422996018840411082219500a01044261060000c1402060414060a013b0221063b13826103a861807a2050bc04116018280426088198140254844201c6
  | 6, 5, 15 => 0x1828040c2a8198060a088409418601a54042a08019806302300854106018280410730198060a0110820e662002822100c0718000305008224550104420060e2758060abb8a820186541d8041d099d580640050083a136018280411083bd8000a1a04420ca50180822ee08019806460104086066
  | 6, 6, 0 => 0x1e8c14026a0458076b05138041060000c1402080914064208840300666900cb802080198060a4a808220760184426100c0198063501044200663b0083a113a97db1603050084c11601b7414020e845814c12e02004116018286a42088418060a013a8221060000c14112a86140650050083a136
  | 6, 6, 1 => 0x50083a11030718140221074221c601a78041d088198060229044200660500822108a0719a403010a820066018280404089558145c01040861c6018280447080198060a011088e1065da540411080198064601044aa0665da540442088419760305009aa1163600c140208955806210500900106
  | 6, 6, 2 => 0x2e80c14a9088418060a010a8209863b30410113a861806d105040861860182978020810d9507679844207560190014f3088418060a55044209d60000c8c02008454ba0321044200666900c14020881d800030103020e8501900147d088418005d050d020435019d83e113a8618060a25808204a6
  | 6, 6, 3 => 0x50083a110e275800211880822105010442006308718000a01074e41c55d80c14023991d8000305020041d5052684e0215041806212e00822106a9828041108071806300500854106018c00a02088418060a0123c54106b98280411080718063005008501060038404110827540640050bc04116
  | 6, 6, 4 => 0x6900c145c010758060a01030541060182822100c45180002150400c1c50000c1402081294060a2e04086186d200c04110801981495010442067601828041021a758060a2e008181060000c1402820454060a01108225566900c14020824d8060a0104426556018280411082218060a4a970041d6
  | 6, 6, 5 => 0x19641402088418000a010440e1c5018280a021504180640ba008221065d80c140208129806020e844300669a00c0411080199760a4a8083a11605009f61108071806e10504420186018283a110c019806767b044ea18601829f4020884180003051700426501828841d0886180671088400c6b6
  | 6, 6, 6 => 0x1988041d088198060abe044201862e80c041d0881980773050442018605254041108251800080104420065018082210538198149a010a8201c62e80c14420e8458ec020ebecea1c6019d822653a86197603050084c2a65d80c1402008458ec5c0407518756019d9f2113a8618060a0107422eb6
  | 6, 6, 7 => 0x1808fe11080198060a01040866160180822a10801980662088400c6166200c041d0881980602089540ce860002804d4088714060a010a820b360000c422f01045414951a044201860002804130842540611080600c61601e9414026a845976032010822106a980c14110806193803050090e106
  | 6, 6, 8 => 0xc1411038614060a011c0200663600c042a08019814021504038676000c4140208841400033c0082210500028041d1507145c7601040ea436ae00c0411080198060a2e0083a8c600028b8020e87145c0a0104420936002ed2a0215041407a6050083a1160000c54100c019414110806039226
  | 6, 6, 9 => 0x2810020e84540602088400d0965d80c14020e84d8060a01044aa6165d9b004110801980630052a42210601829342a0806180646012a4541060500818100307197631050082210601828b8080107585c7601074ea9360182854100c071a6803050083a1162002868110807180676089d5fe186
  | 6, 6, 10 => 0x852a02088414000305350221855d80c80020e845ab003010442006620028042a080718060a010442099601828b802081298147208840301c6018281011080618800a010a0201c66900c14100c23988c02088400c1c6360280411080719760a08840301c60182804112abc19500a0104420ca6
  | 6, 6, 11 => 0xc141d150614b808010442006601900841114041806402e1082210601900140226845860b505008221060190004110825180602210a8200660000c145c0e8614060208e9c200663b074e4750c0718067604074ea18601828b802008458000a010d03a1350000c1402151554000305045b8185
  | 6, 6, 12 => 0x180818100c01997603050bc041160188414020810d8060a4f009181160182818100c0198060a840082210601918042a084518060a010440e066ae00c14020e8458060a01108220763b00822103a97d8060a012a45410601900841115041800401890822105019d83e5c011d58800a0400822106
  | 6, 6, 13 => 0x1900142a08061806df010442006601900142808061976464a80822106050083a0108871806df05108221060191822100c0198ec113a81c301c63600c14110806180676840083a75601828041021b29806020e8440c6b66882822100c071814bc01044201c60000c140208b61406020895658066
  | 6, 6, 14 => 0x6020895486066018082043448198060a010449114601808681d088198064021044209963600cac110801988c0a01074221c601988040c080198ba030103020066
  | 7, 0, 0 => 0xc14110984030c033b17022103a861c0003050d40411083175a4760104c207572e80cec020e9d486e00018292a0215041b0c033b0083a113ab800ec0801040ea436c280cec020e844eae000500822100e275800033b13b5002083348ec0209840ea1870000c8c0a0104086c5d0182804110810dcec020e844ea070e380cec020e9d486187
  | 7, 0, 1 => 0x174060a2104420c00019d83a133a8618d803050082210033b10067601074ea4370000cec3501074eac033b07422750c529c000305278041d08b000ec2f01044ea1c6019d89c11081d430e033b074f4113a861c00d201828042a08300006020884030066002ec14950104420c000182822100c019800030510822100c3001a4030517004106
  | 7, 0, 2 => 0x18280411098400ce033b63022103a861c060a011082213083800ecf308840ea6762e9d8b83408840eae00018862a020884180676c48083a113ab974060a01044201c75400cec020e844eae762e00822103a97dc06760e844ea070c380cec1d089d430a770000cc402088400cc002e80c0411080198060a0104420180e380c8c0a012a422107
  | 7, 0, 3 => 0x3b278041d089d438e00000281002088414000305008221053b000067627008207563b1701002081d486e03230292a0208841da4762e00820750e39d82213081d4301c7b000cec02081d486e0323028041108451cec350104420750e3800060a0107422186004d0060a0104420c00019d85e113a861800000500854100e280c14022104420067
  | 7, 0, 4 => 0x19d83e2f01044eaed2019d8b8103a861c06761a84420750c3802b8030500822106c100cec5c01040eae5d01900140208841c00000182854100c2800ba76178d02275600310060a0107422c0320028041108061c00033b23c20754730000076040083a755002ec06400104420cd201918140208841c00033b0082275433000ba03050083a116
  | 7, 0, 5 => 0x2e9d8041d089d438e0001c54041d089d5801580182804110832a00676081d48618701828041108018c2e0001808681108019800460500822100e3000060208a88200663b0083a113a86038e0001828041108425a68760104420750e380cec0208840eaca7019d93c1d089d430e00018082210031ad800033b008267503b57176030500822107
  | 7, 0, 6 => 0x2e9d80434081d486e0001918141108061a68033b04420750c380cec5c01074ea077019da961d089d430e003b17010020e9d5988760107422750e3800145c04008221069a00cec5c01074eae033b1709c02081d5c06762e0083a7a3ab800060a010a8200660000c1402210a820c76010d022103ab29c00030103022100334d0060a2e00822107
  | 7, 0, 7 => 0x60a2e28820a0320028043408841e685d3b0d022103ab8000715d40082210601900140208a8820e00019d98202089d58067608a8420750c38000676270bc047560000006020810c0cac4019d83a113a861c0630200280411083800060a01040868962e80cec1d089d430e000182804340e845800760404420750c300006df0500822106
  | 7, 0, 8 => 0xeac0a0104420c000000c14020e90d4067679844207565380cec0247840ea4375d974060a0104420e0001828c402088418067608840ea1884b80cec020e844eb437000000602089540cabb01828041108061c064605008221003380c8c0a0110822107019d93c02089d40ee0001828041021871800a80182822100c31d822103a86038ca7
  | 7, 0, 9 => 0x19d80411081d470e033b304b802089d5cba033b008227503b80006400500820436019d804113a81eb2ea83b04420750c071c06760ea3c22750c3800ec5c51040ea1c63b04420756586038e033b008227503861c000310808681108300c8031050082210700001a40a0104c20a762e02022103a861c067601074227533b800ba0a010d022106
  | 7, 0, 10 => 0x2e80cec026a044eae5d01828b80208841c060a01044200674380cec5c01074ea187019d804113a81f30e0005008221021871988033b008227503b801a403010442006600029e6020884038c0305008222a08061c067601045b8750c380c145c01044201872e9d80411081d438e033b040ea4344861c06761a07422750c380006950104420066
  | 7, 0, 11 => 0x2e80cec11081d430e763400822103a871c00a83b044207553b000ec4e0400820756018295e022104420e033b0083a113aa4dc0003180280411083000060a01044206b60000c14024784420c033b040ea430c071cba033b170041d3ab800060a01044209863b008207521870cee003b0083a75218718000323028042a083174060a0104454107
  | 7, 0, 12 => 0x19d80411081d59ee033b17004103ac25c00d23b04c20750c300c800a4a808221070000cec02089d56ec00019d83a7521861800030501404110830000003050084c11500348060a0107422c0001828221021861800030500818110830000002088400c1c55d80c14021a04420ebb01828041151041d88033b170041d3ab800060a4a8083a116
  | 7, 0, 13 => 0x28041108070cec030500884110810dc0000050083a110e2b1006764f008227570000c620a0104420c000000c140223841400005da5404110829d8041d089d4390d7000000611080600ca033b00868113a81dcec024784420750e380cec0208840eb9b70000c14020884166cd201900140208841c000001828041073280e2a5c0104420757
  | 7, 0, 14 => 0xe2a2f01044eac005d80c14020810d806760107422753cb80c145c010d022107019d804a2081d526e7608840ea430c071cecf308840ea180e3800ec4e0104c207563b1709c0801040eae000182822100c071806760123c207549b80c600a2e008221070000c14020ea3022c005d80c1402238418006c01808221003300c14020884086067
  | 7, 0, 15 => 0x182804110801838e0305008841108071c00033b07c04113ab000060a012a42210600000060a0e84430a033b00822103a97dc067608840ea18d03800060221044200660000c0411098400cc03051700a0208841c00000182804112aa80cec103a90c309370000c14020884164c0001828041108129806762e008681d3ab800800a01044201c6
  | 7, 1, 0 => 0xc14020e8440cc7601044207559071c000305008841d08b000060a01044211460000c145c0104086c5d019d89c02081d5c060a01044201c4eb800ba7608840eacb6019d80411081d526f342e80c140208841c060a01044201853b800064005044201860000c142f010d022c760107518113a871c00766082004113ab34806760e844ea187
  | 7, 1, 1 => 0x19001402088400ce0320028044208841c000a4a80868110832a0ec020884c207570190014020884c20e0001808221003185976d2018280411083802a60305008221060000ee60a0104420c5d01828041150841c06760ea3022750c3cd0067601284207573b04420750c070cee003b07422750c0719760305254041108380006e10500822106
  | 7, 1, 2 => 0x60a0135022a0305254b80208841c000a011c822100e3000060a04008221066900cec02089d40ee005d8280411080718005d3b0d0207521b000060a4d008541063b17004103a90c38e0001828042a080718000001828041103a9d9825c0400822757000000602150400ca000500822100e489800761a044207565317406760107542757
  | 7, 1, 3 => 0xc800a010a020c00019180411080198007601044ea070e3000d8030500822106002ec060a0884030c76013ec22103a871da4033b170041d3ab800060a0103020066019d8b8103a90c30e00019001434088419a4033b008207549bb48060a2e0082210700000060a0107454a000000c145c010754007601074e4750e30000676040083a756
  | 7, 1, 4 => 0xc14bc0104420c033b170041d461d5c060a2e0200411083800ec5c01074ea1c6171d80411081d526e7608840ea180e489c00002e82868110828001402088a8201c60000c14026804420c003b009a8113a8718000a2e00822100e3174060a01044201870191aec0a0104420e003b00826103ac25806460500822100e380006400500854106
  | 7, 1, 5 => 0xc1402088413ac763904420750c071c06760404420750c3b480676081d4308e70002804340884c20ca83b00822103ab29c0076040083a113ab0000646050083a116019d8b80801074eaebb01828041108019e68033b0083a113abaec060a01108221070000c14020e80422cbb01828041109841c00033b044ea070c300006d10504420186
  | 7, 1, 6 => 0x182804110806130e033b008207521b29d380320028041108380006760104421a962e80e2a0208840eae033b278048c089d5c06768400822103ab800000323008541050000c041108019d0c00019d8b81d3a86180640230280411083800ec021a074267560000c14111504030c00019d822dc3a861800033b35022750c3000060a2e04420186
  | 7, 1, 7 => 0x2ec060a010a820c5d01828041151041cec020884c207533b9d8b808010742275700000060a2700820a033b00a901d089d5cec5c08840ea180e3800000305008501053b0200411081d526f51019d804d4089d5c060a01044541003380c14022104454107000b8ec0208840eac0305170041108019c060a2e0088411083800060a0104420616
  | 7, 1, 8 => 0x19d8054b0e844eaf5c6900c140208841c00033b288207549b000060a0104420ca60000cec5c011d40ec0001884140208841800030104420430331d8b802081d4392273b0d02213081d430e033b1705e02089d5cec35010d022103abaa0067601040ea437019d82075218614ee006900c140209841a68d2018280411083974060a010d022107
  | 7, 1, 9 => 0xc04110801838c033b04634103a861c009c0182804110831d8b808012882075700174060a0104086c033b0083a113ad65d7603230280411083800ec0801044207565400cec11081d54ee0001828b80215041800033b17004d43ab2a006760e844ea187171d8b80208840eaf34019d80411081d5c00030500820430c3000ec4e01040ea1c6
  | 7, 1, 10 => 0x19d8b8a2081d526e7601040ea430c071c067601074ea1847380c800a01044204376900cec13081d430ed2019d86a02081d5c00a80182804110831d80411081d438ca7001d998020e844eac030500822100c239c000305044201853b00dbe0a4a808221070000cec4e081d430c000182804110832d8ba76010d03a113aba7176030500822107
  | 7, 1, 11 => 0x6900c14020884030e5d018292a0208841c0003200082210033000064001108221060000c800a2104420c033b04420750c329ec0033b00822103ab80c8c0a2e0082210701828041108070cee002e9d89c34081d580003050083a110e300c14950104420187002ec06950104420c5d3b008207521871c00038a808207521b00000030107422065
  | 7, 1, 12 => 0x3b0082364081d438e000182a8e020884180676014a422103ab974ec3408840eaca7019d804d5089d430e5d019d8207521861c00d23b02004103ab000060a010d0204362eb48060a0104420ea83b00822103a871c06400500822100e380cec020ea3c227570000c14af0104420c5d019d804f9089d5cec11081d430a70e3800ec0239040eb226
  | 7, 1, 13 => 0x5d80c14020884086e033b07422750c071c00033b1ec04113ab1d8041d089d4386775d80c14023e84420e0001829e6020884197603050082247083800067601040ea776000000602060400ca0001828047d088418005d0500822100e30000650050083a116019d804103a90d9ee000190014020e8458ba033b009aa113ab800140208840301c6
  | 7, 1, 14 => 0x19d868103a90c30e00019d8b81d461d5801150104420750e3000067601074ea896019d91e103a90c30e0001828041021ac98000305008204325300cec3408840eaca70000ee80a0104420d6d019d822103a861c000305008221044b000ba030504420186691d8b80801040eae033b278041d099d5cec350400822103ab80cec02081d486677
  | 7, 1, 15 => 0x2e80cec020e84ceae000500822a208071a68760400822103ab974060a5e0082210701828c402088400ce5d01828041108019cba03050088411083802b00305008541062e80c14020884c20e033b0083a133a861c0003bb02804110832ec060a01044201c70000c149a0104420c030500822100c019c060a0104426100c380176030104420066
  | 7, 2, 0 => 0xae00c8c0a0104420e006900c14020810d8067601044ea070e3800060a0884030986019d9e611081d430e005d80c14020e845988033b0083a133ab9d9e60208840ea6770000c140208840cec00018292a020810d8ec02081d486b20e380006764f230227562e9d822103a86038e00050086811080718067601040ea4349b800071508840ea186
  | 7, 2, 1 => 0xc14021504030c033b170041d3a871c005d01828681108300cec103a90d6418701828b8020884038e033b044207544861d76032002804110838000602088a8200660000c14340884030cbb01828041108251c00030504544100c3000bb151a044207560000cb802088400cc5d019d85e02089d5c00030500822104a3000060a4784420186
  | 7, 2, 2 => 0x60a0103020a761a04420750c071cec0208840ea1c2fb80c140206044200673b04544103a86038e000000c4202088414ec8f08840ea180e380c14021a044200670000cec020e9d526c0001828b8020e8458060a010454410033800ec351a0442075600174060a010a820c03050082210031adc000305008221049b000000a01040861c5
  | 7, 2, 3 => 0x190014020884132e760400822103a861c00c43b008f4113ab000ec5c04288207563b00822103aa4c38e000000c14026a845406460500822100c3b480676081d4861872e80c14020884194e764f330041d089d5e68033b17144103ab80c800a010445410700100620a0104420c0320028041114041c064005170041108380000030504086185
  | 7, 2, 4 => 0xcec02089d592c033b170041d3aa4dc00d20500822100e3000ec0208994ea1c60000c14020810c0cc000182804420810d80003050442018473174ec08010442075700174ec340e844eac030517004110824dc00e10500822100e3000149501044201c62e80c8c0a0104420e762e0083a113a871c0676bc809aa113ab8b806760104420757
  | 7, 2, 5 => 0xc14950884030c033b1703a113a861c0000018280410252800067601074e47560000c144e010d020c000182804112a819800033b171a0103ab000060a010d054106019d822103a86126e003b040ea430c071800030517004a2083000060a011c8221069a348ec0209840eae9c2e80c140208841c00033b074ea1847300cec1f0107422757
  | 7, 2, 6 => 0x1d80411081d412c0310828043408841cec11081d4308e0e3aa0ec1109840ea1870000c140208841fac033b42004103a90dc0676c004420750c3800067617808ea4360000da20a0104420c006900c14110806180676013ec22103ab8000003201082210500608060a0104420c000000c1402130a94000001828040108a800ec026a844ea1c6
  | 7, 2, 7 => 0x14110806038a0323028043408841d760305008222a0838000003050083a135019d822103a86244e00018289c020884180003050083a7a08b2ec060a2e00822107018292a02088400ce00000c41402088414ec0208840ea6791380c149501108221070000cecd5089d430c0318118140208841cec5c0128820750e3800060a0157c22106
  | 7, 2, 8 => 0x2804420884038c0005008221308071800033b07c9c023ab17406762e28820757001d80411081d4bec033b17004113a81dc0000018285e0208a80cec7208840ea187019d93c020e9d486ed23b04420750c071c00030500822104cb54c060a01108221070000c14020e8440ec00019d89c020e9d59a403050082210033b48060a0110822107
  | 7, 2, 9 => 0x134019d804103a90dc00760107426750e300c14020884086187019d8041d089d594e762e00822103a825f04033b04420750c38001402088400c1c6
  | 8, 0, 0 => 0xcec020e844ea1c700000060a0104420186002a006760104420757019d80411081d4308e80000cec11081d430a770000cec0208840eacb700174067601040ea4370000cec02081d4861870000cec0208840eaca70034806760104c207579a348067601044207582e80cec021a044207582e80cec0208a882075800000067627008207560000cec5c08840ea187001d804340884c20757
  | 8, 0, 1 => 0x2e80cec020884c20758019d8041109840ea1880000cec02081d486b270000cec0208840ea89700174067608840ea18700000060a010d02210600000060a01045441060000cecf3010442075700174ec0208840ea1c70000007150104420756001d80411081d4301c70000cec021a040ea4372eb48067601044207586900cec0208840ea18800000ba030500822106019d80411081d438678
  | 8, 0, 2 => 0x676081d48618600001a403050082210600000060a4a808221060000cec5c01074227570000cec0208840ea93700000ec02081d4861c60017406761a04420757019d8b80208840ea1c80000cec3408840ea1870000cec1151040ea1870000cec8f08840ea18700348067601040ea4370000cec0208840ea6770000000030500820435001d8043408840ea1c7001d8041151040ea1c7
  | 8, 0, 3 => 0xcec020e9e82275700000060a010442006600000060a011082210600000060a010442610600348067608840ea187006080676010442075700000000305044201850000cec4e010d0207570000cec5c01288207570000cec02390442075700348ec0208840ea1c70000cec11081d4308e7019d8b80208840ea93800000000a01044201c500000067601354227562e80cec0208840eaca8
  | 8, 0, 4 => 0x4d0067601044207572e80cec0208840ea1c8019d80411081d4301c80000cec9e01074227570034806762e008207570000cec1109840ea1870000cec35010442075700000000305008541052e80cec0208840ea438019d80411081d486188001d8041109840ea1c700000067617808227560000cec020e844ea07700000ec11081d4301c600000067601074267560000cec4e0104420757
  | 8, 0, 5 => 0x60a01044204360000cec02081d4861c7002a0067608840ea1870000006762e288207560000cec02081d4868970000cec021a07422757001d8b80801044207579a00cec5c01044207580000cec0208840eb0970031006760107422757001740676010742275700000ec0801044207560000cec0208840eaa7700000064605008221060000cec020e844ea1870000e2a021a04420757
  | 8, 0, 6 => 0x1d80411081d43867700000ec020e844ea1c6000000640050082210600348067601074227570000cec11081d486187000000003050083a1150000cec0247844207572e80cec5c0104420758001d80411081d4861c7001d9e60208840ea1c700000060a01044201c6019d8b80208840ea188000000003010442006500001a4760104c2075600174ec021a0442075700000067601074ea436
  | 8, 0, 7 => 0x60a2e00822106001d8047208840ea1c70000cec08010442075700000067601044ea076001d80411081d4392272e80cec0208a842075800001760305008221060000cec5c01040ea4379a17406760104420758019d80411081d430a780000cec2f010d0227570000006760e844ea1860000cec0208840eab27019d8b8021a044207580000cec11081d4301c70000cec020ea3022757
  | 8, 0, 8 => 0x19d8b808010442075800000ba761a044207560000cec026804420757001d8b80208840ea1c72e80cec0208840ea1886900cec5c01044207580000006762e0083a75600000060a01044541060000006760135022756
  | 9, 0, 0 => 0x6760104426103ab800067608840ea186001d80411081d438cd2019d80411081d5c0000018280411082800067601040ea436019d8043408840eae033b00822a2081d5cba033b00822103ab80cec0208840ea187019d8b80208840eae00019d8041d089d5806760104420750e380cec0208840ea437
  | 10, 0, 0 => 0x6760104420756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2805c80000901c006c6000490567f2a447ff4dbea43f5feedffffdffffffffc801249003ca911f807ffc00fd64a37fedb6a63c0fc697d7e13f7
  | 0, 1 => 0xf03f0120b2320bcca1d7b1d0e34d7f2bf5c80124901fc0fc697d7f17f7029b5c80124959fff939fffb6fa980d40bb7fedb6fffcafd1200492400
  | 0, 2 => 0x1b1b7ffff7a63ff939200002167f2a444800008003ff939ffffffe98f03f00001200003ca91127fc927fff03f025f5f84f4335e284e2f1cb28
  | 0, 3 => 0xffffe7fffffffe3cafd727fc927fffd7fa37ffff6fe000000dffb6dbfff2bf5fe00dbe59f358284e2b0ca08028044800008000356ee07f8003ff
  | 0, 4 => 0xf2a444801249003f5f28dfff7dbb8cd60a138bc728203f03968281ec080d40a01ff241a63cafd7f807ffd67ffe4e7ffffffa63f5fe8dffffda98
  | 0, 5 => 0xfffce5b8be7bca3fffff202c9242ffd64ba40bf840bfcafd1200482000f2bf5fffffffa63c090097d361290f2bf5c80120901fc090097d7e1290
  | 0, 6 => 0xf2bf5fff5ffffdf35eee4e2f1cb6ff2bf47e01fff003ca91120049240000001800000001fc090697d3716b7ffe4e4801249003ffff9fffffffd8
  | 0, 7 => 0xf2a444800008003c0fc097d7e13f7fd7fa37ffff6a63c0906d807fd807cd78a138bc32c2035028002800008ffffe7ffffffa603502e07f8003ff
  | 0, 8 => 0xf03f025f5f84a43ffff9ffffefbd802835c80020911c356eed8036d8000fc0fda0a07b0bfca911f8036f800f03f1a5f5f85f5fff939ffffffe98
  | 0, 9 => 0xffe4e7ffedbea63cafd1b7d7f37d0fd64a37ffff6a63cafd7200492400ffe4e7e0bfff0203f03968280e808cd78a138bc72dbf35e2e4e2f1cf2f
  | 0, 10 => 0xfd7fa000124001fca911200492400cd7bb938be73dbffffff200492567fd64bb7fedb7a7fc0fc6000490567fd7cbb7ffdf7effffff9ffffffbf8
  | 0, 11 => 0x37f4db6f40356ee07fc907ffffffffe01fff003cafd1ffd7fffd0cd78a138bc72cbf35e284e2f1ca08ffffe7ffffffa63c0900dfd36da90
  | 0, 12 => 0x3600db6000356ee000000167cd78a37ffdf6fe03f03f68281ec08ffe4e5b8ac3a823cafd7f807ffd6700000000124100335eee4e2f9cf28
  | 0, 13 => 0xf2bf5edf5fcdfdc0a01168000e800f2a447e00dbe003fffff200492567001b180012410003f03968281ec28f02402401fc5003ca911ffd7fffd0
  | 0, 14 => 0xd40b920a0320bfff001fffa48000ab24e715849ea63c0fc6000490400fd7fa37ffff6ee3c0fc0dfffedbfff2bf5fe01fff003c0fc697d7f17d0
  | 0, 15 => 0xf03f025f5fc5f43cafd1ffd7ffe90f2a447e01fff003f5fe8dfff7dbf8fffce7f8bfffca3f5fe800049000000000000000001fcafd7200492567
  | 1, 0 => 0xf03f025f5f84a400a0d721d0024d70fdbfda0b27b0bffffff6e2f9ef6f0d40b920a0730bfc0fc0dfd7fdfd00fc0fda0a03a0bfc090097d7e1290
  | 1, 1 => 0xfd7fba5fff84ffc006c007d0003d00000037fedb6a63c0900d807fd800f2bf5c801249000006c00004901600fc0fc800049000006c6000000167
  | 1, 2 => 0xf03f025f5fc5f43f5feedffffdbffffe4e4800008000000000000001670d40b800a0000bfc090097d7f1690fd7ca37ffff6ee03f03f682c9ec2f
  | 1, 3 => 0xd40a120a032023ffff9ffffffff80000037fedb6a63fffffffffffe980fdbfda0b27b023ca911ffd7ffe90001b1800000059c3502807f800298
  | 1, 4 => 0xd5bb800000000335eee4e2f9ce08cd7bb938be73ca000000dfd36da90f03f025f4d84f43c09009007e1000f03f02401f84003c0fc697d7e13f7
  | 1, 5 => 0xf2bf47ff5fbef43fffff6e2f9ef28fffffc80124909c3502e00281042f0fc0e5a0b27b023ca911ffffffe98f2a447e01fbe003fffff27fc927ff
  | 1, 6 => 0x31a47418435fff93f682c9ec2fffffe4801249000006c6dffb6dbff0d5bb81ff241ffc0a01168001ec00cd7ba138be72da335eee4e2f1cb6f
  | 1, 7 => 0xf2bf46df5fcdf40356eedffb6dbfffd7ca378bff7ca3ff939f8036f800ffffffffffffa63ca911b7d7f3690f2bf46df5f8cf43c0900dffb6da98
  | 1, 8 => 0xd40a01fe000ffffffffb7d7f37f7cd78a138be73ca3fffffffffffff8001b18001241003c090097d3613d0ffffe5b8be7bca3fffff200492400
  | 1, 9 => 0xfc0fda0007b003f5fe8dffffdff80fc0fda0a07b5bfffff92004924000d5bbb7fedb6ffc0000007f8003ff02805ec7418d35f35ee84e2f8cb48
  | 1, 10 => 0xfffce5b8be7bca03f6ff68281ed6ffd7fa138be72ca3f5f28de2ffdb28cd60a138be73823fffffb7d7f37d0ffffffffedbefffca911b007f3400
  | 1, 11 => 0xffe4e7e01fff00035028000000000ffffe7fffffffe335ee84fff1cbf8fffffda0b27b0203f039200002000001b0000124150335e284e2f9cf28
  | 1, 12 => 0xc03b00181e00d003f6ff682c9ed6ffffce5b8bc7aca3f5928de2b6da0832875c80020901fc0fc697d7e13d7ffe4e7ffedbefffc0fc097d361290
  | 1, 13 => 0xd5bb800a0005bfc0fc0000480140f2a447e0bfff023c0fc0dfffedbd800001800000101fca911fffb6fa98ffe4e5a0b27b020006c0000480140
  | 1, 14 => 0xf2a445a01e7b003f5fe84fff9cbf8fd7fb938be73dbc3f03968280e82ff2a447fffffffffff939fffb6fe98fffffff8bfffdbf0080048079cc00
  | 1, 15 => 0x32845ec0038d01ff5feedffffdff8001b1b7ffff7ffff5fe8dffffdbfff03f037f5fb6f43ca911f8036f800fd7fa378bff6ca3ca911b7d363290
  | 2, 0 => 0x247418424035028dffb6da98fd64a37fedb6a63f59284e2b0ca08cd60a37fedb6a63cafd1b7d7e33d032845ec7418d25c006c6000490540
  | 2, 1 => 0xffe4e7f8adbe823ca911b007f34000000037fedb6fe3cafd1ffd7fffd0028046c7418c243f5feede2ffdf6f00000120a0320bfff93ff807ffc00
  | 2, 2 => 0xffe4e48012490000a011200002400ffe447fffb6900000006000010427f03f1a5f5fc5a4035028dffb6da98f2a447ffedbefffca911f807ff800
  | 2, 3 => 0xfd7fa37fedb6fe3cafd1b7d7e37d0028044874008243f5fee4e2f9cf28fffffc80124901fc0fc007d4803d0fffffc80b249023ff939fe2b6fa08
  | 2, 4 => 0xcd60a13fec32a63cafd7b7d7e37d0cd7ba138be73da3fffff202c9256ff03f1a5f4d84fdc0000097d3613d0ffe4e7ffedffa63cafd1f807ef800
  | 2, 5 => 0xcd78a138bc72dbc00000dffb6dbd8fffffdb8be7bdbf35eee000490400001b025f4d84f40006c607f8003fff03f025fff84fffc0fc097d7e13f7
  | 2, 6 => 0xd5bb800b2415bfffff9ffffefbd8f03f1a5f5fc5f43fffffffd7fffd0f2bf47ff5ffff40ca1d7b1d0630d7cd78b938bc72cbc3f03f68281ec08
  | 2, 7 => 0x2805c8000090003f03968281ec08328446c7418c35ff5fe84e2f9cb68ffe4e7ffedbea63f5fe8de2ffdb680000037fedb6fe03f03968281e828
  | 2, 8 => 0xffe4e6df4d8ca43cafd1ffd7ffbd0cd78b938bc73dbfcafd720049256700001800000001f35eee4e2f1cf6f0d5bb8001241000000c601d0000d7
  | 2, 9 => 0xf2bf5edf5fcdf43c090097d3613f7cd7bb938be73da3f5928dffffda98fd7fbb7ffff6ffc356e807f8003f8ffe4ffffedffa63ca911f807ffc00
  | 2, 10 => 0x59fffff9b7d7e33d0001b1800004159ffff39fffffffb8ffffffe01fff00000000dffb6dbd8fffffff8bfffca3ff9396e2b0ea08
  | 2, 11 => 0xf2a444800008003fffff27fc9269800000000000009fffffffffffffd8ffffffffedbea600000007f8003ff028044800009003fffffb7d7f3690
  | 2, 12 => 0xffe4e7ffedbeffffffffffffffff8aba4e795849fa63c0900d807ed80000000120a032023ff011fffa4a400fffffffffffff63fffff68049ec00
  | 2, 13 => 0xd5ba01fe000f63ffff9f807ef800fffffc9f5249f43ffff9ffd7fffd0ffffe7fffffff63f592897fb61298ffe4ffffedbeafc356ee07f800298
  | 2, 14 => 0xfd7fba5fed84fffffff9200482000000003600db6003ffff9ffffefa98ffe4e7ffffbea63fffff200002000ffe4e7ffffffa63ff93927f802298
  | 2, 15 => 0xffffe7fffffefe3ff939ffd36fa90f03f1a401fc559ff5fe897ffe13d8ffffffff5fffa43ff939fffb6fbd8ffffe7f8bfffca3ff939fffb6fa98
  | 3, 0 => 0xf2a45fe01fff09fffffff807ffc00fffffffffffffe00000007f800298ffffffe01fff59ffffffb007f3400f2a447e01fff59ff5fee000480000
  | 3, 1 => 0xffe4e7ffffffa63fffff200492427ffe4e7ffedbea63f5fee97d7e13d0ffffffffffffee3ffff9ffffffe98ffffe7e01fff00000006000000027
  | 3, 2 => 0xf2bf47e01fff500006c607fc907ffffffffffffffa63fffffffd7fffd0ffffffe01fff003fffffffffffe98ffe4e7ff5fffa4000000000490400
  | 3, 3 => 0xffffe7fffffefe3fffffffd7ffe90ffffe7ffedbef63ffff9ffd7efbd000000000a0000bfff939ffffffa98ffffe7e01fff0000a017200002400
  | 3, 4 => 0xf03f02401f84503ffff9ffffffa98ffffe7fffffeee3fffff200492540fffce7fffffeee3fff39fffffffb800001800004159c356ee07d0003d0
  | 3, 5 => 0x45b186a692059fee939e565b7e98
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c07fe1e00f07c000000007fc562fc3f87fe000ea03f0fe00787fc7e2fffff81e0000a0000001f807ffd62fc3f801e0000a03f0fe00787e03c0
  | 0, 1 => 0xfc3f87ffe07fafccf1dff9f8e3cdfffffffffe00fa7ff0fe00787fc7e203c07fe1ffff5ffffffffff803a9d03c07fe1ffff5fff0fe0078000280
  | 0, 2 => 0x7e1e00e077ffffe0787fc7e2000000001ff158bf0fe0078000280fc3f801e0000a000000000780001dfc3f801e1f80f0330e2006071c320
  | 0, 3 => 0xfc3f801e1ff0f800000000780001dfc3f801e1ff0f8000001f87fffd7f000007e0000e00330e2006000020003c07fe1e00e077ffffe07f80029d
  | 0, 4 => 0xfc3f801e0000a03f0fe007871c3a0cc3880181c70c800f01ff8781fc3ffffff81ffff1ffc00001f80003800ffffffffe00ea77f0fe0078000280
  | 0, 5 => 0xcc3880181c70c83ffffe07f80029d03c07801ff80577ffffffff803a9d000007e1ffff5fff0fe0078000280ffffffffe00fa7ff0fe00787e03c0
  | 0, 6 => 0xfc3f87fe1ffff8b30e2006071c320fc3f87fe1ffff880000000000000003c07fe1e00f07ff0fe007801c6a2fffff81e0000a03ffffffffffffff
  | 0, 7 => 0xffffffffe00ea77f0fe00787fc7e2fc3f801e0000a000f01e007ffc17dcc3880181c00c000f01e00780001dfc3f801e0000a000f01e00780001d
  | 0, 8 => 0xfc3f801e0000a03fffffffffe3bdd03c07fe1e38f17ffffffff87fffe203c07fe1e07f0fc00001f80003800fc3f801e1f81f0bffffffffffffff
  | 0, 9 => 0xfc3f801e0000a03f0fe00787e03c0fc3f801e1ff0f83f0fe007800028003c07fe1ffff5fc0f01ff8780381dcc3880181ff1d8b30e2006071c722
  | 0, 10 => 0xfc3f87ffe00fa7c000000007fc562cc3880181ff1d8bffffe078000280fc3f801e0001a0bf0fe00787fc7e2fc3f801e1c71e8bfffffffffffbfd
  | 0, 11 => 0x7e01fff58bffffe07f80029dfffffffe1ffff8bf0fe1ff87fffe2cc3880181c71c8b30e20060000200ffffffffe00ea77f0fe0078000280
  | 0, 12 => 0x7e01fff58bffffe078000280cc3880181ff0d800f01ff8780381dcc388018000080000001f807ffd62000000001ff158b30e2006071c320
  | 0, 13 => 0xfc3f801e1ff1f8800001f80003800000007e01fff58bffffe0787fc7e200000000000000000001f8001fc22000000001ff158800001f807ffd62
  | 0, 14 => 0x3c07fe1e07f0ffff485fff800004ab2def15800ea67f0fe0078000280fc3f801e1c70e83f0fe1fffffffff000007e01fff58bf0fe00787e03c0
  | 0, 15 => 0xfc3f801e1ff1f8bf0fe1ff8003a80000007e0000e003f0fe007871c3a0cc3880181ff0d83f0fe0078000280000007e1e00f07c000000007fc562
  | 1, 0 => 0xfc3f801e1f80f00cf1dff9f803c9f03c07fe1e07f0ff30e200607fc76200000000007108bf0fe00787fc7e203c07fe1e00e077f0fe0078000280
  | 1, 1 => 0xfffff81fff80f77f0fe0078000280000007e1ffff5fc000000007fc160000000000000000000000007fc16003c078000000000000000007fc562
  | 1, 2 => 0xfc3f801e1f80f03f0fe00787fc3e0fffff81e0000a00000000007fc56203c07801e000077f0fe00787fc7e2fc3f801e1ff0f800f01ff87fffd7f
  | 1, 3 => 0x3c07fe1e00e077f0fe1ff87fffe2000007e1e00e077ffffffffffffff03c07fe1e00e077f0fe1ff87fffe2000000000000003ffffe07f80029d
  | 1, 4 => 0xfffff81e0000a0330e20060000200cc3880181ff1d8800001f807ffd62fc3f801e0000a00000000007e0140fc3f801e1f80f03f0fe00787fc7e2
  | 1, 5 => 0xfc3f87fe1f8ef0330e2006071c320fffff81e0000a000f01e00781c43f03c07fe1ffff5fc00001f87fffd7f000007e01f8e503ffffe07f80029d
  | 1, 6 => 0x33c77fe7e38f37c0f01ff8781fc3ffffff81e0000a0000001f87fffd7ffffff81ffff1ffc00001f8001fc22cc3880181ff0d8330e200607fc762
  | 1, 7 => 0xfc3f801e1ff1f8bffffffff803a9dcc3880181ff1d8bfffffff8003a80ffffffffe00ea77f0fe0078000280ffffffffff8ef77f0fe1fff803a9d
  | 1, 8 => 0xfffff81fe000a77ffffe0787fc7e2cc3880181c70c83ffffe0787fc3e0000000001ff158bf0fe00787e03c0fc3f801e1c70e83ffffe0787fc7e2
  | 1, 9 => 0x3c07fe0007f08bf0fe00787fc7e203c07fe1ffff5fff0fe0078000280ffffffffffffffc0000000780001d03c07fe1e38f17f30e200607e0340
  | 1, 10 => 0xcc3880181ff1d880f01ff8781fc3ffc3f801e1c70e8330e200607fc360cc3880181ff1d8bffffe0787e03c0ffffffffe00ea74000000007e0140
  | 1, 11 => 0xfffffffe1ffff8bffffe078000280ffffffffffffffff0fe007871c3a0ffffffffe00ea740f01e000000000000000001ff158b30e200607fc762
  | 1, 12 => 0xcc3880181f80d000f01ff87fffd7fcc3880181c70c8330e2006000020033c77fe7e00f27fffffe07ffe03ddffffffffffffffff0fe0078000280
  | 1, 13 => 0x3c07801e000077f0fe00787e03c0000007e1ffff5fff0fe1ffffe3bdd00000000000100800001f8780381d03c07fe1e00e074000000007e0140
  | 1, 14 => 0x1ff158bf0fe007871c3a0fc3f801e1ff1f880f01ff8781fc3f000007e1ffff5ffffffffff803e9fcc3887f81fffd88000000007fc562
  | 1, 15 => 0x3c07fe1e38f17ff0fe00787fc3e0000007e1ffff5fff0fe00787fc7e2fc3f87fe1ffff8bf0fe1ff8003a80fc3f801e1ff0f83f0fe0078000280
  | 2, 0 => 0x33c77fe7e00e277ffffffff803a9dfffff81fe000a77f0fe0078000280cc3880180000803f0fe00787e03c033c77fe7e00f27c000000007e0140
  | 2, 1 => 0xcc3887f8000e800000000007fc562000000001ff0583f0fe1ff87e3bc003c07fe1e00e07730e200607fc762000007e1e07f0fc0f01ff807ffd62
  | 2, 2 => 0xfc3f801e0000a000f01ff87803c1fffd217ffe0000100000000001c422fc3f801e0000a03ffffffffffffff000007e1e00e07400001f807ff960
  | 2, 3 => 0xfc3f801e0000a03f0fe1ff87e3fc233c77fe7e00e277f0fe007871c3a0fffff81fe000a77f0fe0078000280fffff81fe000a7730e20060000200
  | 2, 4 => 0xfc3f801e0000a03ffffe0787e03c0cc3880181ff1d8bffffe07f80029dfc3f801e0000a00000000007e0140ffffffffe07fafff0fe1ff8003a80
  | 2, 5 => 0xcc3880181c70c8000001f87fffd7ffffff81e1ff1f8b30e20060000200fc3f801e1f80f000000000780001dfc3f801fff80f77f0fe00787e03c0
  | 2, 6 => 0x3c07801fff15fff0fe00787e03c0fc3f801e1ff1f8bfffffff87fffe2fc3f801e1ff0f80cf1dff9f80389dcc3880181c70c800f01ff8781fc3f
  | 2, 7 => 0x3c07fe1e00e0740f01ff8780381d33c77fe7e38f37ff0fe00787fc3e0fffffffffffffff30e200607fc360000007e01fff5880f01ff8781f83d
  | 2, 8 => 0xfffff81e0000a03f0fe1ff87ffbe0cc3880181ff1d880000000000000003c07801e00007730e2006071c722fffff81e1ff1f88cf1dff9f803c9f
  | 2, 9 => 0xfc3f801e1f80f03f0fe00787fc7e2cc3880181ff0d83f0fe0078000280fffff81ffff0ff7f0fe0078000280ffffffffe00ea74000000007fc160
  | 2, 10 => 0x3ffffe0787e03c000000000007108bf0fe1ff87fffe2fffffffe000ea0000001f87fe395dfffff81e1ff0f83ffffe078000280
  | 2, 11 => 0x3ffffe07f80029d00000000007108bfffffffffe3bddffffffffe00ea7400000007ffc57f000007e0000f00bffffe078000280
  | 2, 12 => 0xffffffffe00ea77fffffffffffbfdab2deff5800fa6c00001f807ffd62000007e1e00e077ff485fff803c06ffffffffffffffffffffff801fea2
  | 2, 13 => 0xfffff81fe000a77fffffff87e3bc0fffff81e0000a03fffffff87fffe2ffffffffff8ef77ffffe07f80029dffffffffe00ea77ffffe07f80029d
  | 2, 14 => 0xfffff81fe000a77ffffe078000280000007e0000e003ffffffff803a9dffffffffff8ef77ffffe078000280fc3f87fe1ffff8bffffe07f80029d
  | 2, 15 => 0xfc3f87fe1ffef83fffffff8003a80000000001ff158bffffe07ffe03ddfffffffe1ffff8bfffffffffe3bddfc3f87fe1ffff8bf0fe1ff8003a80
  | 3, 0 => 0x7e01fff58bffffe0787fc3e0fffffffe1ffff880000000780001dfffffffe1ffff8bffffe0787e03c0000007e01fff58bffffe078000280
  | 3, 1 => 0xffffffffff8ef77ffffe07801c6a2fffff81e0000a03ffffe0787e03c0fffff81e1c70e83fffffffffffffffc3f87fe1ffff8800000000000000
  | 3, 2 => 0x7e01fff58800000007ffc57ffffff81e0000a03fffffff87e3bc0fffffffe1f8ef03fffffffffe3bddfffffffe1ffff8800000000000000
  | 3, 3 => 0xfffff81e1ff0f83fffffff8003a80ffffffffe00ea77fffffff87e3bc000000001e000077fffffffffffbfdfffffffe1ffff880f01e000000000
  | 3, 4 => 0x1f80503ffffffff803a9dfffffffffc7eef7ffffe0787e03c0fffffffffffeff7fffffffff1fbbd000000001ff158bffffe078000280
  | 3, 5 => 0x54d210ea7ff159aacb7bc56003a99
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 426 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 426 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 426 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 426 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 51
  | 5 => 1667
  | 6 => 2987
  | 7 => 1798
  | 8 => 430
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfeaff14ff68ee29deeb2d65aed3861e8ebf18020eb72fdf1eb11c458e41b71e9e2e0fd47de2251d3dbeaaad8d2ee010cd1c224c5cffaa84bcfac1c40cce6f411cad30bd4c90455dcc4e93169bcc5c744a927e94c9889b71194c3eb37933ac35192d6751e8c4470e284089e848005e24a7c22b28a6b458b8668475667664d905b60908e1756f08e2f4c21386e495c103f48340d3046c58c153b4c28ed34d6fff72f93693f2a64f8a125ba3f5722903aed1832181c12a2b7aa0e5ecb160cb3d3bf07537a4b0596a86f02ee0910
  | 5, 0 => 0x84405e207f6173507ede7d107ea5285078bc8a507769964074202790711282706f565de06d6135a06b18bde067875d606351fec06228d900611d83f05f9df2605f54eda05b840260589e5af0546045b053f20f00502e9bc04f4b0ef04e95fa50494f0af048f94ef0471613f0434ebdd0426e87103e6f6c403be91f3039252bc0375a809035904400343e2aa033bec8e031c4cf80315ca8902ee80ab02e354b502af504f029928f3028866c402705fd90265417f0233b68702338443021405a8021074b101fe108f01f1d05801eb181701c979340178f5450170136c016feea701514a4e00df2f2600d8d9f4006c09ed004fa545003853ea002d2a710013c88f
  | 5, 1 => 0x10c64a88107e7041106bef971065461310478a76103b762a101cf202100f921b0ffe84460ff2cf5b0fe1e5c60fc80bf70fa760750f5360240f45870d0f1e85910f06da6b0eee9cde0e8ae7e90e85ca630e5210e80e4f03490e2135e90ddf8f460db7f4ab0db4fa5f0dae7d3f0d4988ef0d2fa83e0d2188ec0d17688c0cfaf7750ce415b30cc3b7810cb85dc30c7f57b40c76e2820c390c170b6d77ad0b5a13d50afbd61d0ae37f710ad338a50aa61dbe0a13f94509f7f0a909ddad5d09d0989f09c2175b0962deb6095f0b75095cfa0c094c222b0921fc6c08f543be08e822c708e62c5a08e61b3408e4464508a6e5210892e2c60876352a0856ac2b084efe15
  | 5, 2 => 0x1aa59c621aa47ad91a91ebbc1a6ce21e1a4e30141a3c32851a27e3f31a12e79a19fb657c19ded5cf19ca043a197fcda919452ad31917efdd1913be2e18e3fba018e2840a1897eb3418852c5617e3ad7517a81b0e17432c9e16d05d67168da218167fcd63165287dd15f6ce3715f47eb015e65afb15e313da15daf56615b79c3b15b201d315b1985e159b88a41550a956154e334b153d02941522d4dd1513224414fe7c0914b27b99147d2bcd145f9c7a1419028c140d82e814087c7b13c64ccb136cfcde1305130d12e704051282fef5126982de1268ed0d125ad55112219d6e11f6e79c117489dd115cac3e114fa6bf1106711b10dd229910d403d310d37f47
  | 5, 3 => 0x24682d3e245688e4244aa447242e811c241e523323f74c8623d3c39a22b6adfb229c28dd227d1730225d8a84222b688722166c2e21ee079521cae80021b3974a21af82bf21a456f32186d04b214b3ccb213e15ad2125a80a211df91220bbba6520a45626206b83061febab2a1fd4f6a51f2fbc061eb43ea81e95ad8b1e8b07de1e51fdda1e3d29fb1dc6afd61db6f8501db318751daec01a1d9f97db1d7f541e1d5cbb821d18c5761d08245a1cfb59b51cf48aff1cf133601cdb291d1cb6002d1ca34b891c7167a11c5f0ca11c24f8561bd46f941bb998a31b9fd8391b4f544a1b1a56ec1b1955271aec7abd1aec526f1aca7cff1ac6d7361ac24a011aabb542
  | 5, 4 => 0x2e3cf6282e2f4a702e2a7e272e2a352a2df9c2b72de2e58b2db6a4452da4725d2d4cd0bd2d0d356a2cdce97d2cbd5b6f2c73cdf82c15a2b82c0c499f2bf7998a2bf2ead92bea7e7e2bbfcc632ba8aa452b83f97a2b6c8a172b2cd1272aa94e152a79d5b12a3ebd062a1fc92429f586e829d1af73298bf91f28fcaf7228fa6cb728b4d90e28ab7591285c29682859a79a281d28532813579b27f4535b27e9b06a279ece65275802cc2753c11d2722a61c269bf62f263060352626f993261d646725fe30d5259851602589197525867389257a0dbf251e422924fd80a624f80f9324f4d48824f4b7f424deadb124ce938524ca43ed24a117c02486a7792469c25c
  | 5, 5 => 0x382a7e7937f6970537d8faf337c4d9c937b40c9837a33bcf37851f1f376506973734fa30371b8811370ef17236d19955366b6c123647c6a63626adf535fd5f7335be7ff735adabf9358b0ebf355320a23510b9fe34ea88b534d5064b34b13cfc344737e03406dd9f33ac2ed9338d1eae337399fe3347eba93337d8c632b02f0932a4945a31dbb5fe31d21c2431c2d93331b89c573186c1eb315cd0c1315544ef31140d9e30f9854230f8692a30f0885d3083d8d7304dc345304b13ff3044e3603026f9e5301c12f7300102fc2fe88b772fdca8392fcf9dfb2f9e3fb72f70cae92f47f59a2f19f6652f182d832f00b58b2ef7461d2e7f484f2e7e96942e72c7be
  | 5, 6 => 0x4110172e40fa4b8b40e1920e40cb5eac40b8d71a40b444da4085c678406f9124403992013fcdcd843fbc0b5a3fb228963fa75cbc3f9dc3863f524c6d3f1f41cc3ef4343c3ea0a2f23e998e3e3e79ffa23e4b4b3a3e16599f3da83e063d98599d3d8907813d7a3ae63d6c17313d61f61e3cfd22023cfd0f053cf638733cec36d73ce2040d3cb775e23c42e1643c3da8f13c3811743c369b9e3c01c78c3b985c3d3b518fec3b4e41c23b4995ac3b40e1533b3201a53b1b3b353afea2b63ac78a2a3ab3b39d3a7bcf3f3a7ab52b3a66e1bc3a332b1939a892b4396cc8ae3957324839517d69391e7c9f38c96c7738bbe0bb38b7d95438aeeec6387fd63138400388
  | 5, 7 => 0x4a699bce4a5f11a74a356adc4a2966ee4a27986d4a2601f34a215c324a0adaf8498c3b4c4957a2514934c70b491e29954875d9c84858a8be484e6858484a81c4484874b14840bdb747d6ead547cd91bc47c00b2347ba7b5e47a5b035477dc75e476675f3470c361c4697c6a1465633264628678046255b16460cdba546088dfd45f5b4cd45eb1e4c45badbd54563ff8c4547f78d4538d4ab4534f01b44b8712044afe9f444984ea144962f87447e32e0443a203243fdfc0243fceaa743e4c8d743d47b82438380af43601682435db93a4329c8124309630842756b39425dd7de423d4d534231e6484203b62941cd7d3241c37c544190e0bf4154d5a9413b55dc
  | 5, 8 => 0x541dc86b54143be253dbddeb53ce7f8153c0acd153aa20af53945f99537142d35346fa9d5330ed6152c376ad52c1ce6652ac766652a7685a528ed04f52872d745285e085526ddf3b5261b8c15229868752053be05202bd2751bc8c9451b2cc4e519af0c251940ad25193adff51760276514f5aa450d3726650bf511a50bf0aeb50644b93503d0ac8502341424fc4f8074fa43d204f2a4a944ee719024ed6e1ee4eb661994e7773804e61520b4e2d63104e2c25c64daa7dbf4d9364414d850fba4d5fcf134d3d695d4d09ed444ce938314cce1eb24caa18374c0c5c1c4ba9d3944b95016d4b90db054b7a1f854b69cf864ab88e3a4aa71e324a9c49764a8ac294
  | 5, 9 => 0x5deb8a675dbb5ca95d9f4f1b5d28653b5cf4d6485ce516a35cdf92715ccf7fa55ca2da2b5c96b9235c8c9d385c831af85c82693d5c71f4c35c4d74595c32e2fb5c08898a5be6b8345bda4f065bcf2b5c5bbdc4cb5ba350fd5b3dddc15b13948a5b06f79b5b0280185ae8e8ce5ad97b225ab47db65a8965195a862a0e5a5b99735a1f74395a1e08c359f2925859efc99e59e183f159dbf9cd59afe0a35938de6459134c26590eddc95900f0e1586da9b757a7c1b456ffe08c56e0477656bb4a7656b6fd90569e9d04564caf8156111aad55f8500f55b7d81555ac537d55a62d06557e87d754f151b454af4856548fa6e8548f999b548703495449efc5543b2aa5
  | 5, 10 => 0x68aa804e68313014680464746789e76b6779d31e675b996667443d956723463d6718177166d2b96f6688744f661a88656612e0a465d822dd65c4a35a65bbf6ec657777ec656b5a8b6560f38164e2f3fe64ab4beb6475795764658864643cdbe8640c0e1e640bc9e163e2c6d763d6a54b63815340635844176317cde66317191e6307697662de264362b8024a62908484626dac246262b8de625fee7f6225a1b061f34e3261eb42a061967e2961801f346140cc13612c30066128123860d2142960a63312609eeb776079b93d603f7afd5fbc6f005faee11f5fa96ecd5f90d7c35f6304f95f3c42fa5f02ef685ea152845e8d05885e8bc23d5e125ee05e0b21c5
  | 5, 11 => 0x712c7da57124fb1d70caaa2a70c3572b70a416fc708530957070343c6ff03c316feba06a6fa7c0d06f80584c6f77c1206f47c2296f3e662e6efe1e346ef751586e7c78226e758dd06e6251506e56217c6e51ebd56e3d64aa6e0b44a86e03d1556d9a20606d6cd31d6d6abe9e6d3ab75b6d10a2c16cb738d46c99a1af6c7c20f26c7884d36c0888286bffe58c6bdd7a8e6bd91c2c6bbd886b6bb8037b6ba767da6b6c9eb66b621e706b5061fe6b2fbb916b21d9f76b0fc83b6ae5d6b66adc14146acc18ac6ac31b446aabb1146a77a9b66a6289626a4f26616a231f506a1d6e5369d9f75069c097e569b72e99698d798a6904ef846904e1b068e3147568c3087f
  | 5, 12 => 0x7a6901f07a551b417a496cf979ec10fb79dc9d4079c87be679b99e4d7998215a797952a47930023978ce2ebe78ca5d8978bc60e37879913277f3c0c577e8bde5778e1c15778300c677611b86771a327b76b6384e7679ac71767912647665d5e47659a610760acaa575f3af4075dabd7e75d1b54e75c140b375a522997581f3df7545d82775437e1c7538b2427501971774f2fa2d74dc2c5d74d65685746320c97461110d744cbd977431f878740e67347409667973dca0c0738b1d3a73820269735f5b067351d7a1733be201733875bf7335109a72eb8ad472d7c86a72d1b2cf72af35a8727909e87253dd3a7245e8657221b37f71d2668371c7704d712f5246
  | 5, 13 => 0x866108ed8650c22186414ba6859eaad285695c0c8568c90c8527d15b84f867ea84ea366a84e8990b847e0dda84743c1084683774843be4b184392a27841625dd84106c4283beb8968373a0b1836a820c8318983a827aac6782589fd5824fa000820df30081ffcf4b819d4093817a953d815d260980f444a5807d15c6802a7ca07fec42797fe4f69f7fcd653a7f94c4517f17a1c17f16077e7f0e0bb87efe624f7ec36d297e3dc7127e39856b7e0fed3b7ddfbdde7dc6667c7d766e507d563d567d4f84c87ced78237cd9db197c93b4557c8957837c3f2e457c39f2597c0cb09b7be3bb6b7be02e8b7b9c6bcc7b7db71d7b28a8177b0dbfed7aef0f687ac645a1
  | 5, 14 => 0x8fcbedee8f83e7de8f7c7f4b8f7a3cd68f4167698ef4dc1d8eefdd858ede093b8eb97f5b8eb590e18ea954138e8e2e988e8213bb8e7be6108e6fa05e8e5448158e434da68dd4a86f8db75e278da1dc3e8d01b8438cf9d7718cc8b8b48cb6f3e48c8594ad8c5dcf208c574a9a8c43d4048c166dda8be2cf8f8b62e8108b5df52b8aebdcac8aa644c08a7c55aa8a2995c78a20ef2189ef2bd389de480d89db454b89cc8cc589aeab3b89804e1c89786e90893fe561892c06bb8911f15a890d7bab88a78cda887880f188318dbc882e0134882025d588178ec487f03dae87c3a538879d4a61874975c5872df5d286cf302c86b5fac78682f2b8867e8f27867d0158
  | 5, 15 => 0x99c5e25d99c504c499c26559999d63a499741c5d9973b24d996359d59929802598f5827c98d0111c98c2e7af986ebcdc9854fc72984957d097cf7282971e05ce96f13b8f96ebf96296b25c1396acd8a7966a04399634f1e296293ebe95a56d6f95a1ebe5958717fd9579b7d8956c80c994ca00fa94c56e6d9488e3969480faca94583bce942d4ea3942c7abd941fcbfe941e5b0e93bf42c0933409549312be7e930840e792ea851592dd263e92d7e89e92b6b54f9293e840928470df927fda3e9268cc87922cb86992260c0091fd65ec91dec9df91b09cde9199df109174537b914369f59136e8b79114c0b390ddc54590cf334790ba8c1090a64ab79045d33c
  | 5, 16 => 0xa72633c1a672adf7a6117daba6115447a61010f9a60189c2a5b2dfd2a5ae501ea4ce6326a4a52698a4531c31a44b36bca3cfaa77a39526dba373a44da3694755a3374922a33242d1a32b6b54a30569c0a2af76c9a24c8f1fa2492d29a1ee27a7a1c448a6a185d512a153c9dfa0fdf43ca0b830b5a0b24e13a0adb722a05d6e32a056479fa050773ba03c8f63a021c9dfa017aaab9fb57e719fb0b21d9f514d169f4f81b59eef7df69e784a019e41ad319e3bf4849e1210c69dd7c3f79dd405279da570799d0aa7529cdf253c9cb6d2cd9c901c419c5e98849c0f17519b6e91479b4cea829b4a0d2f9ad52a339a7ff39b9a13370799f6d17599e5e94a99e06ad6
  | 5, 17 => 0xb111ca58b0f6447cb0d09f5fb0c5b6e0b098193cb04d1640b04242e7b011c5a9b003a1f4afd05a98af9200cbaf4af3d3af0aa82aae70c7b8ae39c3caae333f7eae068c35adf9013ead9ac0bcad3de9c4acf6bf4dacea7da4acde9fecacd13730ac7ae182ac71e1b4ac6c26eeac59dae6ac563943ac3bdc51ac35e5a3ac2b1a22ac225f39abd637a1aba48361ab91d0d6ab8f0064ab6c624bab4e9e56ab3e96a5ab3acdb6ab1ba8a3ab0ad3e4aad72dadaacdbb5caa9fdaebaa8905e6aa6d81e3aa5c606caa5991f5aa494dbca9a0b8ada94b1bdca93c2cbea8e32d27a8cd1acba88165cda8691df0a8315f83a82aa71aa7b90305a7b30905a7934a5fa7507817
  | 5, 18 => 0xb9577ccfb9320097b904cdd9b8f9c910b8de0474b8bb90c8b8b72f6eb89b9dd0b87d640db860e616b83d9c17b8312ff7b7d05f6eb7b40338b7aad9acb760eb6bb72fd964b6de7f4db6daca5eb6b693f2b67c539ab664068fb6540b6ab6387b1db6274494b5df4745b5db885cb5998b16b5596343b4e22480b4c66019b4c5033ab4ad68e1b4a75d04b479fe02b46fab82b42e9eb6b41857fdb3e16ce3b3d9bc35b39aa407b37fd287b379bca1b3319614b325b11cb311a6ecb301bed3b2cf4165b2c9bf5db2b283acb29cb41eb265d62cb2655c0fb207d262b2009b75b1c56207b1c55022b1a5d187b17510f1b141d0dcb13ad981b137cfc1b12dc152b126592a
  | 5, 19 => 0xc4cdc4ecc4c38ffdc4bf9df2c4bcb216c4bc0885c4b36e1ec48631a3c481330bc47482c7c4698a94c44ad4e1c42936e7c4062f45c3d74483c2ad16e6c2aca90dc2705899c25a8bcbc20b7e05c1d91bbac1c9713bc1c62858c1b9d762c1b5ca0dc1aa6b76c1a62aaec1a2e492c1a0ac3cc17f9886c03b98eac0303021c01d7a4dbf81193abf7f9e59bece3b49beb7c549be61b116be5f225cbdbbb5eabdaf6fc4bda7e925bd51b0bdbd2cb784bd1089e1bcdd9881bcdb747cbcb0ed75bc6e19adbc47504dbc3e42a8bc3e19d8bc14483ebba95875bb7a062abb1df910bb054367bafa1e92bacfd5e9baca2902bac8345ebaa92479ba30227dba084f10ba03f017
  | 5, 20 => 0xccf58c3cccabdf97cc9a8c62cc87cdcccc6d0f28cc596159cc3823aecc003de2cbba9444cb47846ecb3cb444cb33a327cb23f113cb186d83cafcbfafcacbe191caa6fe64ca6678a9ca5890d6ca0a7e6ec9f8cba0c9c68c3cc9831d1ac9373d5ec925a995c8cec39ec8bb91fbc8a33507c8980125c84ba82ec83f049ec81c7a96c81709b0c80bf38dc7e28d06c7e03075c7dee40dc7b89a8cc78cff2fc789ca47c7849dcec763a842c72d9331c6f758f0c6ecdcd4c69dfef3c654cf9dc652c8c9c64d88d3c610af62c5d018d9c5bf3a7ec5bdcc60c59f2807c580f774c57cc20fc5770070c5435c71c53c5fc4c53b4d9ec51683f5c4f407e1c4f207a8c4d2da72
  | 5, 21 => 0xd73b4e47d6911e06d6874c7ad674cb77d6375a38d6311934d6168156d59d8478d598aeced57487a0d56a8097d556418dd529d6c6d525d494d521e18cd51bd7c4d4e0d73bd4dba26cd4c5e284d496d20dd463ead2d42b1b89d4281ca2d40afca9d40528f8d4040d60d403c276d36c21c9d354c5aed354b824d2abfce0d27e313ad250e680d24f0965d21c2680d1fc5af8d1d6c4b7d1d4b707d1356191d10abf70d0de4008d0c4c03bd0b267e3d01d5254d01d3a8cd01777f1d00d3064cfe6119acfa855b8cf5737e3cf3b04bece7146e3ce460a87ce2b8b16ce272d48ce04b6f0cdbd8eb1cdad84f6cd99ffe4cd80bb87cd8046a3cd3ed232cd2ec31dcd1a448e
  | 5, 22 => 0xe16208f5e151f629e14a4e67e1391151e1297c76e0f2a5f5e0f078f4e0d9a24ce06679f1e0409ebde0224d4de01a5b6ce0197c51dfedb5f2dfecc837df9d3203df81ccbedf3c1448df25c694df082579ded857b9decfdc4fdece46f4de9f19eade73cca0de7240cade6d518ade663085de5e7051de1a05eaddc2b509ddb1305adda14c34dd34c665dd240dcadd0283dcdcf3c8cedcdbdbc9dc980487dbbd7685dbba21bddb7e695cdb4bcd13db443558db40e676daaa20a4da969cbeda3078d7da284eb0d9ffdf8cd99a3adcd960fffdd930afc9d836f9e8d822565cd81afc85d7f98f24d7da82afd7d2369ed7bada97d7a89fdfd7861306d76a0c5fd73e8952
  | 5, 23 => 0xeb1300a0eacf2167eac1a8ecea9cfee9e9f3174ce9eb9035e9e8b0e7e9e81ec3e9dfdacce9d45142e9d3aaf8e9bcf7bfe9bae541e96b11bbe9658d89e9411274e93f59f5e93ef1e9e92c5502e9162050e91401f1e8a00ba6e86d27b4e85936c4e803c9c4e7f72bb2e7edfe98e7aac71ce756a5a8e708db8ae7070d82e6cc2f07e6bcf62be6a31fdee661f4e5e628431de60e82b3e604a9d2e5ce587fe5ba13bde5a3d48ae561cecee55afce9e522e0fbe52161fbe50b0306e5019b0ee4c1f181e4a1da81e3ee7823e3e2cc92e3c49504e3beb97ee3b2004be3aeb990e38a56c4e380edeae323c908e2cfac9ee21617bae1f1c3d4e1cd31d7e1b86f23e1678d27
  | 5, 24 => 0xf45f90cff406cd6bf3faa808f3efbe5ef3d81e3af3476a22f3393eabf2d2a5fbf2b5ea37f2a0837df28dbb2cf26ddd0ef26cca02f268b639f1f8a255f1ed3522f1db7891f1c30f63f1b5306ff1b35eb3f187a2bbf139af58f12d0d82f1045dedf0e90492f0e71cb1f077c3faf05b7e88f0457743f03a79fff03396e7f00cf6e0f0074e58f003b5ffeffb7dfeefd0e385efad91edefa38b53ef86b583ef134491edc371e1edc2857ded964741ed494604ed0e3286ed0ad357eceb83cfecd51944ec928b08ec3b4e93ec1890b4ec015575ebff3887ebf57ac5ebf55c15ebbad043eb7ca554eb6dc5adeb6bec60eb66e2d7eb441813eb436c5feb3c7ec9eb274d9c
  | 5, 25 => 0xfea9a6f4fe5f392dfe328e6dfdfbc928fde3614bfd920a07fd8e4f0bfd822074fd677041fd608365fd584cf5fd2eee29fcf27378fc8d63aafc8b2a35fc428168fc3183adfc088999fbd2fcd8fba8061cfb7e016dfb53f0b7faa7a2e8fa9784c2fa95a45ffa94e217fa8e20d8fa8abd71fa849976fa3dbc91f9fa8bfbf9f0b9b6f9bb508ef9b70ee7f9a986d0f99495c4f9840d9bf9834dcef975b145f97570b1f967c8bef938666ef908d083f8dccd6ef89efb6df83dfe93f7f064eff7d25c93f784b9c3f77b69daf74b2ce8f6f7112bf6a624a2f649f762f612cb13f5f03c31f5eeb62cf5a322a8f5590b96f54646e3f512372af4b6b330f4904468f46e498d
  | 5, 26 => 0xff1a753efeefb14afec892e4
  | 6, 0 => 0x5d843ec05bd4aa7057ba1ba0577ce0a0558cec70548b8b1053ac4ba04daf53004cf90f304bd6edd04ad838c048c24640444afcf0437107b043268780423d2b604104e8003df07ae03b907c7039d1a1d037d6abd036708dc0331e46b031c385d03191bba0312058903105c5802ffd07002fec5dc029a1cd2025d0df7025abdc5023e594802393dd30233844302295ee9020ff55001fc18a301ce4cfd01caa3e201ca6b9b0196cf570182ecdb0165a99a013c83240129a41b012678e10122c2ba011fadc7011865e801164f920115bd6c01089b4500dc063600c3935900a601ac009d3f6b0092d0de006f3cf00052f9e9004c63b10049d2460024039d0019fe00
  | 6, 1 => 0xaf37c800af07e300ae5613c0ac92eff0a7249570a5f26e30a5951610a3442dc0a26dd8f0a001d7109fa4f0909ebd07509dce3e009d9a6ee09d1c34d09a3317909a0ee14099eac13099c725c095f3522094d93c40932b6410925aa170923325b091d85fc091d6235091a279609194200090c1fd908fa0e0f08a98640085d1f69084405e20843e190083e5d5e083b3768082f5f76081dc83408183b590815622d0802af1607f6409f07f2277f07e822cd07aab3d907a854cc078ed96c0786281c073e8f9006e7ae3a06c6ce6d06ac9aa6068e0765068245cf066810450655667c0653bb1e0630b47a062f2784062f010406285f160606a7e305f9df2605e74d5c
  | 6, 2 => 0x10d37ca410ca89e910c4d47d10b0a5ab1096f192108fe769108d2ef0106cb07110478a76102a2264100cca7d0ff66b880ff5ac130ff3fa090fed9d020f7e87fa0f4b44350f31767f0f01a4ff0ed6c2c70eca53010eb602450e96f2eb0e863d970e85ca630e7df0b50e5ec6ec0e4e92fb0e343ecb0e0c78490e07a6940e04d86b0dfb8c8e0dee97fd0de256d20de1d2bb0dd350ad0dcc0bcf0d57d9450d4713e20d3df0360d3bfa7d0d3462170d1e076c0d17688c0cd3e63e0c9eacef0c29fe370c1d35db0c0d1b0a0bfdb6640bc737ec0bc35cb80bbd04370b986cf10b92f0ab0b7882bc0b61c3970b49776a0b421ae10b3a36540b38e7770afc86dc0af9cc52
  | 6, 3 => 0x1756b20717563cab1745c3b4172f40301716ce6817069b3416fb7ecd16fb06ae16e34c3d1675ab461652178f163adf011619d8f215ffbcad15f3736e15d5905d1585715d157910ea1573bf79156ef51a154ed0c315499a751548e64b15433d4e153c883b1511e59b1503efd114f761ae14e8280314e448ad14d661ca14d231be14cdcec714bb9d2a149b903a14761fe4147249a9144c9ada1428eab413d605cb13c414ff13a7cabb13810b82135f122e1352b10b12f7011412e679b812d5f09712c6228f12843040126982de125cd5f5125881861209909112062a6a11c8154011bd6478118ac071117e0fb31155ce1e115118581124156d111f756110eb73a8
  | 6, 4 => 0x1c707bd71c53c9931c527e601c3a424a1c2d22f41c2b15e21c1442061bcad8221b8aa3251b81de2b1b77c4921b4ee8f31b4985c11b416a781b3e049c1b3bba601b3307ed1afed4021af3a6dd1aed1ce81aecae971acb62d01abe45b51ab2653b1ab264321aace10f1aa99f2a1a93166a1a8ec3fb1a8ab94e1a87b4d41a8247c11a5d94531a5600211a4b54d01a1593141a09aefe19fb8f2e19cb99d419c11c3d19c0e90c19bd668d19a478be1977577a196a0f95194d40ae193b789b1918721a190492ac18f514d818d084f118c5e1c1188d1e81184c0200184b81da18485cc61845de4418276ca117e5927b17a12e9a1795def4177b2e3b1779b8881768572f
  | 6, 5 => 0x219b2bcb2199b5b72195cc5e218f1827218336422180937a217d3c592171f8c8216e33a1215c8721214ebaf8214095c6211375a721083ac720e6d0fa20d6e06420cc895720a4538320a24909209e25b62090b07a206062042051c51a2048f8bd202d405320009dc41ffd9fac1fef77711fd91b941fcd87e51fbe60801fb5e1391f5165431f236f811f0f02001f08d9231ed358ae1eb6fc781eb4d29e1eadeb421ea5eff81e95ad8b1e597c4c1e4354331e4259a31e3f2da01e308c581e13ff2c1e066e021e02c0b21dc5bc351dba0a7c1dafc3981dac9b8d1d9146751d7f4cda1d66b7701d3650b31d1101e11cef32921cb738551ca146af1c7eb2991c7e3893
  | 6, 6 => 0x280196e2280072b527f855ba27e9b06a27d3cb3c27b965cd27a8a39e276e594d2753c11d274a02f62721ccd6271bad5b270ca0c5270c5db726e6e67e26e26c0a269c307f2699321f26939b92262667842615c4e2260e379125ea22c125d3f58d25ba0ce425b02021259f769a2594cb09256e4ed1256e2f30256ca08b2564c952251ff37d251ee27424e6f23424b6fa582494a7522482372d244b9308244aa4472408e58823f7ef2c239fc76723854d67238304e8237774f823525eee234ce1572339b9e12328ab9323247034230dd81622e4c75d22e27ede22cfb97c22bd252c22afacab2281c4ee22638769220d8cad220c8d83220aaf5a21dd9ee521c4a0d1
  | 6, 7 => 0x2c6b993f2c5066482c4c50342c3bf5ca2c32b3ed2c257d122c2258c42c15a2b82bfda1702bedc5d12bcef7c22bcbfe9a2bbce5882b9fa3f12b7d3dcd2b7c2b642b76ef2c2b65c8c32b2c30272b2957062b26cc6a2b1ba2422af38f3e2ae90b372ac2ed1c2aa17d6f2aa168602a980ae42a89da492a88e4592a6cd20a2a6c91222a6913352a6826172a52f5ec2a29e9802a2841b52a24e02d2a1c31d62a06a80329f92b5529d6cea529c6208829c60beb2987088d2984180e29638ce12950ee3e2949db21291de36d29154da128e3e47828de486c28da452128d40ee128b9c9c728aa8cc52884ead128797d5a28605ff2285c29682808ec122808aa1d28042258
  | 6, 8 => 0x323126c7321e1cf231e0ce6031cb760f31c104ca31bfd3da31af8d0e318ee0e131793c17316e1da2315cd0c13118d2353109efe730edfbe430e6823530e4a8a630b32d8530ad53f2308a4d71307c6ef5307a3c23305b37cf302472113003f14f2ff2eade2fdcb5602f8d20442f74e1d52f6a19c32f1a02f02f1025592efdec5c2ef7461d2ef6dbff2ef1a8312eee73662edbcdb62eda8cd22ed82b142ed297232ebc875b2e8bf61f2e7f484f2e7d94492e4239462e3d47182e0a5b382daaeabe2daa10af2da2fb2e2d8d643a2d5f7e822d5266552d46a6c32d2e7dd12cd8a0f92cd3bb042ccd60192cac057f2c8723562c77781a2c73cdf82c7381fd2c6ef249
  | 6, 9 => 0x37d098f037c4d9c937a33bcf379a7acf379a01c83783c7ff3758cdc2373da1ba372824dd36fa609336f4f39036dbafa836c00bef36ae18223690fcc336760af83670b5f13660f21236395d10362bd38f362abd0e3626adf53615f00f360c18b535fad9fa35a316d0359def6d358582ed358301da357be7e0357be1a73579a5df352fcef5352727a13513f90e35038bc634fe99e334d5064b34b9a36934b3d524345e13d9345b62e7344856ae3423937e3409a4e33407789a3407757833c85b3d33ab1fcf33a1f8d9339927ba338b9f0d337a3cba336cee223345cfcc33344aa6331a07943310821532fc7e7c32f1705732e7801d32bd4a7f328c68ed32655d2f
  | 6, 10 => 0x3d2aac353d28d5d63d24a8ba3d177da23cfe8dda3cfd22023ce2c1c13cbacb083c93cdce3c878fef3c5eacf83c5a2d413c5823f33c2718123bf4934d3be5d8673be4cc313bda16fa3bcbdfd13bb613fb3b8702443b76b4693b6e0b0c3b67d2913b56a3813b4a37763b481b5d3b3fc31d3afea2b63af034b93aca21403a908fa53a8f8a0c3a2702483a23cbe23a0327d939ecf98539c7b61f39c08a0839afc18739ab031b39997e94398a61883971a236396e2f3a393d978d393ca17839393f663925fe3a392572a1390029f238daf6ac38d2852d38c8079538901b6238860432385ebc63384d2123381d549c38143597380ce80e3808cb063802730737f871ec
  | 6, 11 => 0x416bc0e2414130d441411c214104385c40fa4b8b40f4634f40f0c4a840ef3c0340e0171340c8f13b40bd448740b8d71a40a3b39840a304bd408d54a34080282c406f9124406903424063442e405e41764053d94e4048337b403a02e040399201400f7bcf4009148f3ff41f103ff2a2c23fe714103fca2da53fb228963f861a5d3f7d25fb3f6b2a0e3f6a1cf93f41a6313f32439a3f3001993efe3e423efb7fe93ebf30e23eaedb823e9101993e80a5e13e74a5633e6b7bd73e6413d23e5a75db3e3b19623e2e41a23e29bec23e24cf863e218d963e0c00813e06f0923dfbf31c3df6f2243de7f41f3dad8bfa3da69b643d8796253d6f9eaf3d6d12d93d3ce73a
  | 6, 12 => 0x475861a94709bd4a46f312a746de4bb846de1c7846ce2bff46bbaae8465f6204463f0d88462f963846143478460a7526460178bc45debe8845de723b45c96b7b45bb77ea45a73670458ed23a457137324567a8bb4548f7d0453635244535506744ffb60b44dc99bb44b5c62f449ca37b447c58154479d69244686d60445ba8874417931d441780d2441252e84411854a43fafd1d43e850c543d0df6843c1a8d243b4df8843a5ff1443a313c243718fa043601682435a7713434f17f4434dbc0a43329a9a42febc0342d97c4842cda5d44284df09427cd0bb4270012e426d06d842653bc4425bc8f04246d64141da815d41a5b2e74191a47b4188d689417080c5
  | 6, 13 => 0x4be259c64be19b2d4bcf7b794bb118464bad38f04ba983a84b95016d4b8432284b7caab04b7beb394b67c9564b6501b94b4ea2c44b48e15d4b2a2cbf4af110e34ae9d9124ae3de024ac7e3654abf34794ab88e3a4ab3c7464a8592a04a797d894a759e334a628c1f4a4b07464a2e366c4a12754c49f32f3249eed05f49d091c649adaed549870a68496db9114961e8d749226d2c49178960491194fe48facd0148f898f948e926de48e4733d48951220488a1366487a798d48766c38486b0da148666d674863fb6f486386bd484d47a74847bc7c484184a94832fd914824b8134819e03d481585c6480c23ec47d6ead547c6919f47a40fe247977ff0477dc75e
  | 6, 14 => 0x4fd411004fcbc2a94fca16334faf99d24f9b04844f8f65c94f83f1dc4f7129324f7017a04f58a3504f35ce444f1779a54ef3235c4edd1cc14ed472714ec5a3e44eaf7d114ea0d2a04e74dd7d4e62e6984e5ecf374e5737474e53e0994e4da15a4e244a6d4e0b38244df05b884def28434ddcd7604dd8c94e4dccf00f4dcb25544dad7eff4d980a744d8f49634d79e4744d784a984d5dd2034d57eea64d50a13f4d4706d94d3e6bac4d38d4fb4d27347a4d034dfc4d033a9f4d0034124cf9acb54cf4a2e44cc40eeb4cb94ac34cb70ff44c9eb05e4c976dab4c95892d4c8489b64c80e9134c7fdca94c62c7f24c5fca324c4209b04c4012cf4c237e734c0ea6ec
  | 6, 15 => 0x54c5591b54c48e7054acb40e54990dc154918ab154846da75463c633545aa20f5443976354415db2543f40c853ff40f653f8ba7253f8008b53bc1b2253b49cda5393de69537bb0785348013b533808465331544b532db15353204c635306af2e52f3924552e1092a52de6eec52cb67f952c7a63952ada11452891734526610b35259638f5215f9e05215987b51fd566f51fcb6ce51ec744551dd58f751bf036851be6ad751a7603051940ad2517de92b51775510513d2ffd513aedfc51003b3150fc1d8d50cb209950bff0ff50b3ee5650966af4509488c7508ab99c5089803f5041fbfe5027022e50246bf050190a5a5018bf9b4ff7df894fe2f77f4fd831b2
  | 6, 16 => 0x59eee7ba59e42eec59e2ae9f59dbf9cd59d9070b59b4e2f959afe0a3599c4768596a1a10593ae4125927b252591b49d85918327358f410f358bcfd2358a526b1589f2d9c588e3e3058645a9358547bcb582a86c2582029c5581e2f8257f881d957f603bc57e0e64e57beca9d57b50f7157a223ef578e9767577cfa695765e7e75751846f574237345737fc865733d76b57034e4e57010b3a56fbf2d856eddca756de17ca56ddf47f5699904d5694dfa15668f7e3564641ac5646314656126d8e560e38be560b164355fd771755ead21e55dff02a55c46ff655b5b15e558931865584a1365577cd69554736bf554176485514ac9254fd99a354f3f0b754f1c46e
  | 6, 17 => 0x5e8d02e55e6564675e49b5da5e46b5315e3cfe995e2fa92f5dfa0a6b5df956675dbeafca5daed40b5daea8ed5d8cb61a5d4e728b5d4abb535d47c07b5d448ae35d282ead5d241b0f5cf1af6c5ce516a35cdf92715ccc45ed5cb5ab6c5cae017d5c884dbe5c808a965c61d7565c5e26a35c5950f95c550f695c4d4fe65c16e3b85c15306a5bff8f245bf99e595bf62e6c5bf07f0f5bea78f15bdc79ef5ba199b85b6803805b586fcc5b55d6e85b456ffd5b2e9d1e5b248cfd5b2432275b23d0f75b1d74ac5ae7a3b95ae48dbe5acfc5c95abe2c475abafb6a5aabecd55aab0e965a94df215a5c0a245a52d99d5a4141f05a2cc3f45a1567d95a155a4f59eff8d9
  | 6, 18 => 0x64abdf9d64a35fe36482fdb7645893fd644ddce16411900c6402ccc663e4aff563c5def4639cab476390b8c4638e51ad63726603636b88146359b6776312f0076302db0562e4481562be7ffe6284d52f625d24146244c68461d5cf5e61c059d86199ddc86193b5f2618a6cc461870d57616ac2cf6150c922614e3b0e6146bfb4610a980660fa53d460e8f0db60dfb5ce60d0045660c7252360c081b760b267f160b249946099147b607be34c603df76b60334a0160244bd6600c5e00600afdb85ff151f45fe705fc5fd2cd675faae0665f9ca57e5f6918bc5f56fba85f48d7f35f45bbc85f3c42fa5f3220dd5f0f1b5a5ef79c135ec1d1415ea152845e8d0588
  | 6, 19 => 0x6887bbbf6882c5dd6879114e6878d5a3686f54ce6863770c684277836839459d682561e26807c2e767ff9a2e67ee181167ec71f067eb635c67ea1ea167bf8e2867bb5db467b3482067ae68de679d0d95678d010f67811a096773e3b2675b99666752232267327f1a672e4dab672911736715956d670326e166ff732866cb57c666c8a76266be18ed66b77c8d66b4b16866ad6a626697ceea66758ba966750f63664caae366424f0b663ea978662ea0d666212745661ba2f7661a88656610135665fcb67365c1899965b2589f65a10c1c659546d56591d874652df3b5652becf2651a48f665112e01650afb8965042a9c64e3b54964dcf95664c76fe864b18611
  | 6, 20 => 0x6d2b58bc6d1db5796d14d17f6cf8481a6ce375a96ccaf47c6cc888416cbca8ba6cb738d46ca844236c8fddcb6c8efaaa6c5f76396c55d0e46c5161756c3c6fb86c1216a96be800c26be204266bcba5316bc78a266bc2c8736bb8037b6bb329526ba9804d6ba02fdb6b97e9ef6b8293ac6b7f9ede6b3037766b27041c6b20d37f6b014a8b6afb5ab26af40a1c6ac9deeb6ac4ea206aaa7a016aa8fe466a8fef696a8a4d5b6a7f8f4b6a72a2766a2768d66a25e6206a00701769f5cd2669ef695f69daefa369d154e669cdc84769b0706069a5571c699d625c699a116b6991191f69904ec9698e617c6964c57169591ded6937bdac68edca4a68e17ce268b265ff
  | 6, 21 => 0x731c93c07300c07372fbf0be72c1f7a072ac82da72ab63fc72a07875728dd1ef727cabd572531a0d7252af04723b5ad87204ba3e71d4d97a71d3a2cb71bde52e71b924fc71a4c690719a673c7175ff8971715c24715a97777111cc2a70db8cfc70b3b9777094f36d708b405370818a3f707d99ea704f680e7049dea870479629701e68df6ffffc206fffb80a6fff94146fd6c27b6fce897c6fbc86506fa9de616f96ef8b6f84ef6c6f5e2fcc6f55a7b66f51df8e6f0ff2d06f0d85216f06ab756f02f7bc6ed5d8516ece0a8c6eb6c8276e8225b16e5b16946e4c06246e0ad45a6dce004e6db084a96daf4f636da310566d9e3d946d8e11306d8b35256d6abe9e
  | 6, 22 => 0x7881444b787c735d784995db7843608a78268f5a7826122c78185ebf780aaa8477fe121977d6788777af0d297761b460775c3faf773866257723d5177722fa01771cc99177171f05770a17277706196e7702051377006d5b76ebbba376d3092876c4582a76b8be94769e2605768091897679aa9976747773766aea89765dea6676521dc8761421ba76132ddb75e52ed475d9248f75d5ee2975cc6d4d75c8bdbd757f2388756625c575437e1c7506d25f74fc0fa574f2fa2d74eec3bf74bfe2677492a307748a8c63745fb689745880e0743299b87421e2c8741fa0c773cb0eba73c657de738847aa7383237273741d737364c22073532d337344114073411d13
  | 6, 23 => 0x7f2823a17f13a7db7f046bc67ef287a47eda76e17ec753ba7e99d9a97e5de2fd7e455bee7e2ef3027def38eb7dc513917d9ff7407d73f39d7d47f5177d451e577d3dbd4d7d3c34b77d2ebf627d13fd257d0a998d7ceb2eb57cc366fb7cb0de5c7caf58577ca2b3c17c96279b7c63c4d37c19adc17be9b1797bd2d9557bcc9cb17bcb94537ba641577b841a0d7b7db47a7b7c1d417b6846b47b50e6937b26442e7b0b0ef87b096f307a98c0657a7ab79c7a4aab4d7a080c4d79f9c2e679ed3ba97985f83579831f14796acdfb796381dd796234ee794e5d5779356a12793469487919ebae791550be790a75997908fec278fe9dfd78df1190789c1abc788cfedf
  | 6, 24 => 0x83f6b83383c18f5e8395eb44838e0b5c8375a10a836abf84834e05d58345238c83351d528331018b83308d8982f225d882e5d4bc82e4ddf382c92bc482bf8bf58296c90682713038824fe5e9823ea3988216d3a8821203ed8209c70681dbfb6081c32b24819625258190d21f8186a3a881754c43816845138159cc36814d559581453ba1813cd4d981241a48811b803d810e799180fe5ebc80e630fb80c572b980c38dd780a9de14808d91878063ae6f805e1a9b8044afc6803db1868016e8267ff908997ff3e1a57ff3d24b7ff215107fea7edb7fe3cfba7fe05b9a7fb221bd7fb1fb047fb112857fa3cad27f918c647f7a8b0b7f729a437f7202da7f432ee6
  | 6, 25 => 0x88d956c188c2a9d188b2728388a6c52b8883a781887880f1886fc472886b969f8830b597881a6cba87f7663987eab91587cb6a4487ac1b3187ab5b5d87a74f6687a662a887947c0d87900c9b87813c60876eae7d876e0dc5875f5b378708cb6a8706aa2e8706445586ff6e3e86e3abea86d1570486c8e22486c2c4ec86be79dc868dead28680debd866108ed8650c2218627c07a86172107861312da85e058b385d2866e85b05375858969b7856a491f855bb7f9855428a1853577b6852c7f978520baf58519d3fd851547628508762484f599a884f3309884eeb34984ee12b384c9aba784b03fbd84a4037684a2d6f4845551008440d2978423f79383fd23a2
  | 6, 26 => 0x8f0d847d8f04a80d8ee0b8dd8ed5579e8ed26eaa8eb6b9608eae84f78ea5dbeb8e5773e38e3d27768e2091fe8df661198dec08718d6c01208d69b48f8d5982778d35f3868d0bfab88c97a1cc8c85259a8c7960ea8c78e2518c7227d68c577db88c4a87da8c3584ab8bea60388bde55c78bc606e88bc586c28bad43fa8b8a53f98b8474438b7c27a48b7145b08b5b6c688b50371a8ae78a9c8ae25c178ad970a68aabccfc8aa602188a9c0f0d8a845d3f8a80e0208a7a92af8a6d506b8a619f588a25a7df8a2467768a22133b8a19a66b8a10f17e89e075a889dcef2389bd87038978d0d7896ff27a89653728895d18c2892c06bb892662978918115c88ddef06
  | 6, 27 => 0x956f85b49555f328954242ba950fa57494d24b8a94a031719497fdfa9460638a9450080d944e0e6d941e5b0e941e586b93a9702993a4b7de939cb4fc93930895938459ac9332751b92f9ae4292e13d7092b5709592874eef927f89d492636433924218d391fd121791f770b291e963e691dea56c91da5e51918ffe9b91695904913435b09129efb09128c50291276de290f9590690bf8e5e90ba8c1090afbbea90872c1590802ce8907669e69069cdf3904975b9903bd267903b52049030051590218765901d1b378ffe85a48feb6c898fd95e2f8fb447328fae6ed18fa8c4f28f9ae42f8f9657708f8064768f6e00a18f67874c8f3123348f2b37388f174e56
  | 6, 28 => 0x9ae4c2049aa45cb59a86eef69a86629f9a58369f9a46aaa09a34b5699a2a97099a034bb699f635fd99dd04b499cc10f999c7df3d99a41b9e999ce4579983f77e997c1ac0996a9e87994ad8f1992a25099924a80799223cce98fcdd9a98f9d8ec98f6ad2a98e23f9998da50f49878baba9872147b9858b299984448d5983628b69808d20e97eef11d97c50c6597a6fe9397a2a15697989b7b979421729780e76997678974973a4c0a973522cd97105da897082ca196f7fb7296d5f33e96cc909a96b4f9be96b403aa96b0abd39699c600966802a0966098cb964bbefa961d81b09619c8f9960d38d295ebbaa395e1de7e95df09cc95a56d6f95907116958ba26f
  | 6, 29 => 0xa0261fb6a023ddb5a01bf311a008139b9ff54d489fd892089fa2b79e9f761d619f6faca39f5f1dcd9f55e59b9f5158669f48fcaa9f415e359f0db6649ef6b63e9ef4743d9eefdd7e9ed876a59ec79bd89ec5124e9eb3dcb99e887e6b9e7b72419e72d2689e68bd399e2d8fae9e23de419e1911459e03df319e03cec99df4cc929de3181d9da2cc939d99ce0c9d90ff929d5bed289d5977bc9d50e3ae9d4c000f9d3413089d2e2f2c9d132a089cfe1cf69cc053479ca3b6059c9e5aee9c723a899c6b3ca09c5d62639c4f6e739c42a4139c114b819c0483129bfda4bf9bbe80479bb2aaee9bb1b6b49b8965189b62e1a19b5d02ad9b47a7459b1312d19af8786c
  | 6, 30 => 0xa5dbf08fa5da4b30a5d075d7a5cae84aa5c72ec4a5aa3369a5a5cb31a59d52a0a55fdf02a54f84a3a54f71b2a51a1b7ba50b6f39a4d2ee40a4b2baf1a4875201a473baa0a471edf5a46be514a46b8d93a460e6f7a4576d29a4529eafa4508ccda3cc68fea3c21e5fa3beca6ba3a664e0a386758ea372b8dfa363edb4a35829c8a34f2fdca3397746a3148196a2e10c3fa2b54928a2a7e149a29d5f71a259ddc7a21d4c74a20b6c75a20705aea2030598a1f0cbbfa1d180e3a1cdc53ea1a3b53da16a3782a14e5d85a1432150a13f843da0fc078ca0de8303a0cc6b3da0c360a7a0bfd8c1a0b8e932a096b88aa092a011a07e01b6a0710217a06fc1eea05f50cb
  | 6, 31 => 0xaa827421aa802cd3aa6f31adaa595732aa2d2622aa091c24a9c4e3f7a9bb6c6da9b361f8a97d9905a97158d4a96eed6ea96dbc16a96968b8a93db95ba93d576ca9302625a917b55ea90961e2a8cf075ca8bd8f81a88b8a2ba88b5c0ca88abee6a87024eaa86b1a9da8513e65a84eb9c0a849c0e7a831cdfba8311517a827d0fea80bdef6a8034971a7eb2e8aa7e64a35a7b30f41a79eba7ea7945e56a785439ba782d2fea76692b0a741f33da72633c1a714bf13a7113af8a6f9b4e0a6f8a7b1a6ebecfda6e259bda6c37c7ea6af5406a6992bbea6844ed0a67d92b3a65ab5d7a659f665a657fb27a64a6684a6311442a61c95d9a5f05e31a5e5af93a5dc7c21
  | 6, 32 => 0xb0b62913b0a4b11db09c647eb09b5804b092519eb08ee0a0b081f93eb042982fb01c39caafe3438daf6c17bcaf6b81bbaf5ffe05af595741af4577d1af1a8168aeec0590aed3f9c6aeb4f586ae98a25aae9140c5ae7b6d7bae6e3a44ae6bcfd5ae5036eaae4deb18ae48970cae2db885ae1b1096ae0dc8e3ae0a6a14ae07711aade48adeadd4b610ad9d0d4ead9ba66ead924f30ad8c53a8ad8844c3ad81aed7ad5c985aad5bbb25ad5ae390ad4062afad2d17eaad16b1b0acf10260ace79bbeacbed300aca37de8ac557252ac2ddccaaba48361ab83bf01ab746454ab697a4fab61b9ebab2a6002ab28cf69ab197853aaef2347aab8cdbcaa98f477aa94ecc0
  | 6, 33 => 0xb5ef7021b5da9890b5c0db29b58c1c94b585336bb5696c4fb55f3fb9b556bb96b5453f9bb5437743b53f38bfb53b204fb52f3be8b50be091b4ff7872b4f99b09b4f97215b4efec9bb4eb2052b4e297b4b4d61340b4bb2109b4a387b6b4774670b462c7b5b45a46a2b45576a5b42e95a4b40c20adb3fbe3f7b3dd4916b3da26aeb3cc835db3c885c5b3bb8255b3a2d0cfb3968eddb392390fb3865482b37c5a4cb3319614b30b4e1fb302d9b3b2cc048db28c44a4b28b798ab2545b7fb24b53ceb1f27fb8b1f07e33b1e8f58eb1e54fa8b1e110bcb1c55022b1bc5307b1a8b5a4b17a68a5b158aa13b118480cb1030c69b0e06b4fb0c97134b0bfebb5b0b799b4
  | 6, 34 => 0xbce5c403bccdaa5abc6e4e24bc6a42dcbc687314bc4bb0eabc260760bbe767d3bbe525d2bbe13cd9bbb65a32bba65563bba5f492bb8fa2a2bb7fdee0bb63ffbbbb528868bb24bc8abafae71dbab756e6baab2983baa0cbffba9f82bcba3cba5eba088dd4b9f73454b9e6a686b9e49550b9e19d4eb9653685b95f2bccb9404b61b9213b58b8f7674bb8df7f9ab8df09c3b8a779beb89a935eb892be4fb88c1b67b8839c88b88112fdb8793e82b8763379b824a28db80574d5b7f72a6ab7b4df4bb7b4251ab769f6a1b7638299b75480aab75397acb72fd6c1b72227a5b6f27680b6b15b2eb68ca31bb676999cb653bb7eb647aabcb6437b4eb6422c33b6316d14
  | 6, 35 => 0xc2709c23c1f2a3d0c1a830afc191bdf4c1882c55c187c8cdc17bb5bec17b453cc1711272c16fab4dc16dca80c156dc48c12783e7c11dc591c1164452c1064ae8c0e799fdc0e1237cc0ccb756c0c71fd9c0c4937cc0b87094c08f9ffbc073b19dc06ea7ccc0626204c018b546c0077347bff38061bff2f4debfe5f4eebfc9b9bdbf787b7fbf701498bf6f90f1bf6ec646bf53ed7dbf4c69a4bf370ec7bf238890bf00a5b3bef5f021bee50861bebd2131bea64266be9e06d9be7e9694be7a1e30be63ddfabe5705c4be4b2465be14fd07be01dffebde868cabdaf6fc4bd6b156abd607383bd5d6d30bd5cbfcabd4ba916bd3ea4e3bd345ea7bd2c0e3dbd1291e6
  | 6, 36 => 0xc7dce584c7bd9c4bc774e705c76f18ccc75fe342c7585b3dc74d04f5c72ea1c2c728e374c71b0279c70e6481c6faae8ac6fa342cc6ed36d3c6cb4c8dc6bacb3cc691d2dac68922f1c6468520c6459e5cc643b2adc6433f0cc61b8355c61aaeecc618819bc5e90976c5d734e5c5d0cac1c5b2dcebc5a38b6fc59d45edc57cc20fc576d9d3c570a073c56d8b80c55a3069c541b8fdc4d6fbcac4c103a6c46fbe8fc4696c32c4467f3ec4395f14c435c9c8c4229849c3cda7fbc3cc87e1c3bf0e25c3acd902c3a2a638c36f6779c355d7b3c3472c1cc3441b1bc3426ca8c33e3bdac335caf1c3299ebac2f8b39fc2eff40cc2cbcc55c2ca619bc2bf2461c2a7460a
  | 6, 37 => 0xcd02966fccefc9f2cce7b723cce5fd41ccd99029ccb53b92cc92375bcc7b7e00cc76c970cc508d12cc394e5ccc03e04ccbf192e9cbecfc61cbdcb725cbdc7fa5cbdbbd3fcbaed736cbaeb3ffcba0e5c1cb89eda4cb83cb85cb595c47cb4ab0b0cb3ed50bcb21c69ccb14ac26cb089c4fcb017b58caf378a0cae3457bca91fb99ca7d053dca4f3f15ca41f381ca369adeca1e5b65ca1de8e1ca139d8bca05e774ca024e8ec9f47878c9f30df1c9ca0533c9c82d91c9c20ec2c9aed0eec976a1f9c96cb1bfc96c6183c91bd6d6c90d7e8bc90d4145c8fc4d16c8fadc40c8e8331ec8d57822c8c45854c88e1f5dc84ba82ec83ba221c8244a1dc7f60fd4c7f34f44
  | 6, 38 => 0xd321037fd31830bad3076e8bd2c56facd2b28c0ad27a1df4d2517d30d22fb074d22ec85dd1f7fd0cd1de8212d1cf6918d194eb0bd18c63c8d175665bd167c05dd1356191d12a3df9d129373cd0f46501d0ca9cc4d09072cad08999dcd06edb30d0568063d04cdd77d00d3064cffe1edecfe98c25cfdbf827cfd130f5cfc77941cfa96f34cf999b4ccf6e5a3acf41aafdcf377e67cf2e39ddcf1a712bcefbf40dceeb3114cead049cce9d2723ce9219b0ce7ef8face7b1d89ce75a5b6ce665260ce388983ce2d640bce1fa106ce0a1040ce036a01ce035c6ccdd59e5bcdd16855cdcf2af7cd9f3924cd8046a3cd711014cd580282cd3843c9cd14d0dacd0b6b64
  | 6, 39 => 0xd9708b79d96059bcd956069ed947cf9fd93e56bbd926e5a9d924acbfd91d68c3d90f375cd8f57ba3d88d1e70d88a4c98d8507d35d82047a7d81d5ee7d80ad06cd7f0ab90d7ef7e3fd7aea1fad7861306d775c893d76b90a8d7301798d71b4a2ed71503e8d6d90af0d69466abd67725cdd6626308d65772d6d6512e47d645edb8d63884e6d6320732d626663cd6011774d5f2210ad5cbed6cd584ff1cd56d531ad5563de5d54fd446d4ee053bd4e9f687d4b8f8a9d4880bc4d485c9c3d47c4e34d47c23c6d477c16ad4602031d45aa836d454066cd445b1e5d4444941d3bee534d3baf455d3b0b955d3a9da5cd396743ed392086ad38c0cafd37f5438d3487b57
  | 6, 40 => 0xdfbf5a23df918e7ddf91739adf8679dddf831de8df805642df785628df56397ddf3a8c50df339c2cdf0042f4defa5052dee9c31cdee4ca5edee0f423dedd1ce8de61d191de3e7a0eddcf5d5fddc7b698ddc32b15dda4efa3dd9edbaddd719944dd60fca4dd113f6edcf8603bdca2a049dca1ef3cdc7b45fedc793616dc787a40dc4b6a70dc456cc0dc2b8c26dbde583cdbc269c8dbb1f3dfdba1d552db89bd4adb8381bedb6fea81db65c2c6db1a88a0db06850adafb1ef1da90af42da814efcda76f870da65ff00da5501c4da4d83f7da46e67ada284564da1cef81da079cc8d9de133cd9d696d7d9d4ac0fd9d2edacd9a10433d98fe85cd98418d8d9827091
  | 6, 41 => 0xe48129a3e47d5b16e47bfed4e473f93ce44b7d65e43a9cd7e4324afbe42aef68e41b659ee3fedd4be3fd255be3c96cf6e3c94dc2e3b57873e3aeb990e3870652e381edf0e379bcf2e375e064e35ae7f7e3575b4ee3430b68e33296eee323a4b6e31da92ee2fbc8fbe2f3cdb1e2c92bb5e2c1c711e2abd727e2a75a5fe29a302ae29433d6e283d681e265094ae260d000e24a6b0ee2359325e2207415e1fb5aabe1db954de1d0e90fe18578e2e13a163be13821f0e1267b5de10c76e6e0e9c14be0e57f6ee0e44ddae0be5990e0b33483e0b06bc9e097a6eee08205a8e0621de8e024c3ffe024103ce023cc3be01c6794e0008733dfffd062dfedaf08dfc41e5a
  | 6, 42 => 0xe8f0752ce8cedd1be8b3f05de8b1feade8abe4cbe8a3487de89b2b82e8628a99e83466afe822fe90e81bbda3e7e8b463e7de6ae4e7a061e0e79c73dee75f8da2e756a5a8e754c0bce74da88de74ceb97e7494ec2e74513a2e732a516e73109aee7305c97e7258f83e71b9c96e7144973e70df40fe705f4b6e7022f91e7001d28e6c70dcce6c180b9e6a85ce1e695db93e67d112be65d6da3e65bc475e6293a90e620a6b6e60983dbe5f17cc8e5f107cee5bb3e6be5aa64dae57cca58e57301f8e569d2dde554510de54da7b3e534aeb3e52fbb4ce52df9dce52da00fe5210fb5e50beaf8e4cdf7d7e4cbc3f0e4c9d7a5e4c06defe4a624dde48a312ce4843d8e
  | 6, 43 => 0xef6b2279ef406dc5ef3e25bbef2ecf35ef2e621aef055686eefe1ef5eec19abcee9d7406ee1c87efee18d370ede73bf5edc371e1ed9771efed935b9aed804eeced5e901eed5792e6ed36ae78ecfb4c27ecf06f68ece4ed32ecb94519ecaa0721eca8d443ec98c508ec904c4fec854585ec4b7abdec4833a6ec32df74ec2bfcb6ec232fb7ec07ef22ec0703c7ebe70cafebce5c11ebcb36ceebbd6572eb8d523deb6faa8feb6dc5adeb361b82eb12fdfdeb10f383eafe7d83eaccb049eab7a337eab22b97ea73ed3aea5361cde9f3174ce9ef5726e9dfdacce9d87011e9d3aaf8e9cd32dde9bfeb2ae954259ee93e8a12e92e4e4fe929fff1e92090aae90ddd6c
  | 6, 44 => 0xf4765de7f46c7090f467d5cff44e76b7f42d7548f40b73b6f3f71aaef3bf98b8f3bd63fdf3a94cb1f3664761f35a43daf3476a22f33cc31df32bffecf318ac8df3049c35f2f8b487f2f54dd6f2baaf05f2a498c7f2a15e93f29d7ecff29a530df2680a05f2637d75f25effe0f22f12bdf22d40e1f22cd0bcf22adf0af1f9cd03f1f05dbcf1e8a331f1c108d9f1a678e1f1a0440ef183bd6ff172925ff1605e97f1464739f11b8e96f11b3dd2f1116200f10b2f57f10adaf9f101a957f0e3c17bf0c7962cf09a997bf079fa51f06808ccf0671646f053e001f04e1bb5f03d6be3f0043eaef0038143effcf56defcc9bf3efc53f3cefa42c1aef86b583ef74e51b
  | 6, 45 => 0xfa96983efa60c3b3fa609e14fa5864adfa316427fa1e710efa05f8c4fa011415f9e090a5f9c71f4ef9bb508ef9b70ee7f9885258f95efd81f9147f65f912cafef91295caf8fdcb5df8e255aaf8d9aba5f8d881a2f8c2a7d3f8abf192f8907973f8888026f81b5d85f7f693f7f7eff471f7efd692f7da29b9f7c78424f7a7b0aef7998a1af7974819f78bbde4f72feb90f72398c0f70db80ef70286a8f6ff930bf6e929b9f6c6f744f6bafaaef6ac4295f6aaec6ef67cf423f62eac19f5e649f6f5d2a4bdf5be60abf598c8cdf562262af55b177af54d9b4cf5362ffbf517ffe7f5123487f4fe06d5f4e54303f4cbe6d3f4c47380f4915a69f48adc50f47c3ea2
  | 6, 46 => 0xfffa188bffd34907ffc9e72dffc7182bff82a388ff1d09ecfee8a8aefee429a6fee2762afed0775bfe7c83e2fe70673ffe62438afe44bfcafe34a096fddad4a6fd9f3fdffd9353bcfd76da79fd726d56fd708e2afd39b48ffcd407a9fccc0c5ffcc9d3f3fca7b326fc42960afc20ca13fbd7daa6fbd49492fbc23942fbbed0f8fbb0ad43fba8061cfb9471a2fb7bf52ffb552caffb52fd31fb23c2f4fb0820c9faf9d9bafad5a301facb6f43
  | 7, 0 => 0x88669570883b66b087d456408359101080df7c007fd770407e718ab07cf1bbc07c4122a07983db60773fb5707609fd4074e33b2073325e0071ebcc606d133fa06b4747606a471e50674bcee0672c3e80671b4b005f7aa9205f76b1105da15a005d44a0605b8ad5a05b329cf05ab6a7705a6943005a43f9e05a102cd050caf6c04477eef041c8a42041660d70405c082040130fd03fe5f7803fcd6e203ef618d03ad58cf039d177a037ef4b2036355ec0342ee7a0342cbb50341bcb402d37a3b028c367e02828f6e0244bc38023e56a5023cbf6c01d94fd2016d7b8200be1df10085ffa0005018a90040134f00354fbc00242408001c45a10010041b0002b11e
  | 7, 1 => 0x10dc488110c7913810873aff107e292e10391595101dbaed0fe704c20fd8b3870fbd81990fb172a50f687f0b0f4449ac0f20cd670ed4b88e0e6bfd880e5ec6ec0e41de8b0e2eaff00dd23b870dc96d950dbbbcde0daeef0b0da44e150d609d650d4b6ee40d4180e80d0fc4000ce474970cdf040e0ccfc4db0caf282a0c76e2820c2225300bf1fbec0be15d200baeb4de0b9552ba0b7770420b70e1e80b68f6050b619aaf0b0603e90af6227c0a9cd3050a9b0ce70a8231890a61674a0a5db90d0a4ff8260a38ebc80a3643350a3159330a1c88f40a05c5b709a5801e095537f90931d263090b2c30090422d808e98a9c08d775d308d2a61808cdc9ff08a606f0
  | 7, 2 => 0x17ecd99c17daebdf177ed454177b2e3b176fb0651769b9701747ce401740cf131731a7ef172a701e1718532a16fc749216e93f8616e4b30816ddbd62168080831674e95d166f10fc1656f99b1621e63115f1c55f15e149c415bf0bfb159e41e5156f272215665d44155e2126155737d0154ef37815499a7514f4acfd14e7f92b14e66fb214dedea314c8626d14b7034414a0a2d81410a82113f695b113c0319913a6654e137cb4c9135843f71357233a1345c7c513422bc313422a8c1332ca011324b01e13237ad813185e1513181fe312ee61b212e4438b128628ed12854d6e1280b1f612805c6a12483542121c6109121c0e93119a12d11158bc8d11360b0f
  | 7, 3 => 0x204499a9202b40b2201041991fe54a321fcef5c61fc819cc1fb4d60b1f90ec081edef9701edb94fd1ed2e8601ea89fbe1e8801441e593da61e32d2a41e093b6c1df5c4f81de4ce581dca328c1da8f3b71da1c6791d913c231d88e7511d828b091d714dfe1d1a31a91d13364d1cf485621ce7c0fe1c1695531c02e4e51bd52aad1ba793a81b8bd5a31b88df591b5aa7ce1b298dd21b2105b51ac83fb51a8b3fe01a7337fe1a5d57271a1ab0d41a1851fd1a0a201f19c812e719b3ae6b19ab192a19a5df4a199885b219969ac11947f11a1937da0219232905191c88071917578818fc4ac618c9898b18bdb44218b812dd18b26e221813ab01180cbd0517f4d7db
  | 7, 4 => 0x27591a1a2731a44227183cec26f679a126e6c1e126c8b5c626c840ca26a8038926716826265ef7f126144d3626099ed52602006025fd7cc625e941ca25b7586925a22a7f259918d0258b9986255eaa5025492096253c146c24de429724ca727024c4815c24bc32c924b52e1b24b2ec1a24974d61245a7037241a19e72408e58823f4b53323dff6a623bebf2123b05c122380f5722371f15e231e048e230a859222e36ade22bf7cb922b0f35f22a39c5a229c817822971076224a0743222b0791222383cc221bd69121c7f0002164fee0214704ca214525f52118d8ca20ffcf5a20b7d74b20b6d82820a373b7208cb324208715aa20805a1c2051b98a204cfb9c
  | 7, 5 => 0x2cfceecc2ce1c72b2cbfb75d2cbf26472c9c92ba2c9aed5b2c87d0ef2c8637172c5df4cb2c5458812c16b4d62c11e1632bcb8a6b2bc312f32b8e85242b528ae32b3e626b2b3290202b2189222b180f542b112ef82b0e49bd2aff1c0f2ae6ef722add87812ad101ba2a9821c22a980ae42a9043e72a7f6c962a5f79ad2a5af2ea2a5a95a02a335b0a2a18cbf32a10a58429ff93fd29fe1aad29fa197129ebd86a29d523c129cec59529cdc066296883742959a0af294b05cf2920d6ee28e9a04528d944a128d0eb4928cd630528cc0ea028c7a7d928c3a7c328acf73c2871e97b285c682328508030281c432427d27a5a27b5d8e22794709c27872db9275f672e
  | 7, 6 => 0x349ec4d4347251f23465f32b344c3214341c5d5033cf620d33b9640333b8069c333fecef333b5e2d333752493330131b3311ce5132d4864e32aa1efb3293c87b328aacd03247800a3244612c3235067f31f4231831eb022d31da1a7e31b52cbf3191955b316e3c8731558eeb3135a5ca312efe5b312d295b30d59b5730cc38d730b8a9cb306461c7302f8f99302c87ea302a0ae3301ff871300372b92ff888b42ff0c8502fd4ace72fca040d2f7e31ac2f7c7bea2f4bfe372f205a4b2ef9e3c82ef590472ef501342ed106232eab881d2e56b2672e28a2bd2e1f778a2dcfba842dba570b2d7eac952d7932f72d7241802d5e9a382d1a98902d189d522d0b08af
  | 7, 7 => 0x3c05e1c63c026b2a3bfbc27a3bc01a9d3bbb8b303b96b56b3b8d86f83b538f803a91810a3a90608a3a8e31643a8927f03a7c24803a6372fa3a57310839feb41439efa32739e790b339c9933e3992868339925444396084a9394ce6cf394c1bb53914fdaa38e27ed338b7381e38a997b938a5f1d3387cf532383ffab6382e8b053809d1e037dfeac3378a135f37808de0376b9c27374f82cb3741f84c373b4d96371be0213705812c36f914db36f64b1d36cc8fb136a3e5b8368845d53622fc1e3620a03035db239335c06a3035a411d635823129353f36783532e67c35260c00350e8d43350939373502d3083500736034e22c1634dbb2c134c8134534a23264
  | 7, 8 => 0x43ff470e437f917b4363910d432ae50742f9159c42c7653f42b1834f42a809fe4276fc5d4266f78e425044cd42386f6641fa23cf41eec1fc41a5d8d84177f911413ca6b141166cf340fd5c8940fa4b8b40eb14fc40dbcbde40babcb240ba3bb340b7d67f40b04b79407b21bb40437f4a3fe1dd833fd8ec833fb809763fb353443fa021c53f9fabee3f5b35893f5618033f36e8fe3f19f54a3f120aec3ed3612f3ec4b5983e6d7d883e2a98cc3e294fff3e2424c43e19f81b3e1439d73dccbcab3db318ab3d9a70b73d82fb2c3d71fd593d6e98473d4d45463d084ce73ce213743cd4bdc43cc5d5be3c92bba03c7bdb083c7b29853c6977bf3c4f7d0a3c1fe1e4
  | 7, 9 => 0x4afc9a304ab507e34a8e4a264a7fb0504a477bf64a3009a44a2198354a07ce474a04c69849f8371f49f66d1c49f3dd0149c58c3f498b03c6497fc68c492a2f2d4912bfac489636af488e0acc4884aee5483be7674831b49d4824220047e7fb0b47de67bc479349764787c204477912bf475adaba474de2d4473a6d924730b72147308869472f49f746dcf22d46d957714697f60b469235a2460741f345f085d245e52d8c45e12de845da43c845d5b36a45c9888445b6924c45a85849459ded53457201f44566e491455dd481454de4cd453f38bf450bc69044c798e444b139ef44b0f14844828ec6447f5f9c44462f21442d00d1442bb7954421a80f441082d6
  | 7, 10 => 0x510295ac50f73d0950e477c750a4ce5f5097018b506acba4503e59fb50374424502d53ea5012d9ea50039fe04ffb3acc4ff1bb1e4fcde3704fbcef414fb750c94fb638164f961a4d4f7253e04f68bd364f5a6fd74f3c6eb04f1775264efc444c4ef44e0a4ed59d1f4ec9bbbf4eba6ac44eb3f16f4e7e3e764e2e2ce84e1ca4aa4e18fd684e05b05e4e0048744def43ed4de834b94de6ff734dcf06ac4db5f2c04da171e74d88b3604d677ab94d61514e4d4cf2944d49c51c4d1584544d09ed444cdb51174cacc4fc4ca9aba14c4435d34c36b62c4c2f2f0b4c2e2dab4c1c10e44c0cd55d4c0723584b7b89d44b71999a4b4e76a54b3060ba4b2026574b072169
  | 7, 11 => 0x593ac01f58ec85ee58ddf2cb58d6963f58c1969558a852f3589f243d58558d365851dd4f584a720b58224c1557f603bc57db40a8579f95c4576b7134575114f5574a3c075737fc86572f7d5b571af9ba5717228e57010b3a56bec10956bdef58565a3d775629f485560e38be55f8209255c46ff6559a78fd5598dbc4556da6c75552bbdb551f812f54f92bae54e0433154b57d0354920a80548fcd225431b23f53fc0a9053f8e5f453a8f608539dd1235385ef87537c49aa5375ddbd5335d8b452eb007352d7832f52ada11452a35165526187ec524a8fcf52446db0522e4789520b52db52084b2c51fbbbb351f702ad51d54e5151cd60d251529dc4512b4a3e
  | 7, 12 => 0x62c41b6f62adb27b629c8ec96262777d625ced93624a5f756205d88361e943b06188f98061546abb6151516d6144815f610788a560fa53d460eb42a660dd91ac607ce25b606a74506061a65e60222eeb6016a8c9601407685ffef8e65fe54eea5fdec53c5fb61dce5faa2c4f5fa624535f4dc09b5ee0e9d25ecb72975eca5fea5eb14dbb5eb0206a5e7b8a525e68a6715e46b5315e3160295e186b815e053f7f5da496675d99ad1b5d5508d65d37c7f85d1815015d068fe35ce708675cb2c3355ca404d95c2df5455c15306a5bf04d775ba5c5e85b8f15b95b799ad45b1b4a615b04eb6c5ac353aa5a715b805a1bbdf859d8d2e559a27e0b598b09e05941b198
  | 7, 13 => 0x6ad9b6196ac4e77d6aa0135d6a698cb76a6772746a5914646a578aeb6a3a5f1d6a161b4269ee49db69c3bd1869bc6b2669a8260969904ec9698f8f7769658b74695ad2556954d601692befcd690b0d3968f6355068ee331968e1164068d51c62686df8e4683ff7ca67fab86667cd191167adb0e367a621996785789e677efbbb67796d5c675849196742a7d36722c01366e78c7066e46e6666c0728d66ae5133668d7559668b46c36684c08566824f026653a3d96640f86d65df9c016567abd6655e8e42655c4e5a652273bc64e3b5496497df8f648fff8a648b66e86483cd40646591ce63d1e1996393571863634274636291676319f45762d6318562c6d83e
  | 7, 14 => 0x71d3a02871c2dcea71bf1fae71ab1f277191dec9717845627161e709713ee088711403f870eec9b570b3b9777079b34b70596b3e7050cc066fa5b0b16f6e8d686f63eaa86f5bcdad6f232cc46ef1da2f6e9f0d0f6e8225b16e73d4596e61040b6e5c41426e1562e76e0d8dc26e09f0ed6e05b5cd6df347416df1abd96df0fec26de631ae6dbfc02b6d87aff76d567dbe6d3256e26d1b550a6d07b0436cf69bd96cca26066c7197d26c6b07056c55d0e46c55ce416c4a47a16c3d6c836bee9c076bcc8d236bbac6636baaaafb6b9d21576b97bfe26b6f4ef26b66c7086b5947f36b504f2a6b47a90f6b38a08c6b21b5966b0c1f906af2ed266ae37d0c6ada373b
  | 7, 15 => 0x7b002d047acabd817a91539d7a61b3227a080c4d79d94eb879d4935c79c53e6079b956b279b5f001796200be795af53878efb4e878eb813578ae11817881ab047860e63978519125784995db77dbdffd77cbd18277c8fe6477996c4777632503773a9c7c771b667177171f0577171c6276c4236e76bd979876bbf7e3768d3e1e7635874676010ff075fb44b375c5f8b175bec12075885984755e1631755a83447544a8ca751a628574dd2a1a74d9759b74d7696374d2ee7474a7de207490547a74560b1e7440f11773ff5c9c73d81fa773b111937391f66973741d737369766e731dbe6e731c6738731364997308071d72f3819f72a7aeda727e079d722f20c2
  | 7, 16 => 0x85d6dadd85d45ec785a4cbd185944e9f8577d8858552a1be850561f584d7573684cb1d40845f996c8453f5e783facee083e19bc583c18f5e8394a9d482ca2daa824457e9823c975a8218367881ffcf4b81c8c2f481b0fd8d81974fd3818c116e816d22cc81573a698121403f80e6101d80df133980c69aef80a8b227806943d18065b4078049a7a58048f483803b486080093cfb7fe5b2e27f8349fe7f6c93bd7f4d2d677f4922517f3fea847f2619507eb814087eb736227e9acbe47df08dbb7d87996f7d6b8e997d3d964e7c9d37437c9346e87c8624c17c7f02d67c7711977c67231a7c238b287c22c8557bde17317bd8a2127bd2d6b27bb8ecaa7b3b016c
  | 7, 17 => 0x8ddbc7918db4b87c8da850658d83b3e68d7aed198d459ebc8d3bd3218d3aedf48d28b2708d145d498cefa32f8ceba3478ce0caf98cc74a0e8c095adc8bfbe3e68b970fe28b793b1c8b69ff958b4c30758b2a91f28b2a314a8b290a9a8b0551fa8af30aa38ae474e18aca8b1c8a8d43198a2276df8a1bbb0c89dcda8889d0fe8389cc1c7789bf680789bcef82895abefd891b32c988d0977b8869389b88438f06881091c187c93d7087bac33d87928beb877e346f8773db008746437a87436f1887299de4870098ec86f60c3886e4a5c886cbdfd286bb989c86babab6868a89588687ba568677bf30867105fc86453eb9864345b38611fb40860c2be685ddac17
  | 7, 18 => 0x977147d697612624975793bd972d529c97082ca196e3204e96ae3f2d96989ef6968359a9967e1d7d96687c2695fbc9d695c2472a959764f29595db7995579516953ea5b99517d5a3950f352694f4e0f694ef27db94c57a969493f2d8941f45fe93d1c36293ab4dc99390b364935f4f1a92ddd80692c34d3092be588f929b86ae928e4843927da662926cbefc923924e791b41eab91b1205b91a70ae9914d95599148a6d39132eb8290ac72a0909d860b9063d3a49061903f900e35ef8ff3586c8fe64c428fdac9c18fccc2048f81b9038f6410288f583d648f3647458f215ec08f04a80d8ed8dd848ec351418eb6e2ca8e68f6f78e46ca478e01b9bc8dff31bb
  | 7, 19 => 0xa24ca910a2428056a23d3a6aa18a9acca177ed5aa14a76b7a14856ffa116a24ca10bf6fba101dc92a0ca5129a0bc3159a093d74aa0522798a02b3071a02ab1c09fb5b7039f0c24059ea6350f9ea35bee9e722ac39e59eb029e56811f9e0665df9dff4e6a9da3ee689d42b4829d2403979d12b9ba9cda7b1d9cc2af719ca5fdc19c705ab19c4bfecd9c4613889c39b3159c3461a49c0a3ca09c0988769bb803d99ba8ca2e9b9703f59b7e27409b7815739b725aa29b5c32659b336ab59a96a7f69a86629f9a1fb4599a13370799b7a33f99a0f4009986c4ba9973b2d99944d26b992a9e9f992a2509990ecff198c6cc959897bb259811ba8397ee209397941ecf
  | 7, 20 => 0xad3d93c1ad1b1e0aaceba71eacd6670dacc29cb4ac72a514ac1de386abe4ca8dabbbfc4faba7945fab71e2c2aac987b3aa74657baa6547cdaa55b490aa45ef92aa43a713aa3a10d7a9e94dbea9ce7a41a9c107f7a9b8db44a8cd2faea8aac1c0a85bcdf6a843d86da84135a5a82ed5cca7d16140a7c8dcf2a7a3eba2a7635bf8a75ec7e1a750f316a721042fa71f6b9ca6f33c8fa6d0360ea6b0199ca6a6e082a699bdbfa6801f3ba6768364a612076ea6066dd5a5e5af93a5cfa42ba5c97b4ea593fad9a5779ea3a575df5fa55a2eb2a4c7102da492d71da451de7ea427599ba3f6f2dea3ef72f7a3d1a40ca3b5a9a8a361e8daa3146bbea3037c65a2fae475
  | 7, 21 => 0xb6c4937ab66d152eb64b1386b647aabcb6358400b5b77e2ab59b2efdb593394eb50ba963b502db71b4bb2109b47fc8dbb40748eeb3ef1ffcb3997d3fb389e5ceb3865482b36ca7aab3686ebfb308b9c5b2f35618b2e61f3db294fa04b28f99edb27d87b3b23ddff8b23ccd8fb1ee8ce7b1ecd252b1e9f931b1b43169b1838f47b165918ab158ad0fb14a7c74b1498684b120a04cb0c74a2eb0a4b11db091828ab086c2b3b044ba39b0242f0cafd5efccafa486a3afa11cfaaf9eea97af9acea7af77c826af5ffbeaaf45e4b9af3a1f85af27b153aedd696eaed3b685aec114e0aeb8f7e5ae7a07f8ae6a982eade2e6abadd6e934adccffe2ad6dd1c3ad543dbd
  | 7, 22 => 0xc16c24e6c124bfecc0ee1f10c0e7a473c0e46e0dc0d1f38ec0c3ca04c0ad9bb0c088584ac07d3f87c053e838c0334fabc0324461c018b546bffd43a3bff9e191bfeeeda0bfd96551bfced182bfb26798bf99fd04bf62c371bf238890becd8a39be6b15cbbe63ddfabe196fedbdfd3d9fbddc9fb3bdc180debdbb02bebd8f3857bd7b9c44bd0f2df7bce42993bccd4e6ebcc95eeabcaaa7babc43a405bc3c8a0bbc2ca1e4bc0df0f9bbf07120bbbf3c0ebb6bf353bae435a9ba358db4b9f91173b9b21282b9a82248b985498cb97b0b9db95c5ab2b94d0b18b9414607b9310674b839de42b82ebfcdb8110090b7d97460b7d5ad6fb7a54ad1b76255adb6c7c0f2
  | 7, 23 => 0xce9dd5dfcd9cf7c6cd69fdc1cd592d30cd242085ccffafb3cc9f60b3cc6a8f84cc67d89bcc3177d2cba48baacb76685acb3a78bdcb275507cb127958cabb9f48caa8f2f0c98e47ffc94bd0d6c930a359c85246a6c7bd9c4bc7bad76cc7a0b93ec77de6b2c740ca57c7147b79c708d5a6c6faa50bc6fa342cc6d01dfac6b4c13bc6a7b63bc68acfd0c66e9a5fc62abf24c6031c1cc602485cc5e0159bc5bc2214c58ffec8c57fd30dc571cb21c509e417c4fbbb8dc4f565aec4cca2acc4a8964ac4832d75c4762275c46e2e25c43040dac42df33ec3930f42c3441b1bc33155b1c315096cc2e7ba3dc2a67a92c2a56e5cc2770284c22874bcc1dceb80c18ac36b
  | 7, 24 => 0xd780932ad6e7a459d6e58cfcd698d3ddd68c64d4d63884e6d5aa7164d59f1637d54eff64d5443201d52565f7d5211061d51f7162d5025f76d4d0f98ed4cbda4fd4b37de9d4b248a3d4b0fdb3d4afca6ed4996b79d48bc77fd43a869fd438ecc3d41e742ed41890d1d3ff0dd7d3c46044d3c3f027d3b5450fd384b116d37f1829d379eceed35f5289d300b4fad271ba71d23c8d64d2098388d1d6153ed1d3ccbfd1c3bac2d1b1b30ed1b1315ad10ba971d0eed897d0d31777d0c4c03bd0b92cb0d0b2fbe9d09133f1cff6d7bbcfe5b64bcfd82b8bcfb93b24cf79940ccf67b075cf628884cf42d5abcf3f8203cf0226d4cef39fbcceef6b30cee55a3ececcc617
  | 7, 25 => 0xe4f15170e47c5fdfe46f7636e46f4b18e40862a6e405453be4052d0ee3e8d0d8e3b25197e36ea3a8e30df211e2f73a11e2d5d295e2cfac9ee2c0314fe280b05de27cfca4e26cf4ece21911f7e1ef3f49e1e4d452e1e47322e19067f4e16bb0c1e1137bc8e05ce993e0561248e044f964e02abc3bdffb863ddfcb665ddf805642deeb28eddee0cbf0de62c61addbade2bdda47c01dd52ee05dd176744dd09945fdd06e3d7dd06d371dccedae9dc851221dc13b6afdbbe3bcedb04398edaf3b57ddabfe321dab95c9dda753f05d9feab9ed9e0ee8ed92c5d87d91a05bad8e2fed5d8d69c0bd8d63aa6d89dfb22d82b8af9d7fdd228d7d298e5d7bcbfb8d7abcd5f
  | 7, 26 => 0xf1464739f0e80b01f0b66f51f09b91cef0799921f071128bf05e0487f05ab396f05077f0f04f03a7f025679cf019c018efae6c75eee24b9ceecfa3adeec25bfaeead141bee803053ee4da33aee12c54dedf32145edd63798edc3c90ced98e388ed89498ded64b1a3ec8f55a6ec72facaec61ae47ec591678ec1e0d66ebec8f1debdaeb21eb72283ceb121e31eadbb948eac36ef1ea9cfee9ea8b3a97ea4ef3d8ea238085ea1a58a2e9a4ea40e8a49d0ce876148de85a7ff3e854581de847af82e80761dfe7cb3a31e7baf5ffe7a057f9e787c74ee6fd285ae6e4ee01e6cd002be62687c2e607d6d7e5f2c308e5cc3d77e56afd8be54da7b3e54da510e50a5805
  | 7, 27 => 0xfef32a86fee6b457fe971ab2fe6faf54fe0c6c01fde47742fddd6bbcfdcab952fdc2a73efdc10f86fd93ab53fd3a4cc4fcf2d5bffcd4c3e5fbc7748afbbcb1d0fb9471a2fb716b21fb21544efae284f3fa9b399dfa8bb0e5fa76a3d3fa701120fa34bf9efa01bf3ef96d8746f9611aa0f94a80c5f8fbfd03f8fa69f2f8ba995df87e8759f868b831f7d26e55f769ee12f6efa5f2f6c05a35f68f2ba7f66a808cf65791b6f61649e1f5c74da0f5967a7cf58eacb7f542c7dcf50ca84ff500a890f4cb7685f48ea279f438ecc6f3ebfae7f3de57a4f3892a6cf3464001f3278f16f2d2b8d4f2a0837df2882c51f27695f9f23f930ef1bbfcddf187567ff16b1c2c
  | 7, 28 => 0xffda8dd9ffd5f2e9ffbf4028ff41e676ff3d1588ff0402b5
  | 8, 0 => 0x194eea6e1917953718ed5c081867ad1418097fbf1803566017c028151742223f161ad83314c25be7147be17a14755aa714445611140ddc3212d88d17126ac74e11c9fc5911795352108cbea20f88aeee0f1c517e0ed133ec0ecd7e060eb2ba8a0e532e160db6ae630db3a33c0d359d660d31a8270cf6d6570cd29d6b0c9500f20c5bdf350c11c00d0c041eab0bedd9ed0b8bbf6b0b5d6d290b203b970a9f6c030a8231890a4a18090907828d08719fb808692cc3085dcf4707f0d0240790ca2a07852a5a076d9aca0769545206940e5505af336804be9b5d03e572760346c6ec0327c54502fbbdeb020fff7e01c0cf2f019bcd0d01737d880122554d011dc737
  | 8, 1 => 0x313507a630a94148308932df30797d6f2ee5f83b2d6782ad2d52043f2cc710002c9d909e2b7a0cc62b5379482ad2a9b429e93d1728a5bcb428910cf8280d857f27928aca26c74c06265c550425e008592566d73a2563fe19250036df24f1d90e24ba3ed624923197240356ad2290b61e2238b79e2232fccd21f40ce021d460ea21b4474221a9023c214b2741214704ca2136416c2085ba6f1feb40ca1fe30b431eaec2be1e21c84f1da3c2791da0f8bb1d43fbd41d3ebfa81d291e511d22f2e51c8b4a7a1c7f660e1c3bd1d81c1160c61b9b06e31b5f5bff1ae554351ae156291a6beff41a51558f1a28899f1a20e56a19ce3c5219b7803119959b0d1983ef5b
  | 8, 2 => 0x4b43cfa04b36c4a04a6cd03a49dfd6194937a4af48be36e948a30f48482cc71147e5621747aec13b479295b946f3f1d646d9577146cd9c50465969df45d1eda14541e848452bb7f644ea4890449d41de4433319843cfd02243cc419643cb072843a4cbbe438a0115436b49e542ed440f42694ba641e4c453411da5b740f62fdf409f8ab4409e34a43ff1a89f3fab7cba3eca17bc3e22f7d83d0bb5b13d084ce73cc117773bcc4b8e3b9517d93a9cdd1a3a4a87f93a49496139e89f4739c95bf039559c2f392a1219387f886f36aa15773661bf2536209e1535e8537e35895b04352b3a5934bd92e333dbc03533ac494933833edf327c9e7a326fbc013265f799
  | 8, 3 => 0x734ff7d1726d2f6e70e422b06f653f376f36b6b86ea16f056d42739e6cd46e566c8cdfa26bf2d3266b3d020a69904ec96952e2d96941528867416bb96716b4736640f86d661a88656608c41363ff7f4763f39e0963d8096f63ce023663716914630363cc621b7fc5611f665760f5b64260bf4dc96091d258604bbc7e5ff63ef25fecffb25f6ce3e65eec2d245e471a635c0fa18f5b919bb95b176020595bb8d459428c4e58871ddb58845ced574ecf1556cdce4e56a65876567ab1f456713ef9564fc878563a3637562852a055b00d5b555e780a532b31af52eda10b52652dd55123e01950c1bb7d4f4e6d214e7e3e764d2f3c8a4d2e4be94c8d80f44c50a0f3
  | 8, 4 => 0x9e9b8e0a9e34edaf9df24a1a9dd97e959dc6e8679cf9c3bc9ce2885c9c0a3ca09b0132a19a80d3c49a02cdee97b3be839629213695b97c509492ddb294213f909406f9df9301e1e192e1305c911bcb61909436918f66a91b8ed4acb68e5c135a8e349d828cb80d3c8ac1d3288a3f96dd89941c6688c8f8608899f1fd861b4d85861a5c8185db428985b3ccb18513d73f84013fe7836cb1a6824ebd7681a2fbbd813745fe8130b34b8128f3f38124f5e77fbb0c1d7e2a903d7dd7bdf57db0481d7af98ef179373824773a3b4c76cf8eee7651891875b7bbb0759045d8751d0c7d749f06a7745985b3743822d973f742fa73ca1d9173be14ec73793d24735a86ea
  | 8, 5 => 0xd20f18d0d175aa0ecee4c42bce0e84ffcd52d7cdcca5cfb7ca94fea2c972257ac8f91191c8bac5fac7fd48dcc7abb727c58557c3c33bcbb0c3101f35c1522335c11b76cfc02126d4bfb0bb14bfa320febe2f0ccbbe2c3e52bc64b401bbe6ae2bbb5f66ffbb32f41dba7a062eb9fc0058b96ac126b93140c9b7794bf6b6c414e4b5e0fc76b434c19ab19e29acb158ad0fb0b06ff8af99e6ccaf1d0a4eae9fb3e9ae5dd3faad1f9a1cab858806ab75d046aac987b3aa7319c3aa70fe3da8aceb64a888922ba87a7848a7787976a5dd0329a5938a8ba4c9dd97a451de4ea3d3d878a304b735a26835d3a1ea2ffda184c90da08ce91fa05927dda04f7c219fd7f9b3
  | 8, 6 => 0xff123350fe5a0e72fddc089cfabd7400faa3a2ccfa34bf9ef9dd0963f8efc2edf7af6be0f7a272fef542c7dcf3f2f90df3c7c4c5f2084b3aef2e9b0fed71f1d3ecf3ebfdeb5881bae9f6ba3be9877a69e95ac8b5e8a9e5dbe7baf5ffe72b167be50d18f3e2d5d295e183f5d5df0b1436dccedae9dc851221dc5b1b28dbe7fdccdbe0235adabcacbbda70651bda5e734ed9f67adfd982c8fbd963f390d7c1c93cd6d37c15d676da41d640dd26d4c65289d2c7c583d277431e
  | 9, 0 => 0xf92dd199eab44034c43bc065c0a94172b749d50aa0e187958ff96af68f8b65ae69904ec962a89ff75d017f5149134c5c44efaef6448b58423ef2c9303e51fe3b3ba45360358f846f242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2e834a4982804000014930481fb2a202c60a0100059058c13020000000202212000000030443238c4982052014540a058c1402eca180b21a81d45654c14210093a8c02c60a014758930406402aea10a21828051461115305008000010a80904c7099510c1402000006081440e0000000000013aa60a2842a0100000058c120720a304281c814000000000002000001820910380000000000050000000000006000000030440400002024290480000000811008e10aa21828040000000304419828c10a422010000030406207
  | 1 => 0x60a0a820148040051016304c08ba4c02c60a01000194500e30aa4834a41828055d21416305008000000c60903a54c125012402eaa30a49828051c62545305008000028860903800c101812302eca100b212805050181630500800c21820918100118254c430a8ca300b182804000010830481e384282c20a0557588454c14028a9828a014804c16151421500bb06080c09201000000000000b000000000000d4951016305008000000000006c651830406402000000000000e0030485210c080c0502c60a0171149058c1402
  | 2 => 0x18242014605d4624c101900800620140918500000028c1207a4a90a2182805c56054d42100a90c229260a0100006058c130260b0a84208804410691421502a384282c60a01000c105904302ae00c0b1828040046085038c2bb260928092016541a3041240200182030146045530454029008b20302c60a01001843040a302c4b1060824805d9420164250293aca182052017518930412402eca080b0828140030484048c0800c229260981000c40381230aec18203014804000010930481c000022a60903b058552105402
  | 3 => 0xec2120b210815451641630500a3aca18209201655943040a4020028a84a10615c4654c102900b88608140920171119304124020018242a086040a068c104900b8a8c29060a0147149510c14028aa880b182805186114930500bb260a28052012759430412402caa3060a108040006944304c0a38a482c60a012759430406402eca080b20a8151d624c10490083cc2182092010000000085109e42320b182805d83041642100bb26092803201765080588540e60a128400c8041e61115305008000d292609814258930508402
  | 4 => 0xec21a0b21881d1d650c1019009820301409201000852101230a60a100b2128059d3050942100a8ac4982842014541a450c14020010aa21826055d26544305008000301c09185000c121406302ae8b00b1828045d06945305008008c29060981000c141406302eca100b21281dc4464c102900bb060a8a8420176406058c14028ca3060814804412550841102bb28428860a01725193040a4020f3086081480589620c101900a38ca98242a010000030508207a2a92a2182804c14241642100baac298284201305182140a402
  | 5 => 0x8e30aa4982805c53040604900a3aa4a8860a0146584524c140260a080b20a805454554430500b08ca18205201000c15150830260b2a84208805d4464c101900b8aa4a9060a016101a30412402ea30a6080c805c8654c1049008008202c8298507898058c14026090a420248040010406048c2b2aca1820920152584454c140203034608248040000000000004b22c02c60a01214d54310840eeab0a6090a8040026544304c08006c0aa071854251930508402003088a982604000640e048c2800c41aa091850011930504302
  | 6 => 0xea98203014805d93041621500800000000000600000520c12070008207024614006110d048c28008602c869852141a450c940e00034608246051c5254830500b88c0a9a8420100000214c1207000346202461400650c1210c0800608a809181714c10180a402003026202461400610d5028c28000d28a609810000a0381230aa2a3260a108040016016304c0b2ac29828420175519510c14028ab08a4982805d5460c142100bb28402c60a0145514510c1402a20140b182805854614930500b3a60a0a82201754c102812402
  | 7 => 0xa4034a4982805d5464c121500b88c49820520171589450c940e000822a824615c53040a04900800608a80518157498058c1402000b28a01c61585610c102900a38a4a8a60a01305854201240282a080b182805c4624c1049009824202c42a01215954310840ee2a326080c805856111530500a92a2a9060a0171515450c1402e232a60a1080585610c1049008b2a482c60a01000410281230a60834a2a108045d650c10190090a4202c60a0107859058c14020f308a49828040002816304c083cc0a9a84201464c105885402
  | 8 => 0x8eb0a60824804c14151421500b926080c09201764c142006402eaa120b182805d93045404900a2aa4a8860a0107908058c1402e0b0a8a10a814553045404900800209880918500000514c12070008242824614594541630500982a2a12842010019430406302000322a014615094214430500800c0908091850014d4250830a0022aa218260400624c1210c0bb26081409201105954210440a000348a982605d5464c1211008000d082091855101a524c14020000000000001c163508019008004202c60981305854200a402
  | 9 => 0x302a2192615c163508029009828c10a0320117518058c14020018282a086040006941310c28006298809185760c11540a402ec9080b10a8140030504028c0a280d22a60a01215183240e40ee0b1a84024805d930504029008b2a202c60a01714c1450854028eb0a60814805c9304060290083cca18203201001080590930a003026201461595624c142100bb26090a422011741a454c1402aea300b182805496211530500bb260a0809201304954210440220a3042814815d93051421500b888a82c60a010011930508302
  | 10 => 0xeca12a4982805440694530500a0aca1820320172545510c1402e2a2aa2182805d94101641500b9260814092014718930406402ec9828a00c805450181630500bb260a1005201474c10180a40200190a2192614c10691421500a3a0d29260a011640a058c14020028284a1061595464c142100b0284a9a8420147545510c140200230429086040052544304c0bb26402c64a07764c142012402cab08608148040061508048c2a3a6080c0920100145510c1302003086482461589650c1019008ba0d1820920145518524c1402
  | 11 => 0x32a6090a605d9304850490080060a280318171508058c1402ae0b20b182805c9305142150083cca982842013048552105402e2a92a218280589610c104900b0a0d18209201474c1028124024c9300b182805d93048402900a328c29260a013059502812402a4a2aa4182805c4654c104900a8ac0a9a84201764c105909402ec9824202480519650c101900a128402c60a0147549520c14024ca880b1828040010514214c2a12ca9828420107918524c1402ec2120b210805c5624c1019008000a80c07185001884540e30a
  | 12 => 0x822a01461400610d5048c2a8aa202c60a0100104058c13028cb08608148055d4101630500800c2182031812158930484402001820b10a605d54141630500bb260a9082a01474c145085402ec982a2a108054901816305008000c8a80718575589305044028cb0860824804c165085049008002a982091815740a058c1402001904a01c6140060455038c2b92c298205201725183050840260a0a03014804000540a038c280060a28429810018930508302c4b08608148051551514305008002c81c091855140a058c1402
  | 13 => 0xa2b0a60a108040010504048c28000d2286498576505514c1402e23128a98280400324c8048c2a0a8c98282201000d81041230a8aa928a182805490281630500800ca98284181000d80181230aa4834a21828040060544434c280000000000056241a3041240242a326090880509614c142100aba8402c60a0145406058c14020030282024615494214430500800c0a9a84181000060281230a000322a0246140006494038c2800c6a100918561584524c14020030aa4182605c446549305008000020a60903c158930504402
  | 14 => 0x10a8a01461c0000000000024004a982091810001a515083020032a60814604000000042041c00c49820318100115450c1302000006a0244140062115304c08008c82c6098100000450c12070023260814604000000004841c0060a1009181000c12140a3020010a8a19261c00650c1048c0800000006088380000058c12028a834a2182805896111530500b928aa2860a01001814201230a002306499061519068c104900bb24202c42a01000153100e30a0000024a024135d2101630500bb2608a805201670553040a402
  | 15 => 0x20a0b182604003040a048c08000029a84105001815210530a0000082a084040042416420c080060a0a09181000005050c20e0031a8402460400000c1410808008a02c60981000c115412302001824a00c60400654c1410c08004c02c60981000c14200a30200034a2a106140061514324c3800a482c60981000000000a1070028aa4a1861c0063541420c080060a120518100118524c1302000008201440400624c1048c080060a12841810000030485202000000501c41400464c1018c0800649a842987001183240e30e
  | 16 => 0x31260a0860400464c1414c08000d22842981000c1059093020000060a0a4040030494048c08008c18203181000c93201230e0022a8a0146140061514214c280060a0a051810018142006302001828a90860400000c101880800c6a100518100188304123020010a4a08261400001140288280020a2803185000c14200630200232a21826040046145304c08000008205105000003048420200312608146040030504048c080060a2805181000d53508530e0022a0b18260400454c1028c08008c10a03181001814300a30e
  | 17 => 0x232a49826040000006048808000000000008800850281230e0020aa21826040063508018c28004282c6498700006028123020012a4a082614000000001841c004c82c60981000c1424063020032a60908604003550c420c3800ca98209181001583050930200034a41826040041504028c2800c428a60981000000000000f00034a0a1061400620c1028c08002080c0518500109535083020010a0b1826040052016304c0800c418203181000004500e20a001822a8146040061549304c0800ca1820518100149520c1302
  | 18 => 0xaa608146040010416214c2800c0a8a84185000954210430a0010a86a1861c0051416304c08008482c60981000000180a202003028602461c0045514214c380084a100718700118324c830e00034a2a1861c000011401882800a0a9a84185000850280e30e00000000000200042144304c08004aa108218100119514c13020030a842086140061514304c080084a8860981000855050c30e001820b21060400560c1414c08000028860901000004508520a000006201c41400464c1048c08008aa280718700189450c930e
  | 19 => 0x8284a106140052545304c080060a12091810010d5050c30e0010aa420a6040061549430c38006090a0918100148510c13020022a8a0826140046085210c2800c2a1805187001854201230e0022aa41826040042416420c28008c18209181000952141230e00192a621261c006050c038c38000002c849050014553508302000000a81c414006250c420c38000501c09187001814508530a0032a050246040021494038c38006092a82181000000181220a00034a2a1061c000000a04882800c298209181000592501230e
  | 20 => 0x328428246040052541430c380086a1805187001814100a30a00212a6a106140021508048c38000d22842985000000180a20a002180b21a61c0065485038c3800ca19209187001814200630a00000840244140041406028c08000010809105000850381230e0031a840146140000114214808000018284101000003500a20a002128400c6140015441048c280042a9286187000855210530a000348a1826040043416430c38000000000001001854200e30e00034a0a0861400614c1018c08008c182051810001a450c930e
  | 21 => 0x312a621261c0000016310828008c10a03185000001500a20a0030a6402461c0042548304c0800a2a8286187001854300e30e00082428146140042016424c380020a1082185000d53501230e003024201461400001413108280060a0a4298100189454c1302000004a00c41400000d4018828008a288609810001a2141230e00328428246140006841028c28008aa8a60981000854200e30e0010a6aa1061c006150c048c38000028886905000002501220a0010a4a82461c0046085028c080020a8a84185001183240a30e
  | 22 => 0xaa2a0146040000085210808004a92809185000002500e20a0022aa49826040042016214c38004299207187000000590520a0030aa420a604002150c420c38000d28286187000592500e30e0030a6401c61c0000041038828000021809105000c1454853020028a86a1861c0046416214c2800c29824298100000450062020000060a1240e0010504028c28002092a82185000952500e30e0012a4a02460400614c1028c0800a2a9a841850001a2140e30e00034a299061c0000141420828008402c60981000853241230e
  | 23 => 0x1828a81460400000c8048828000020809105001954310830e00282a6a1060400514c9320c3800c4a1809187000005050420a001900b19261c0046095104c2800c2a100518500000510c920a001920b10a61c0041016104c2800caa1082185001412148430a003286090a60400564c1414c08002a8a805185000c105905302001080b10a614000000e048828000012a6210500118058c1302002320b19261c0021416104c280000188091050001a5048430a003128a1826040061548414c2800c0a1005185000c125412302
  | 24 => 0x2326090a6040000054038828000008209105000002150420200182842086040042508018c080000108051010018542104302000002080c4140042545304c08000018a0910500000210122020020a82014604000000603882800c498242981001154500a3020030a8a10a6040042514324c380060a9082981001950381230e00034a6a106140025494048c3800a4a1a86187000852101230200232a41826040041514214c28000020a03101001183548530e00000000922120041514214c0800c4a1807187000551501230a
  | 25 => 0x428244140061508028c08000028a841050011930509302000002a014404000001643482800c2a100918100145520c1302001080b10a60400564c1424c0800000a80910500000450c920a0031a8400c6040046416214c08000d28284181000003100a20a0030a8a98260400000540488080084a9260981000003241220a0020aa2982604000014121082800a2a286098100000454c420a002080b20a6040065508410c08000028a6090100108059093020023060a10604000008501880800c29828418100189514c1302
  | 26 => 0xa418240400000d5048838000002c84901000004200620a0000084a1040400000c10288080000212031050000002812202000000502441c0000114028838000028284101000004540a20a000008a81c41c000011403883800001280310100000324c820e00000a49824040000016430838000000084081000001540a2020000060a124040000085210828000010a071070000051508202000004a81c41c00001094208380082a926098100149450c130200232609086040000016104828002a8a8091810014542508302
  | 27 => 0x6a10a41c000008532483800000aa05105000003501220e000008682441c000014532083800000aa09101000003241220e000000702441c0000109028828000000086087000005210520a00000a6a104040000016414808000002c4290700000454c1202000008a90a41c0000145420838000010a84907000000000000e000004a82440400000c1048808000001407107000004241220a0000084a104140000041214828000010a05107000002141220e000000000c2040000105410828000021805107000002541220a
  | 28 => 0x8a10a41c0000085028808000021807107000002150c20e000000001421400000c8048838000021082101000004200a20a00000420144140000094104828000010a84107000000010810a000000b21241c0000145430838000020a03105000004350c20e0000042824404000010c048838000022860901000003240a20e000004a024404000010d038838000022a05101000002150d20e000006a01441c00000414148280000000428810000045485202000006481c41c0000041410828000021082105000001050820a
  | 29 => 0x20820400000d5214838000021209101000004240e20e000008a99041c0000114104828000029082901000004241220e000008290a404000010c420838000012807107000004140a20a000008a9084140000105028808000029884907000001541220a000000b2104040000105048828000021203101000004100a20a00000828244040000016420828000002c6490700000450c920e00000a4a1841c0000085018828000012a0910700000454c920e000006401c41c0000094048838000021205107000000588520a
  | 30 => 0x1c21c00000000284080000000420850000000109102000000019021c0000000048428000022a42101000000000610a000004aa0840400000004144080000210051010000042012202000000b10a4040000000038428000000042081000004544120a000008a0144040000041424828000021264907000004200e20e000006aa1041c0000115214828000021003101000004340a20e000008402441c0000095104828000020a42905000000590d20e000004aa084140000109028808000020809101000002140a20a
  | 31 => 0x8408700000000c910e0000000024204000000021443800000000908700000000c1102000000001421c0000000214428000000084887000000010410a000000020a2140000000104428000000086887000000010910a
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x14060180c0140602c0a01809018060100601806018020200201c0601805010040080400c0200400
  | 4, 1 => 0x1003c0603806018060380601c0e03402014060180601808
  | 5, 0 => 0x1c0f068260940909023088210800e07c1e0741c06c1a018070641803c0601817058150501304811
  | 5, 1 => 0xd0050cc060c80a0c40a030300bc0c0102e0b42c0182b0a829018000000302828020060182704000
  | 5, 2 => 0xfc060d4280f80f01c0c0f4290a0280683c0181b0703b0e8060240c0e4060a0380dc060a03601035
  | 5, 3 => 0x144450785013c4e0100c0180a1340a0281b1304b01835128491200a11c4611407110431084110009
  | 5, 4 => 0x174090940f170060dc5b03c31168591601b018570185610c551500c0a0061081a0380f14c1501852
  | 5, 5 => 0x1bc6e1b41a1b06b1a8691a002178671980609465190350182e18c060185e18808184061805f17842
  | 5, 6 => 0x1a07c0a01a1ec191e8790a00a0a0061e00a0244c1dc760a0650a0751d0730380c018721c45809470
  | 5, 7 => 0x6c060b00f0100c0180c2240f0f88821c8301486018062148420c8203c812007f1b02803c7e1f40c
  | 5, 8 => 0x25c0a258950109402893094042481a0288406c912400c020060182823c8e2341a03c8c22c0622806
  | 5, 9 => 0x380a068a5290060180a1780928c1b2880c030060940a284092800827c1b278252749c26c9a26498
  | 5, 10 => 0x2c4b0210af2b8ad094000683516c062b0580a0592ac3d018aa108a901c072a0630f00a094a7038a6
  | 5, 11 => 0x841f0101d0a0b71d0b6028b500072024b42cc15048250680f03c06078060183503cb20dc0501809
  | 5, 12 => 0x18070bc25210be2f406010bc0ac062ec2a2580603c0600c0f1b835154082e82806cb908806090b8
  | 5, 13 => 0x32cca0a0c903006018c803c0a31cc631456018060ecc40a82830c06308c1300282fc09030a30180f
  | 5, 14 => 0xb8060180f0380a1bc2e1f028018063402801028248cf338020180e0fccd01ccc0101a1b81e06c28
  | 5, 15 => 0x28d8330091d0d700802010570180e018063583e354d434c0c01804000d20e40c14c4106cd101006
  | 5, 16 => 0xa0701b4271a4e11b8b60180601ce037c0f028040d4de334060241b028dd370db25c0636806030d9
  | 5, 17 => 0x682507c7c024e93a0080187a39c020a0e6394061e0e438ce20d4760100c018a209c0a018580380a
  | 5, 18 => 0x94083c4090a02c3c00401828010ef21c280a068208060189e018283b8ed3b03401409040eb3a80a
  | 5, 19 => 0x10f90f80713c923e0f7018060280d038343d8f53d0060d40a018533cc0a010110183b3c88e2348b
  | 5, 20 => 0x3f85e3f4060101b03c0603c060180614c0606c1b3f0fb0281a210060300826c25298582dc983e884
  | 5, 21 => 0x28064242e029080246e2b4940950741802415040201b2a50318c4f40901400443fc1b0200c00808
  | 5, 22 => 0x906d0f8022d1122cc064451001d0f0183e018274390d35d0c42c080180801804048060dd0a0a006
  | 5, 23 => 0x4740c3a8bb4711b2302901d1a4500c03c1a155194600933c3145c8401916028d1455140282501113
  | 5, 24 => 0x4a0c63140649d2649524019233100a010c31b9220692101c0c4801b354063880606d1f478270280f
  | 5, 25 => 0x68094bc2801006384972c92e3d8e9018ab10cea4b5020b80a4b00603d2b130041602e3712a4a406
  | 5, 26 => 0x3d9374d825069354d0281793302507358060100608c284c8280940a0a00f4c42839c8401d300686f
  | 5, 27 => 0x2cd3f4f8284f53c0946c0dc1b0105e2d93b2081e094e00180c4e82803c1a4e4610182803d3808409
  | 5, 28 => 0xd549520060400651cea5182310408514a55100c0194306c0f3941a018b65081001465505401e02d
  | 5, 29 => 0x35cf10115225d025440c540040254f2380806c8b0194e0d54d530420301b0f88652c510a0500a14a
  | 5, 30 => 0x5755c03d5b2dc0c5680656558029570255626155068422780a3d8063d0285502854d123cc250a0f2
  | 5, 31 => 0x590d60a1003fc0658d6206c0402808018fd389610a0340180f019601c15f0255e0a0062740600006
  | 5, 32 => 0x5b0280100f04d6b5a8065a44f06d680280f0180603c840241a0a167018844900e0196641c6601965
  | 5, 33 => 0x1041e010b60108c0040f5c5701040e219160a00f0a408030065bc0e5b8db0252203d115b4280190e
  | 5, 34 => 0x25d411601b0a0411600610d7401128018024f1265600606c060214048533030eb5ccc45c91e44071
  | 5, 35 => 0x80a24f86e0240c028845e806019792c808194100e57802177058005d8081a0285d41a04c9d2e4f2
  | 5, 36 => 0x1935605803f40306d5002807018255fc0f5f8585f40a0097c0195e2b53d5ec3e4c4061980e39c06
  | 5, 37 => 0xa18701986094060a00f030b62114d06c06019850a11001c280a1522a98411406010003fd8301182
  | 5, 38 => 0x5d80619d4a631100d18b12c1a0a18a094480201c5056161540020060d5894f0286200f0a40501802
  | 5, 39 => 0x1806030080243e47151010345408042c0601043018283000f018066380f210df6340a0240651004
  | 5, 40 => 0x650060a0000199301d9260c090680603c350312614c046444f018060b8d76400602809030a363c0c
  | 5, 41 => 0x66c250180a13c28064311c16d6159a0b95e0180004c0c664040a01b03d3d661970a196210dc65494
  | 5, 42 => 0x6840601895029a067c1b490580301b018096780f06d6402469674066702857007024063880f01c02
  | 5, 43 => 0xa1a501887018062880f020280f40201006018285a5770180c5f406691a368807130080e00610406
  | 5, 44 => 0x19aa01da9071210100601909054010284e0100f089a860486069a70680f5016e69806020400180f
  | 5, 45 => 0x6c00a019af06c046b9ad5440f0a13c06958211ac16c060a01a0112816406018286ad26521865cc27
  | 5, 46 => 0x1020554751d0060881b010281c806014055280632867170100180a6c978018ab6c40c0189d00941
  | 5, 47 => 0x20009134d703c852b1b933c066e0056dd506d9b50188407809031356d00406d7c1e5a20f8056cc66
  | 5, 48 => 0x6809094280300e104066f1650285840c8925c0c038046ec060308554805091996e89e0680e59021
  | 5, 49 => 0x19dbf01c84331be12c0f06ce2018b6120286f4316140c0a00c06c2801c9e0300603d88018290a140
  | 5, 50 => 0xb0dc6cc530180a105c6010060a1c501843710062400a6380a031c3708064780002486211c106dc0
  | 5, 51 => 0x6804240b20381b72957021c951c046980a2b00f2bc065600c5480c720062adc70183d210050284c
  | 5, 52 => 0x1cb0153d
  | 6, 0 => 0x769d907028010a37604c75dd6735d50a0dd750280c42574dd2745d073c3440dce0a1cd731102401a
  | 6, 1 => 0x37458095e3510066d42578de2031666150301025329e1161e006ca35100977c06021de77408771db
  | 6, 2 => 0xd01c7b4aa06dec3441a0297d029eb7a806019e90180f0c5e879de673423794dd73406789e46d510
  | 6, 3 => 0x7e4b87e1cf018097dc2773458271857d9f5019f47cd10114060d0067344c7c9f13e5ec7c1ef13dee
  | 6, 4 => 0x18686a50b81604610082a8250a1de2e20380a013441a636001141b7fc1c7f9fd731fc019cd7edfa
  | 6, 5 => 0x838458360c0280c519e513e0b01806021cd06ce28294a01a091313b820a681c4537206735cd02806
  | 6, 6 => 0x73618735b51600409c04761f185e1285a157361484dd184a110201111a102ba0f5281c13df87341c
  | 6, 7 => 0x88008024d74421f7341a7361e4da1d01006871e806828775cd53dcd06c04375cf2aa1b86a190181a
  | 6, 8 => 0x8ac252522017c068a8318a62889dd22e226162258920806d0713c1a88c060180406a22240237b621
  | 6, 9 => 0x18028e81a2aa39094588e0088dc0c8d8068d6348ce328c5ec42e308bc9702a2e8b43e0222c7c1e2
  | 6, 10 => 0x7341a9100906df64404c90e42068d7905cd10640018068fc2506a3e35c1e089e50223d021858f23b
  | 6, 11 => 0x10842aa4b2100a928580264980966921977349101a057a006918b880e4791a422100602a4544034
  | 6, 12 => 0x1a5394a512aa5082da9821cd7481b2e0dd2a82593e06734222124e2aa20735fe0a24d8d0279304c
  | 6, 13 => 0x19cd03e5a06c4f114aa070aa030060280f96423761d37360a4edcd761cd06a5895ce295a5573254
  | 6, 14 => 0x88428985ec06e607b65f8825e634aa97408012207a1f80d00a0940a7a0dd971d20225b5281b021d3
  | 6, 15 => 0x7a6a68c0606dcd441cd0226913e0a4ee6801834736674d9fe9981b99631991a398e62069d173408
  | 6, 16 => 0x94098c67235c840d17d9c5a95fd9c7360c9c26f6a66e031cd1326d0290b9b23b2405859a6b52dec
  | 6, 17 => 0x20060310301910114cd735f90944f7780c9181a07058895cd40674068f91042880c069cca002028
  | 6, 18 => 0x734099f67c2e0259ec06938dd9ea797f41b070318da783a01a011b50101a9de768e022636757c1fe
  | 6, 19 => 0x69c1c6152c0780c5f6827580f0304fa04aa2a81c021ee0227e69510a027f880d707231095cd9f9cd
  | 6, 20 => 0x68060d00f7941b76e868fda8a161573c0984a122aa205982567df177601a12836968284c062a827
  | 6, 21 => 0x3e8c875e9019cda2d7f06de806e360c5d00941b9f40c1328a40e892a9cda20d71b9cd52a87991cf
  | 6, 22 => 0x6143e024077cd1076a4706df27780a09caa026907368f28e24a38086add824405018e25f68d0941c
  | 6, 23 => 0xa540803e3f730061a06e734aa849cd3ec425980842e94022352e293069cd0a0067369284a917a110
  | 6, 24 => 0x2981c375cd069e928e997b409760dd09406070e206e8e73a988805806a7a80e97a590b375fe7b06e
  | 6, 25 => 0x1a2001a3040c35914d70180a02a9c7b5858810582dfea6c06735108829a0c60a0d24c8f80a1844c
  | 6, 26 => 0x180840c0ca85cd7a0b10d2a0068682aa9f7b1da06808a15cd8800906985a79d1018250269d11a45
  | 6, 27 => 0x181a73aa40180f734aa7480f736a373de58f9fea880c4341b7340635e1a86610734068181b1b81a
  | 6, 28 => 0x7b1cfaa664615977fa3f1a00faa0902e04ca9e2103cb813ca69881aa981c44e58938aa03009a94ca
  | 6, 29 => 0x218503e2117e857381b80dda89eab0a2857a0cda0a36aa4e20190703103748257cc0688c06aaa47
  | 6, 30 => 0xac5367968e02261995cdac0589ae35022afab81a13d03015feab566ab20b06c090f9f09760173406
  | 6, 31 => 0x2a841ae6b801eb7069d203caa1301b73406ad808012b58ed0f38a580d2b4019be762b3796b238a2a
  | 6, 32 => 0x8f6c0afda9162be76e49029de65ebd778097e5cd03c0425e35966bc0babb735d90d00cae9cd06c1b
  | 6, 33 => 0x8f40c105b54400673d7d025f6071a976c256a2c508ac4b0dcd03ec206c1b67c068cda90681a0fac1
  | 6, 34 => 0x7d9feb3ece079032a8060c60573ecd5f6ccb2c4f73028b29cd07009b2602762c8019c8376c72aac6
  | 6, 35 => 0x815e8856d7b5ad506ed492409996d30284f088060103e4ec1c7b40402809b4ad18c5ec374d7b4027
  | 6, 36 => 0xd009b784f018846a2ddb71cdb6c0976e1a849cd374080945801ada019e6b6425b600a69c2516185
  | 6, 37 => 0x6724c8c4e29c4a602503031de01a346d44c012820181b03dcd072e1389cd0d2e08b61ab7dff4ec22
  | 6, 38 => 0x1ee8b9ee6769cd096e5735cd161a977a25732e42a82803c943e5cf6acb813ee33700cb881a0c40f
  | 6, 39 => 0x9842209d8d071010183e89aeda1806615cf376ecbad030a0588484c06d66ba93b0c6e906c097e441
  | 6, 40 => 0x7197440a37800f024b80c6ef779e5bb8614ee4e0194682c1b53c4f06d106c40906c2507022b04aa
  | 6, 41 => 0x7368dbc8057644c615cd09544882de0faf1a06780681a1a06806c1a442f006cdd06caa35e82019d6
  | 6, 42 => 0xf8aa069da749e5735cd0a1ee0266276deb0100f854067362003c2806df6211666140c84c1a78a45
  | 6, 43 => 0x7a0dd40c2703dea5f44cbdc04bd81a376f5a881a0281cbd2f3882e30d0d708caab1a871a00f06da9
  | 6, 44 => 0x301a160b80183106c285100c7a00f7fa030000abe4250181b029cd7341a5109138af80c4270181a
  | 6, 45 => 0x1034baaffbf884069107a2fd0880f909ec019fe01afc018aa73406069cd74afb8d46e06efa28e03
  | 6, 46 => 0xa35cd88c286144c779448d6206a01b7a1be185cd670d773cb828caa1edd884c4f06cdc734e2a381a
  | 6, 47 => 0x1b884095fe0d63f9181bc143e82c0c06dcd75c1b2e00602b04c0e61068aac09f3c063608c4576b00
  | 6, 48 => 0x76806931cd08868b040c440a64eed54ecaa730d72aa10b2c08c1a1c68de5069cd8180492858028dd
  | 6, 49 => 0xc2612009cd7fadb7781ab6df12ab08068b82aa4501aec41e1d7340228dd86a5e8114e235dc8c1e05
  | 6, 50 => 0xc280644025ab40818406b706893cdd9200c161e2635f573a6102b05b18257340609c1b7668206825
  | 6, 51 => 0x8ece22a80f0d1cd7630c7b0e28aab17fc1a095361140601ae09941a019cdc2caa0281a08828079cd
  | 6, 52 => 0x3235964062a8aa885cdc3aba8800a89dd8029440f80c021ec0197f08d3b38ade7be08b970d0240a
  | 6, 53 => 0x28e3e76c060c46806a0b0101a511cd018318643e01ac6bb01b02b10251cdc3dde5fee806a5f7f006
  | 6, 54 => 0x114a7a3120c41a095cd13df41158573409c46450701b068d70700806caa0301a4ed662a80601103
  | 6, 55 => 0x1300aa61deb1b147341b25c0a616052ab1391c062aa307b0090f8060102596494615cdb400602aef
  | 6, 56 => 0x764e210544079e4a67160941ab42b09600c13110760250182877806c562f02adb02a201863f1bab5
  | 6, 57 => 0x3c46c63177f84293025032e028c066a6197540601a1a35e85bfe4c131cd018aa011e828dcd76233
  | 6, 58 => 0x884250d0aa7360ebb0317341a3740808b19789d201a79ba2457b0e22a8047c8d7994900f808162ea
  | 6, 59 => 0x735cd01c0a020aa736310a20b1602513c0435df34406e0240c51006019cdb071a7980c984082a901
  | 6, 60 => 0xf8083e5de0245f031858b41a8497d0f8a39e1d8024e20224c018aa131cc8980a0181c7358567245
  | 6, 61 => 0x73484019cd2e00406c4f7944c019a97340a1b8aa1ec06c1c1a7431d92808529cd03c060293bc731b
  | 6, 62 => 0x7681b071fa1040828c06735d89c5cd068e20d1cdb8d44735cd0280c018a606dcd9e607b19ecc781a
  | 6, 63 => 0xc85cd8c4d782c06335cd020580109403c067b10b01a250182803c68025cd2ab207c71f9697d01944
  | 6, 64 => 0xc1eff7340607233029de7783428c2276004769dec15ff06c2516006790062a8067782208c0f02004
  | 6, 65 => 0x2700c8d40cc900f094aa789cd77a310d0dca0662c8f227782816006895f1025d07d1cd73434029e5
  | 6, 66 => 0x7353b0183401808736710940c0100a0101a212e8b6da9735cd7983e34725069b5032318e00601944
  | 6, 67 => 0x4ef1aa5a4f3742813ee8029e509df96a64a0201c735de374a6068dc2a8aa734086d4310300a0681b
  | 6, 68 => 0x7fa4773408071f37681b020082b8b80280c161cda09f413db561428114048d2239080f9900673503
  | 6, 69 => 0x3741c08c84760dd736afab98406c4f10822a04257343e094257d4ca2aa521a01b76607094b15100a
  | 6, 70 => 0xb79fd2a8411141aa1c0ca1425969d50d22d069d3c99ce010340a01bba9cd030067fc358540674ae0
  | 6, 71 => 0xca3270781b2a8065fc0f02ae86d65f08cb806c0c0f81b094849e00f06a2103c06ba94a73d4473445
  | 6, 72 => 0x18280d30f018aa735e50197d7343174b0d4400908c27020d79e5d40181bac62176a1073c060000a
  | 6, 73 => 0x7372a2a858019f673aa401825c76ef08c06883298cc0f76ccd02a300681a13c0606d10071cc0a0d7
  | 6, 74 => 0x734aac6dcd09dd5442db6a64203c2781c3ea31cd01b2bab4080181b1b9f27f903375cd068970b806
  | 6, 75 => 0x7a01e02b2e0302576caacb4281310ccb01a018a37362f7600413c06389d02a86e0d00873a2a0181a
  | 6, 76 => 0x6a5cd28c0a7f9d57361a24409071cd3290306e368d32f019e828c087600a795663884f7a2d006c1c
  | 6, 77 => 0x9144f11507070063a1e2759d37d8d706a6101827095decc730374059f61221103094047f80468d44
  | 6, 78 => 0x91445ac59c011d9079cdab4e2cc808069f3442ef0a1de01c0677903019e65281a2a80a795f17665a
  | 6, 79 => 0x7360b028aa06d444ec1accc1a7a5cd42e060189006e128b4b8736e8026458ec063440f0961c8993b
  | 6, 80 => 0x761d57a11081e3e86b0d0246896b340684c025d2ba0063a0a60a1d8118aa5fc04018e24eec677027
  | 6, 81 => 0x1041b11406b8f35610cd7880f2510a511b51622006c250181c02185735cd889dd0681b018dd28caa
  | 6, 82 => 0x3e5a0233803c0417f2074c0a4420c06c095f4082e23101b37748097fa1c018064db368c6ec7940f
  | 6, 83 => 0xa323cec062133a01a0a0101a7c40f0fa580940f76c08c1c062a8278f81c8cc4fc4b39734312a884
  | 6, 84 => 0x681b2e0067694a019cc7361abbc2801a340241e7a045c99cd0f80a018970240876a780241acf220
  | 6, 85 => 0x20047b0d72a9cd03dcd8fc1a031de81404298fb0f81b345f37fb3d212ff831cd01a4a9ac06020dd
  | 6, 86 => 0x12420220842c1c80a4503110962057a004cfa478bca6095cd7a2b209e45734310080c40c0f7b031
  | 6, 87 => 0x779cd75510cbc1a97c066140aa341b931cdc880f735e6029f47f98576dd9734278fd0502144615de
  | 6, 88 => 0x43c1b0942713d0d611f2734282404ccfdd8404aaa1caab2c2806df209c080181a820f906de67340a
  | 6, 89 => 0x96806881d5cb9d3162200703e511037d91302006024077362701025370062aa49071f3d0110822e5
  | 6, 90 => 0x735cd4800601b43029cd0182268d03021cd032457340f52b4281c6e748080a1da114aad05d47b6ef
  | 6, 91 => 0x18dc820315fd970a1e5914316a5cdb2f0d77a4203245c081a9e41b83107009cd025ec895e503207
  | 6, 92 => 0x7374501825779f506d2c864067b1feba80689caa03ddb8c0aa01b44735cc736467364d03f25c1c00
  | 6, 93 => 0xfc6dcd06a7d0680c0244175806
  | 7, 0 => 0xd4dfd7f5de84b482a9dea9352a3751d434fd3a1bd35b1d30aaa3b4bd2b49c96092a9cdd2347d1808
  | 7, 1 => 0x7e357d8357a14aa732ded7f577d9f87ef5e7ef5708f5dd735b08f42d6a6476b59d6357d5b55d534a
  | 7, 2 => 0xabf46a14232ab472a9ccd2b65caa62d9363d4b58915f8d61fdd88ddd2264a1761abe4508c277e34b
  | 7, 3 => 0xdb760da5fbda685a15d293f6c7363e7f76908dcddacddda823d8b6937612da0aad9f647f717d9a45
  | 7, 4 => 0xdd76073023377622a806dd373dca64779cddbb22c5e127f423dc770d336f6c742d0b6e2a823a6361
  | 7, 5 => 0xde9e4ca823c96af96379daa8e93dd2d9f5277b4f375de376082aa6494b78375deddf46dd825dbb49
  | 7, 6 => 0xa3770d7a98821dedf9ccbe285e05deddf80dff4fdfb6ac94aad9b7ddf212d9245c8a8ed6645ded03
  | 7, 7 => 0x2ab8be2b89a46f879368d97887db87e1b857375ae1298db355e0c1b736c22aa6201b6a735dea6382
  | 7, 8 => 0x8f903775ab7b67e3f4fe3b8da938cd7c28a1787c14dd79314c5f7cd6349d2f6b914aad3b56db293
  | 7, 9 => 0xa3a8edc79508ddea931de534bdf65840f93c9751d41d2e4b912a823d91de37664735cde0a3e839cd
  | 7, 10 => 0xdd5fbe6765cf40637760cef9573719d5245e336484a0ed3cdda16ccddf6479398e579798b76ddf96
  | 7, 11 => 0xc7749a624408ddaa1794962afde9cde7f6cdcdcd734aae7b1d3778ed9f9d84a64e739be69ecddf57
  | 7, 12 => 0x86f53c8ba12aba1790062ab552a823e49d284b8da4767e8209e4b468fb7e8fa643777cd3dde08f8f
  | 7, 13 => 0xd69cdbf7968f81aa3664e9208b0b71e7698737a3da3902ab85dc0aab7b3dd3ba240f73e4af8d1f66
  | 7, 14 => 0xe438d2a8aa849ecbe1f8e97a8e5fa7e9823cf6588fa62e401aa6361989cde7b79e9609c5c23d6f82
  | 7, 15 => 0x77ac2eacdda60dddfb7086faadd9fb2aa3e2a81bbe37e06e12ea68d40cdd76a08d902308f2ed5f7a
  | 7, 16 => 0x8cddd4766ebb35dc5cc7935fde756962bca3abc40f6d6c7add1f4c993737e3493777801bacdaa58
  | 7, 17 => 0xecbb1da823de33ddaaaf77a58b7b5a73767df823dab70949cc84b42d274a77bb0b7b69d635eebe45
  | 7, 18 => 0xd8823dc26298a12e0b9584b4acabb3df823ea264dc23ee9ebc37503ec244dbba8e0f53a6023e437a
  | 7, 19 => 0xe0f5aee423824ddd2b8fee3b8edfb67e0aa8d9fb917a2ed75c08dde790aad236676823ea1cded342
  | 7, 20 => 0xa15cdeeaa4d99e4c741aa63a7b0ac2731ecd3f25376622aa0eddf2a8fb82e574bd43a57375be9ecc
  | 7, 21 => 0xe6423d0b3feedcdd9c232a806e4358e34aa77b69dab580180898b4fe38dd73645e0b1d2ab2ad9f3d
  | 7, 22 => 0x8c1beb4aab09ded6e58daa85731f6d7ec208df6dc7607361b40e582aa44e7bbcef34f8fb6737774
  | 7, 23 => 0x2ab7de9f46e7fc0efcdde7e1bd9c23bf781ef868ef7a7d8f9d769cd40e0908ec27375809608e35d2
  | 7, 24 => 0x77b63e4371d23927f662d40aacb9eca15fbedd03734237374bdc74f374aa2ab6a377779637ee575a
  | 7, 25 => 0x7f769f1f8ba4fb9e475af1ba874b3d2a9cde4b14d436a7efc577bc4779fbeb0ddd5fc3f0bc1c1750
  | 7, 26 => 0xd19d2d635d06de7dcb5bd977a7b362d1b35e8365dc3c877b3dd2caa914dda3a85911de2aba7f1f5a
  | 7, 27 => 0xf3352f334ef2e097f4ddf281b73658911b1ddfa6769ecd19ec40f42c674fd6b65f26ccda748dc0aa
  | 7, 28 => 0x8e6d374aa7376cf3a8ee2f75eb64483bbe749de08dcc01b6cd7f53375cdd29f6cf74f768aaf37bb
  | 7, 29 => 0xf3f6440f25e9faf7335f08df608fd0a6356d9b7308dec08e8df3dcd82103735ded4758cf5dae27c9
  | 7, 30 => 0x77823dc0dda16d8a177e9174977b4de931d77b70791ecd8b70d63427342391608c5f59a3bd1e25e4
  | 7, 31 => 0xd2f73911cdefcaa2a9d240c2308caad4685cf4239635af4b05cff88a376c08e08ea352377d19933b
  | 7, 32 => 0xd939308f52e00dd77bc9f3827d9357991d2d6caab78dd08e4508e8d7b1ccd6a12d0bae374aae636f
  | 7, 33 => 0xdcc1a7481ad2ba82ab3d84b4b77b60ed212d634a91423d934f7b35a916369b4aaf4725f4caa79252
  | 7, 34 => 0x7db6bc94dd91103d242306bd46c41aa475a37749da5cdd6b05dd2987b023374dd86e64ef5cdd50dd
  | 7, 35 => 0x86dcd7b208d9f5fd6f1708f5b2ab1d6c7852abc3dbb62d1b96d5b8dbe28e40c23e7317d2f4908cdd
  | 7, 36 => 0x6dde73358eaf4884ba7ef8aaa3bbfde7518f8aa08f3bf5797c97a8dcdb18fb2e77acc2abc2a34aa
  | 7, 37 => 0xf268d77b5b962087781b86f4b01b6a2aa097f7d1914ddf0423824aaf3f6ce361201a85cb9cdde5cd
  | 7, 38 => 0xe3771374aadac2377bd6e2caadc36a734238490373763dc3b2ea285dc7d4736857331498a5884a0e
  | 7, 39 => 0xe94ddd2af8abf7af5423c8b77c64aa98b48dfb48f474c7db6ade9b1c15d2d682306a8d79d03df208
  | 7, 40 => 0x2ab4fd23427335f2ab5a779f68f823a3425911d277bbf737172aa126c6ded6f643741aa3827df8dd
  | 7, 41 => 0xe421b86dfbda9b1cab25d6a5201bd173790849ded238df06dedb612eb78d40c23779d2e4bd37f6c2
  | 7, 42 => 0xe8a62377d47334c7374bde4dd40e3e779e408dccd7e12914dd7db57e70237b258d2f5ad99ec37423
  | 7, 43 => 0xcef2a86fd82a9d276accda823734aa9b5dee376a09705991cd77823822587ecaa8f9cd79f58f5e64
  | 7, 44 => 0xe9f5ad2dcd0180608c237361b08f48a638fd681bb7b79e9406e37d5dcf6a08fabd9e58914ddd2dcc
  | 7, 45 => 0xa375a820aa8fb6a08f5b77a45e9e12ecbdad8e8506af873771dc34f737d9daa8ea17a8792097b244
  | 7, 46 => 0xa1691d69d273103d7e857d9de7374f08f2537468736122ab4ddaa8d737698239e77bbd06c2373264
  | 7, 47 => 0x84b25c9645778aaa39e4d635a7363e77b3df40ddf0a98d24ddd61cddcc23d8cddd2293374232a823
  | 7, 48 => 0x9626274aa47b35b77b7386f586c4232abc184b77a60dd7368d08e3edaa0873006d7dd2375f6a38aa
  | 7, 49 => 0x1a1d2914aaa39cdeec1a06e627301a2ab5f73423e09f6a14aa2abaf9928ea17587b35fd21ecd236c
  | 7, 50 => 0x7b2c23741ae377084b7774bab08ebcb08237b264778233768d8f9cdedc0679f5bf5dcdabdcc96370
  | 7, 51 => 0x849e474bd7b7b252a9037edd2e1298efdb1d61cd86f92f3ecc08e5808f892aacc86e4574bbfe3425
  | 7, 52 => 0x961ec915cd74b6a98bad79103779f6daa3edae85b7a3e08e58769cce2f6373645b601a9168ef3fb2
  | 7, 53 => 0x975b7ecaad69de961dec75d237423b7a4586f6aa3b72d8e627edde74a1240f25849ecc89cce3748
  | 7, 54 => 0x377258fb6ada8ddd6c232aa627b0aa08c23779ccefdda73423d368e737253775a77806913d306dec
  | 7, 55 => 0xd69dabf6de914aa2a8aa08caa08dde730dd7b3587335f7d823d3cdd06b5abe0dd732ccd7cdd7db64
  | 7, 56 => 0xf665808d038fb89
  | 8, 0 => 0xf95b1e6fe3d8fe4f73e1d8fe3f63def8be0f7f85f6bdde17e1e6fe0f7e85f7bdde6fdcdd7da08fdb
  | 8, 1 => 0x77bdbf6b63f93d8e53dddb34dfa423f47daf6b63f63e8eff9bf60ddf9fe0377dedd7dba17e608cdd
  | 8, 2 => 0xe53d8e6c23f77e508fe2d8f4df4775f5bdc2abdbf9fdffaf9bf6b94f9fddd8caaf63e8f8beadd423
  | 8, 3 => 0x8fdffa363f63defab4df97dad8fe7f63e9f6375fb3e7fa7eceffebfb7d8fb3e4377e2fac23d8fda
  | 8, 4 => 0xfa7e3fafe8f6a85f5bd8f7febdb3e1fafe3fa023f47edf97e3a1763eff94f73e9f5bd6fafdef8be6
  | 8, 5 => 0x8e85e6fe677bdaf7f4df7bd1faf63f6b9bdd7e7fb7ebf9385fa7def73e6f70aa2a823f6be5f7bde
  | 8, 6 => 0x8fdf08fdf77823f9b6cf936cf5becd374df61b1f4685f47bfd8f85f9023fb79bf9023f7b85f9bbf
  | 8, 7 => 0xd8fe8e17bffafe0fa7da3779be15b1f9823f8bd608fe8e6f63fa363f87e7f63e1f7fe1d37e1f6bdd
  | 8, 8 => 0xe6fdef7be1f9f9bf9f9437685f9fddeffebfafeb08caaf7b75f6fd6f5b75f6f63fab75f8be3f6fed
  | 8, 9 => 0xe17ecfafe9f9be9f4423fa4aa08fd808fe5faf63f9794f976cf6bdcf63bfeffded8f4df5be0f73e0
  | 8, 10 => 0xd8fead8f9be6f63e17e7fb7dcfb42308db1f7bdae17e2f73dfeffde778aaf7f4df47daf8febf7e85
  | 8, 11 => 0x8fdee1423d8f63db3ebf7823faf63e14aafafd6f634dfa7d1fa36337423f7823d37d108fe4f5b85
  | 8, 12 => 0xf7b75f6fdcf9fdef6bde08febf7c23fafd608c23a17e877bebf8685eff9bf5bdf2abebfa023f73e6
  | 8, 13 => 0xf7b4df47eaf9c23f4785effd808c23fa7bf
  | 9, 0 => 0xa16856c685a1685db1b16c685a176ca15b1a15b16c5b16c76cdb36c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 3 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 4 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 6 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 7 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 8 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 9 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 10 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 11 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 12 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 13 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 14 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 15 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 16 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 17 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 142 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 142 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1219 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 1216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1219 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 (range_split z5_416 z5_432)))) (range_split (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592)))))) (range_split (range_split (range_split (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)) (range_split (range_split z5_672 z5_688) (range_split z5_704 (range_split z5_720 z5_736)))) (range_split (range_split (range_split z5_752 z5_768) (range_split z5_784 (range_split z5_800 z5_816))) (range_split (range_split z5_832 z5_848) (range_split z5_864 (range_split z5_880 z5_896))))) (range_split (range_split (range_split (range_split z5_912 z5_928) (range_split z5_944 (range_split z5_960 z5_976))) (range_split (range_split z5_992 z5_1008) (range_split z5_1024 (range_split z5_1040 z5_1056)))) (range_split (range_split (range_split z5_1072 z5_1088) (range_split z5_1104 (range_split z5_1120 z5_1136))) (range_split (range_split z5_1152 z5_1168) (range_split z5_1184 (range_split z5_1200 z5_1216)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1769 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1760 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1769 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)))))) (range_split (range_split (range_split (range_split (range_split z6_880 (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 z6_976))) (range_split (range_split z6_992 (range_split z6_1008 z6_1024)) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 z6_1088)))) (range_split (range_split (range_split z6_1104 (range_split z6_1120 z6_1136)) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 z6_1200))) (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split (range_split z6_1264 z6_1280) (range_split z6_1296 z6_1312))))) (range_split (range_split (range_split (range_split z6_1328 (range_split z6_1344 z6_1360)) (range_split (range_split z6_1376 z6_1392) (range_split z6_1408 z6_1424))) (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split (range_split z6_1488 z6_1504) (range_split z6_1520 z6_1536)))) (range_split (range_split (range_split z6_1552 (range_split z6_1568 z6_1584)) (range_split (range_split z6_1600 z6_1616) (range_split z6_1632 z6_1648))) (range_split (range_split z6_1664 (range_split z6_1680 z6_1696)) (range_split (range_split z6_1712 z6_1728) (range_split z6_1744 z6_1760)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 663 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 663 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 137 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 128 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 137 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 14 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (68399115175941890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_130395__k11_aux

theorem PEqualNP.Outside.V_meta_130395__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68399115175941890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68399115175941890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130395__k11_aux.upper, PEqualNP.Outside.V_meta_130395__k11_aux.lower⟩
