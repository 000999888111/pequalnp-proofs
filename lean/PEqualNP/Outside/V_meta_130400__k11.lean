import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130400__k11_aux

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

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3c3c0000fcfc00003c3c0000fcfc00003c3c0000fcfc00003c3c0000fcfc0000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff0ff00fff0ff000ff0ff00fff0ff000ff0ff00fff0ff000ff0ff00fff0ff00
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x3c3c0000545400003c3c0000545400003c3c0000545400003c3c000054540000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff0ff00555055000ff0ff00555055000ff0ff00555055000ff0ff0055505500
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf3cff00fffcff000f3cff00fffcff000f3cff00fffcff000f3cff00fffcff00
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf3cff00555455000f3cff00555455000f3cff00555455000f3cff0055545500
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_54
def pairsG : List (Nat × Nat) := [(2, 18), (4, 20), (6, 22), (16, 18), (16, 20), (54, 22), (34, 50), (36, 52), (48, 50), (48, 52), (54, 50), (54, 52)]
def r1sG : List Nat := [2, 4, 6, 16, 16, 54, 34, 36, 48, 48, 54, 54]
def r2sG : List Nat := [18, 20, 22, 18, 20, 22, 50, 52, 50, 52, 50, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [59606463287826]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcc982595
  | 4, 0 => 0xd19745bbcc6fe53986e9c2f83eaa6019359d7af42e6351430ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x220022002200235400000154000280028002800284400440044004400000000aa00ab54015400000002800000028000044000000440000
  | 0, 1 => 0x15400000156a80000000000044004400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x254a4695442654465484265742614465434
  | 5, 0, 0 => 0x26544
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x39af38ca6c6501ffe0c20c20
  | 0, 1 => 0xc7f20c60
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa92fffab656d03ffc0ab656d
  | 0, 1 => 0xfc0540
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 8), (4, 12), (4, 20), (16, 20), (16, 24), (60, 28), (32, 40), (36, 44), (36, 52), (60, 44), (48, 52), (48, 56), (60, 52), (60, 56)]
def r1sG : List Nat := [0, 4, 4, 16, 16, 60, 32, 36, 36, 60, 48, 48, 60, 60]
def r2sG : List Nat := [8, 12, 20, 20, 24, 28, 40, 44, 52, 44, 52, 56, 52, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [66229402863624]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff1f25c3d5f5e0a383bd9ee67fb884e657ed3edb1c4953a10c7f4cda
  | 4, 0 => 0x9e6391f7872987d5729331ec5b2e585d57ed3edb27253feb19c518d4164ec41e
  | 5, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000004400440000000002020000000000001111111100000000080888880808888c400440044004402020000020200000000000011111111
  | 0, 1 => 0x1111000011118888000088880004444000000000002020202020202020011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4183271326132153421342332103
  | 4, 0, 0 => 0xb2694429c44b2944b21404213b29044b984ba294
  | 5, 0, 0 => 0x4b294
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xce83220c883fe0377f220c88001f
  | 0, 1 => 0x1c7f8e3e20ce98ddf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e02ac05403fc0ab4eaf354b003f
  | 0, 1 => 0x2c3f4f3d005eb950c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 6 := S_60.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 18), (4, 20), (6, 22), (16, 18), (16, 20), (19, 18), (19, 51), (21, 20), (21, 53), (23, 22), (54, 22), (34, 50), (35, 51), (36, 52), (37, 53), (48, 50), (48, 52), (49, 51), (49, 53), (54, 50), (55, 51), (54, 52), (55, 53)]
def r1sG : List Nat := [2, 4, 6, 16, 16, 19, 19, 21, 21, 23, 54, 34, 35, 36, 37, 48, 48, 49, 49, 54, 55, 54, 55]
def r2sG : List Nat := [18, 20, 22, 18, 20, 18, 51, 20, 53, 22, 22, 50, 51, 52, 53, 50, 52, 51, 53, 50, 51, 52, 53]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [60710286660114]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 103
  | 5 => 526
  | 6 => 308
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x812077237f0c01e079864f1e797442f778b1f0fb773822fd75b49de67527bfb2743bba81701a2c696f9e9b026a5ae469690eda3468a1782f6811fd0164d0aa426491b03a62bc0dcd613414f35dfef7215d8f28c75c4a92de5c2de0b95a1228ea58ef4c1f57ce334256e3a91e566179cc55a929174f97787e4d9595b94a973ae649035b3048caa22647de9cf540e54e493f55b9483f220d953dd2716f3710e1962d967c5e2c9174b02b5ba5c928e3b649240786021fac72861e463aae1c1a10f0173b650815f39611155b3a3815141cbe13ddc9c113b421241097041b0e1310700e0337640d47b5b40c856cba0b888f87097593bf02c85a4902a9da3a013af977
  | 4, 1 => 0xfa363cd9f45a5dd3f4264efbedf6c001ebab4eabea769332e9bda185e660063ee23d987ddc29dc1edbf99217da7577dbda3c38a7d7009f0ad6e83669d3c19077d10d4e20d0e62028cd33a502c71bb8a7c6e97369c33b30ecc1b9a271c0bcc53ebd62bd38b5f8de85b2c932a8af6b9761a5540fa09d6fb58b937e2012933f01bb8fe82b738dafc17f8b0f47cc8804c294851620ce8341227e819b7465
  | 5, 0 => 0x113aa25d11264430111a234f10f1d9f410d7a64f109eab7a10773ac51003df1c0fe9ab770fe127090fd19cec0fc6f3640fbb1d040f60a4d10f3266b10f31ae2c0f0af0600ebbc8470e24552e0e1da1900e1310700df494e00d8c83590d0ceea50cda5d180c8ccfdc0c824e850b888f870b7ebe590b7c1cf10afb9ab90af539ad0abfa26b0ab156110aa408920a97226c0a6e0b6e09dfb4e309dbaf8009b478de099a453908f96f7a08a6675b089ae14207ed7a4e078a2e57065fc7e10633c5130615507205af0c7f046f0bf6042d008103f44777033abe290335321702e5be88027e50a601ea025e016f7f48015ba87a014eb0a200d6599000759248003124ea
  | 5, 1 => 0x25b374f2258489ba2506b80624b46923245cbb2f23cb1d802352f7d622f0795f22d40473228afe40225f19f82242489f21c92a1421a445e6219395b8218f9d192156cddc1ffa4f931ff2bf641feae6b71fde1f051ec068cf1e2da31e1de5b31e1db11d051d70f65c1cc077371c95241d1c8d4b701c0e812f1b54a9c11b0ce9d91ad007d71a5b5eb71a5634a2192493dd18adfa9518ab0a551831440d1774382f168566b51675fdd916591a311635af2f156da773152e2ee214fc73741495d3091483df771470ca40144eb58f143811361418f1701403c47b137d3d241369b9ae13186292130f2e1712eeb9f512d813e811e906ac11927a61118b1f1d114f0cab
  | 5, 2 => 0x407e1aac3fa334e33e6ac7cf3e4624383dab58b53d81a29f3d676efa3cc4043f3c4a1c743bc044f03bbaa40f3afd143e3a8172ba3a73c2063a35a73139fd607639e55ccf398c5f8d38d4a9e4367929d4364b7a6735c733cc3574162a3503d35934cea113340b277833dede7b33b188963354132d32d53396324de3df31d366d830f417a530de433730c0be53309a0e6e30516503303e19522fc3c6682f5ee2712ecd18682e297cdd2dfc78132d967c5e2cd1152f2c8252af2c5a69f82be99c572bcc0d812b9a21522b66a2db2b59b8352b43d1ba2aee4bc92ac9351b2a963e9a2a55eff029b4d32328a42038282aa73527b801ee2781370e2767036926cc8870
  | 5, 3 => 0x5e8dfc2a5e58aac65e2317735dc56fd35cbb49bc5cb4bce85c4a92de5aec6c185ac903325a8a3fc75897132c5878d24c5846fa2d57cd506c579ceba0577906125708cc135705b2c256451768562535af54e621bd54e3c1e854bd32e854b94965546fb525540c4f1f53371376518c533e4feb66ea4ef47c3c4edd83544ed2114f4ea7c5634e58678e4d6a3b334c8f48434bc00de94ba5da444b4161f04b0381e64afacc474aad92f74a7970f049a574a349841e574916dce848af5d5348947c2748672979474a2cf846dc57d84638ed1d45f052a7453857c84536e0e0451f143f4514586644e74d1044d5498d4477a2814464b83a418c2a6840cbe54640952ec2
  | 5, 4 => 0x7ce347c27be66a8f7be3dcdc7b26855a7ae6ffa97ad90671793cec1378f320d278ddb9c277f4e05077ef6f8477c8838876cffe6576a4cd237673fc5975801e7b75640c547549d8af7447e9ae743925c473eaf760717386e7712742f9712283d670f1a600708d6451701a2c696eafe3d76e2de41c6df2d7f96deb3c496c85ce2e6bed912d6b5248906b3fb8bc6a953cb269c9c4ab698dcde1695c9b0368dd249b688ac3ec6811fd01663eaa766630329a65e97d1965c88be865b37ee46511c49064f790eb64b37ee4633c21ea629a42296278a84f60b0ef5a607db4f1601e2a466018e5035fc4b3415f932acd5f214d135f10fb7b5eeb8f225ee665c65e9b6fa1
  | 5, 5 => 0x9ba073789a8315989a065f1099d9105397cdf51c9713ce8c96c424779619447f9615cd07960d2c39959f1d2c956e113494e4491a93d82b8b93b6334593679564933f01bb922a445b9211dbba91e0db2b91bdccfb91a8222190b44443900c4ea58f1cbef18f028b4c8e0ead6e8d2711818cfdfa838cf7c99e8c2a344e8a4e62e48a4af61489cff6c5899a2e578999395788e957fc88a5ee63885206a28616784685e7713684f46b5b84536ba98450b99f83ff6e5d83e0d7838323cba582d024988235d0cd821318ba816458628162c43880b7ab8b8082775880205db67ffbdd637fee61917fe7a4ac7fd324667ebec18d7e64d63d7dae0ea27d1015567ce5968a
  | 5, 6 => 0xc0912a16c0461c0ec02275dbbf0963b6befc7227be0ee96bbe053fadbd1161cfbbabc86fbaba839cba5e2504b93055dbb84e44d7b83d79a9b59fecddb56a2eecb50c9bf4b3e93abfb3386464b2425196b2133455b20c93a5b1af00adb17ef82ab1129fbdb04d3b1caffe97e0afb39450af9c142faf4377c3aeea590dadf650b7adc175eeadae2a3dac44c238ac275d10ab998dc8ab340f4daa9a0a95aa33545baa0d13c0a9fff9b7a631d632a5fe5cc8a5a03883a59acd1aa547418fa52812d9a488c030a43434fba26e0e1aa228bd4aa1e6ffbfa1cf9611a1cccc1aa177e6efa1180a5f9fcf2ae39fbe7ab59c9cae909c7247639c635fb29bedacc89bd98b61
  | 5, 7 => 0xf58f129df5389473f3843926f29699b3f1b7fa99eec09544ee4df697ee318f9bec26b915e9e6352ee8dedd4de8c59e09e767e305e68899e7e59b5ebbe5812b16e3a5b14be23dc374e2238fcfe1f362b5e0481604df4b38d1dc711226dc5ba00ddb4af0d6db2b81bdda7577dbd995a1d7d95071c6d948656ad851d1dfd3ecc7c7d139ec44cff53c47ce630136cdcecd63cdcb7877cc7ec2d7cc38d61ecc1ea279cad0e089cac8f1c1ca9b2298c9fdf71ec9dd57eac9c02d9ec98a6fadc983d8ffc96c46edc92cdcb5c8bf39a4c88041bcc7c25c71c7af0354c7555c86c6123ee7c4ba3de3c346c10dc281578ac25cbe2fc22c4a52c1bd7908c1a046dbc0bcc53e
  | 5, 8 => 0xfe789170fd09df82fba6b2a3fb8ceb16fa81412dfa7f5e99fa74912cf9bb9f7cf8ecade4f8896ba7f849175cf814f39ef7c5f20cf6acfcfe
  | 6, 0 => 0x1b58d5fa1b3fc82618ef1524186a9eb3183709d61831440d180b7bd417fcb753177d485b1774382f161611691570480014a6b2341470ca401438113613d1ffbe13a671bc130f2e1712c3ee3b12c3ea39128b312f1249c6e81212acb911927a61111a234f10aca41e1085cab81056e1ad0ffabc5e0fe011240fa80a5c0f7a2c460e50dca60d4f08d70cc71c2a0ca1288b0b150c3b0a5e13fe09fa3b3c09b478de099a45390893e08407b8ed940728131f059a60b204e9a550049f74ca046f0bf603f2196303de45710322b61c02faf5b5027e50a602524f20021182490205fd2901e5f4470176ab71014eb0a20100cf5e00d1709f0096414b00804d26003dfdb7
  | 6, 1 => 0x42749a4640c6c33940952ec23f1df3553f020b743d7cca673c6c177c3c61b9213c610a453c111c863c031f573afeb71c3aa3c6ac39f23b4437f33d3e379e153f375c925536efdfdd367929d435c853793580ea2a341cc623340939e431d366d83135faf8303e1952302eb0762f7892332e91394b2e297cdd2d0dfcc72cd1152f2c7c9cd62c1af6ec2bb2598e2b4844bd2b43d1ba2b2435282afc17e62ad5bb5b2aa7dd452aa13bac2a78abc32a28e49a299088c12932dee3284bd6bb27b801ee27af737f26f831bc2659db2825dd97ca25905e7a24ee3b7424cce4df245cbb2f2352f7d622afdb28225f19f821ce839f20430dda1e286fb21c0f70781bda94ab
  | 6, 2 => 0x74c71c52737c8a957325903172c2b7ec72908bda71c560af70c17eb0704b57ba6edab9be6ec086196e9c74856e98fec86d263ee76beba39968c866b2688ac3ec68111a2b67d0cec2656acb6b650a9fb564ee17b564b37ee463cc237f63a4733163069edd60db804460769a71602887c15fd736de5f214d135eeb8f225e8dfc2a5d0008a45c4907235bef55b95acf0d6c5a3bd4ed578d0503568436f9566a035455bbd1f453f2752253a251f4535d14a65246f923511544f25097b6854f3d47dc4eae918e4e181c254d6a3b334c8de63349a9e3904973cb5a47cf14f8479e5ac546deb41c4578083544f99c1644a985df447179b144608fe2441b94134398d2f4
  | 6, 3 => 0xa9ea3a95a912d827a8dcd677a82ef62ba538f599a52812d9a3c9ec13a26e0e1aa1722eea9fcf2ae39e3895129adf2fac996aad2397819465959f1d2c9519b073941ee1eb93b4ad2793679564928aab739256e27992096e9e91a8222191225c2090f8bbb390217cb18ffb421a8f79c49e8f1cbef18f028b4c8ec5f9f58df1d8618d2711818d251d198cef5f288c2a344e8ad5df2887e8588e85f29712856379f18544b8f782112b2681b23dce811e803b809ef1337fbd10297fb17ead7e36a1b87df95a5e7dac210e7ce8a7737cd87af27cb261947c7dae347c53e3667c315aec7be66a8f7ad9067179d197a0797adfab792c266a7673fc5975a9ceb274ef8822
  | 6, 4 => 0xfa846335f903eb6ef891144bf78c8e74f6c914d9f283035fec090fb3e9a5e9c5e9576554e6835d86e540dfade3e7d248e2a8d418e25e28a0df4b38d1de1e2226dd9e58cada7577dbd797c291d3806238d32be2dfd26faf4dd1cd36f1d071de20c96c46edc8f59dbdc7af0354c1ead472c1d0a0cdc16b656ac13ef5c3c05ab27fbf413fccbef1a836be4f6e8cbe053fadbde63789bb2ae187baf1d345ba2e0454b9c2216cb8148454b5e40242b3498c44b0102358af54e788aeff706daeadde77acfc0ebfac3a71beab525bfcaa19ff0e
  | 7, 0 => 0xfc6186b5f903eb6ef7570b67d1cd36f1bef1a836ba2e0454a5e2e6eb963660d1959f1d2c8c2a344e67d0cec255bbd1f444608fe22932dee327b801ee2659db282352f7d61249c6e811927a611081c7760893e0840322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00cc00000000aa00aa00aa00aacc000000cc0000a8008800a80088ff00ff00000000f0000000f00000cc00c000cc00c055005500550055
  | 0, 1 => 0xf00ff000f00ffa800a800a800a80000ff00ff00ffff000000000000f000f000f000f0aa00ff00aa00fff0000f00f0000fcc00cc00cc00cc
  | 0, 2 => 0xff00ffff00ff00aa00aaff000000cc0000cc00cc00000000ee00aa00000000fc000000fc0000c000c000c000c0aa000000aa0000
  | 0, 3 => 0x550055f000c000f000c0fc00cc00000000c0000000c000000000ff00ff0000aa00a000aa00a0ff00f0000000003300ff003300ff
  | 0, 4 => 0xff0000000000ffff00aa00aa00aaf000ff00f000ffcc00ff00cc00ffff000000ff000033003300cc00ccff000000aa000000000000ff0000
  | 0, 5 => 0xff00ff00550000a8000000a80000ee00ee00aa00aa55000000550000f000f000f00000cc00cc00cc0000f000a000f000a0cc008800cc0088
  | 0, 6 => 0x3c003c003c003c33003300330033f000c000f00000ff00ff000000fff000f0000f000fff00aa0000000000000000aa00aa0000ff00aa00ff
  | 0, 7 => 0xfc000000000000fc00fc00000000aa00aa00aa000033003f0033003ffa00fa00000000aa00aa00aa00ffff00ff00aa0000fa00aa00aa00aa
  | 0, 8 => 0x3f003f003f003ff000f000000000aa008800aa0088ff00ff00aa00ff3300cc003300cc55005500550000ff00ff00f00000f0000000000000
  | 0, 9 => 0xf000fc00f000fc0000ff000000ffff00f000ff00f0ee00ee0000000000000000550000c300c300c300c30300ff000300ffc000c000000000
  | 0, 10 => 0xf000f000f000fff00ff0000000ffc00fc00fc00fcff00f000ff0000ff00cc00ff00ccff00fc00000000ff00ff00ff0000ff00ff00cc0000
  | 0, 11 => 0xcc00cc00880088ff003300000000f000f000f000a0ff00ff00cc00cca800a000a800a0bb00bb00aa00aaff003300ff0033ff000f00ff000f
  | 0, 12 => 0xff00ff00f000f00000ff0000000000000f00ff00fffc00cc00fc00cccc00cc00cc008800000000ff00aa0000f0000000f0ff00ff00ee00ee
  | 0, 13 => 0xfe00fe00aa00aa0f0000000f000000005500550055f000f000f000fff0000000f000f0f000f00030003000000000f000f0cc00dd00cc00dd
  | 0, 14 => 0xff00c000ff0000ff00aa00ff00aa330033003300ff5500500055005000000000fa00faff00f000f000f0aa00bb00aa00bb00000000ff00cc
  | 0, 15 => 0xfa000000aa0000ff00ff00c000c0ff00ff000500050f000f00ff00ff0f000c000f000cfc00f000000000cc00cc00fc00fc0f005f000f005f
  | 1, 0 => 0x33000000330000ff00ff000000f0ff00ff00030003f000ff00f000f0cc00c800cc00c8fa00aa00000000f0003000f00030aa000000aa00aa
  | 1, 1 => 0xff00cc00ff00000f000f000f0000000000000000ffcc000c00cc000cfa00aa00fa00aaff000000ff00fffa00fa00aa00aaff00ee00000000
  | 1, 2 => 0xfc00fc00a800a8ff00ff000f000f0f000f00000000fa00fa00fa00faf000f000a000a0ff00ff00ff00aacc00ff00cc00ccff00ee00aa00aa
  | 1, 3 => 0xcc0000000000000000cc000000ccff000000f00000fe000000fe0000f000f000ff00ffff00cc00aa0088fc00f000fc00f0000000005500ff
  | 1, 4 => 0xff000300ff0003aa00ff00aa00aacc00cc000c000cea00ea00000000ff000f000000000000ff005500ff1100110055005503000300ff00ff
  | 1, 5 => 0xff000000fc0000fc00fc00cc00ccff00c000ff00c0ee00000000000000000000fc00fc030003000300030000aa00aa00aaaa00ee00aa00ee
  | 1, 6 => 0xff00c00000000000005500000055fa00f000aa0000cf00cf00cf00cf0c000c000c000ccc00cf00cc00cfaa000a00aa000aff00cc00cc00cc
  | 1, 7 => 0xab00ab00ab00abee000000ee000033002200330022fe00fe0000000000000f0000000f05000500ff00ff000000000f000f54005400540054
  | 1, 8 => 0x300030003000300000fc000000fc00005500ff00ff00000000aa0000ea00ea00aa00aaa000a000aa00aaff00ff00000055f000f000f000c0
  | 1, 9 => 0xcc00ccff00ff00ff00ccff00ff00fc00fcee00ee00ee00eec800c800c800c8af00af00af00afcc00cc00ff00ffff00ff00330033
  | 1, 10 => 0x33003300000000fe00fe00fe00feea00ea00ea00eaaa00aa00ff00ffff00fc00ff00fcff00ee00ff00eef300f300f300f305000500050005
  | 1, 11 => 0xcc00cc00c000c000003300000033fa000000fa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0205004190201064030201104020618174160c020541502140640213050640312110640305100f40302050e40b080a0d40c0b080a4030908064070205064030205044030201004
  | 4, 0, 1 => 0x260c020540302050a40325240a40312110e40c0b050a4230b06224210b082040302051f41603020540201061740c0205104031e061841d020506403121c0640b08061b40302051a4
  | 4, 0, 2 => 0x312110040326020541603121140b08301742f0c0b0840205061740306180f40302052e403022d0540c02082c40c2b2a0640c1e050640c02280640c022a0640c2928064270b08064
  | 4, 0, 3 => 0x3903020540338020540c02061840323063740312111040c0b0a364033505064340205064342524064031e050642333080643202050640b082c0d40302053140c0b082c4032102054
  | 4, 0, 4 => 0xc02050640c0b084244140050640205001741602051740302052c43f02050643e02050640302061841211061740312112e40302053d40c25080a40302063c43b02050640c0b083a4
  | 4, 0, 5 => 0x160302184031206474030b0830434210b084030205064124614064020506204031e054540c0b2c364123f11064440c0b084030b064343e121106402051017416031e0540205060d4
  | 4, 0, 6 => 0xc0b084b40c121106403234a064031106494031248064020517314030200184
  | 5, 0, 0 => 0x30205060f50354020806503530b0506526230c02085032302080a552230b080655103210b08503230b084b503230b081f550230b14065034f08064e5034d02081a5032302063651923020806503230b01005230b2d4c085
  | 5, 0, 1 => 0x3590208065230806570d5230c0b2d0850b08060d4e5032508104e5035805065750c0b080a065230c08065750c0b08064e556230b08065230c250806503232b063650312020806503232b0810503550205065030b0206185
  | 5, 0, 2 => 0x6003230b5f55e230b080650325080a4e5230b0636205000312110641603235d0855c030205065230b081020503230b055b5030636574e503230b050e5000c0b080a4032506364e5030810574e5032908064e503230b085a5
  | 5, 0, 3 => 0x323641106516340b084e519230b08065230636571750b06364e17503230b63065230b080662503230618575030b06184e523081057175230b13050650b08104e175510c0b083d52329080617503080a574e503250806615
  | 5, 0, 4 => 0x340b08004e526230c0b085230b061817503230b080a50323022d08503230b680650b080a4e1756723400806516230c0b055030208064e523150b1406516034d02085030b080a66503230b06365230c1e08065230b0806655
  | 5, 0, 5 => 0x16032355115032b08064e5230c0b0831503230b2a3d503236b0806503236a0806503120b080652302080617523210c0b085230c0b05005030b05060f5034d020800526230b080d519230b01065230b086931503230b01105
  | 5, 0, 6 => 0x1607230b08503232102085030b24004e5032302050050b08064e205232b08061750323551100503262302085030b020106532232908065230c08066e516030b244e516032302055230c0b086d503230b051a503236c08065
  | 5, 0, 7 => 0x3120811065322302080657223460806507230b0800503230b2d08503230208315030b08064e503230b087150323641c065230b08067050323250806503236f0b085510c0b2a0652508064e175230b36173155c230214065
  | 5, 0, 8 => 0x230b010617503770b08065034d0206365760c0b0506503231e080654d19020806503230b06755230c0b05105034d0208105340b06364e5340b08104e503230b08745230b080617503230106575030b01064e5230b0806735
  | 5, 0, 9 => 0x3020500403233508065230c380b085230b0820315342302080650323210b085672308067c5032308067b5237a0b080650326230b085230b7906175001603020541603230b05503230806785340b080a4e516030205065
  | 5, 0, 10 => 0x7230b06365030c0b080a507230b08105032308066e503230b051f503230b086d57e16230b08507230b0845503760205065032302051057d230b080650c0b02050650b084e1731539230c0b085032355111055c230b14065
  | 5, 0, 11 => 0x3230b0545523820b08065233b0208065340b080666503238106365230c05065750c0b05064e5230c0b083d5390323020850323022406503120205065230b0880175342508064e503237f0b0850323380208503551211065
  | 5, 0, 12 => 0x323020687586230b08065030205064e5032302083d5032524064e585230b0806516030208055035511064e50003020510419230b05065230c08060f5038408064e503230b0e3654d02080617503230b8306534230b08065
  | 5, 0, 13 => 0x233e0208065230c0b00365030b0205065038b020506507230806575070b08064e52302050617503120b080e516230c0b36516760c0b0850323380b0858a0b0806205235511061750323890208588230b0806503020805005
  | 5, 0, 14 => 0x230c0b082c544030b084e503232928065030b080e4e503230b91065230c0b280650390230b0858f0c0b0806516032302365032308068e503230b1a3650c0b08068d50364020506503230b8c065510c0208065230c0b2a065
  | 5, 0, 15 => 0x32308060f5032302280650399020806503020506365160c0b084e503020805105000205061740302051106503230b08985230b080e1750323970b085962308069550323022a0650323020036503239493085920c0b08065
  | 5, 1, 0 => 0x30b081a4e51603230b365760c0b06365237a0b05065230c0b10365039d0b05065032302082c5510b08060d50c0b08004e5039c0b0806503232b2a065510c0b0806503231e05065233e0b08065239b0806695039a230b085
  | 5, 1, 1 => 0x32302103651603120b08503230b08a1516230208175230b0806a05030208004e5230b081a175233f0b0806503230b2a065000c0b082c42f03230b085160302084e5340c0b080650302059f065030208069e50323081a575
  | 5, 1, 2 => 0x230c06365750c0b06364e54434230b0850c0b08104e50208050617523024c08065230ba40806541234008065a323080657503230b08a2500031e0506403120b0800503230b361f523020800175030b06188750302051c065
  | 5, 1, 3 => 0x230208060d5230c0208065230b080da9503231106aa5230c0b08a9516230b0817503230b08a85030214050650323250800503a70b080650c0b080a4e503230b08a650323a50657503230b5a36516030b084e516032325085
  | 5, 1, 4 => 0x3230206185230208101750302080a4e50312460806523553e1106503ad020806526230c0b365230bac08065030b084e1f503230b0a36576260c0b085030206364e51603231e085030208104e59007230b085230b0806ab5
  | 5, 1, 5 => 0x3230b083a503531e05065160323086e503af0b080651632230b085034d08060f55c230b140050c2508064e523ae0b140655c16230b145230b08171f503230b063c503234f0806503120b063652302063617503120b08105
  | 5, 1, 6 => 0x302061842302080620503231e08455260c0b084e5233e0b080e5030b080a4e5032325080a503230b2d36503230636575030b06364e503232506365230b08060d503232508105032308006e5230c0b0806503020506175
  | 5, 1, 7 => 0x376210b085236b0806175120b08061750326230b36503120b082e534230b08005b0230b9f06503250208065030c0b082c5230b080a17503230208065410302050650208064e175235546140651634230b085230b0636175
  | 5, 1, 8 => 0x230b081431523250806175230b0806205032306366e503232d0857516233b0b085030b2d084e532230b06365032308106e5032508064e503230b36315032308b15755c230b14105510302050650323210b36503235506475
  | 5, 1, 9 => 0x340208064e503210b084e534230b0636503230b7906503260b084e534230b0810592160c0b085030208066e50323b406b3567234606365230b2d081754d0c02080652302081731503230bb2065032355480650b08064e175
  | 5, 1, 10 => 0x32308000f50308066e4e5320b08064e551160c0b08523210b0817516233e0b085160323080f5030b084e3150c0b0806b655c230b2d14526230b08175230c02050650323b50b0855c0b14064e534230b080a5230c5511065
  | 5, 1, 11 => 0x23460806b95760c0b2806503230b08b8503230b2a005230c0b080e52632230b085340b08064e5342325080651603230b2a5b7230b08065233b0b06365030224064e52308066e1753903230b365510c0b08005233e0b08005
  | 5, 1, 12 => 0x3230205065032308100f50b08060d205032325240650c0b08062050323551106503230b06bd503230b08425860b08064e523bc0b0806503020806bb50302080106503230b3d3651603230b285230b0806ba5000c0205064
  | 5, 1, 13 => 0x3e120b08065c1230b0806539230b08175230c0b081a503590b068750323c008065233b08065753b0b08064e5510c0b0636503940205065233e0b0636539030b084e503230b08bf5510c0b08105233e0b081050302be08065
  | 5, 1, 14 => 0x230b08000d51603233657516030b364e503230bc308516230b080d516230c0b08503230b2c3653e0b08064e5236f3e0b085123f0b08065000302050644403230b085230b08c21750323551c065230b083d175030b083d4e5
  | 5, 1, 15 => 0x16230b08205030b08a64e5034d0205065230b082c17544340b084e5030c0205065230b0806c55030b082c4e503232806575230b0036175230b0820c45230c0b081f551260c0b08516230b3617503230036575030b00364e5
  | 5, 2, 0 => 0xc120b08065032312110650b08004e1759203210b085032355110e5230c0b080a5030b0806c6503231036575230b0800205760b08060d5160b084e175030b0806495230b08100d5030b08a84e5
  | 6, 0, 0 => 0x3230b0848066230b4608061766703230b0806603230bc9080660003230b081f5c803230b0806603230b063657603230208064e60323940b0636603230b0806c76000323020636503230b081057603230b08061f6034d230b081a603230b29080660003230208105
  | 6, 0, 1 => 0x3230b08cb0661603230c0b0865c03230b05066230c0b0811066032364020806603230b08ca0660359230b0806600230c0806575000c0b08064e503230b020806603238b02080660323120b080660323550b050660354230b080660323550b080e60003530b05065
  | 6, 0, 2 => 0x3940b08064e600030208064e503250b08064e626230c0b0806603230b080a06603230b08064e616034d230b0860003230b063650019230b0806503230c0b08006cd03230b080667e03230b08066030b08064e66603230b2b0806603230bcc06366230c0b0806366
  | 6, 0, 3 => 0x323640b08066230b080617cf603230208063665103230b083d6230b0806571760003120b0806523940b080617603238b0b08066230c0b089f06600230208061750323020811066034d230b08006ce03230b080660026230c0b0850003230b080a5030b0806574e6
  | 6, 0, 4 => 0x32302081c06603230806576e603230b081106603230c0b0636603760c0b08066160323550b08603230c0b081060003230b2d08500030b08064e503230b2d0806600032325080656003230b080660323d10b0806603230b0806d0603530b080506603239d0b08066
  | 6, 0, 5 => 0x326230b080665c1603230b0861603230b930860353230b063660003231e080651603230b0506603d2230b0806603230bcc14066230c0b0814066034d230b063665103230b2a0664d19230b08066034d230b0810603230b08063660323550b0800600230b0806175
  | 6, 0, 6 => 0xb0230c0b080666703230b0506600032308066e50032230b080650323890b4608603230208140660376230b05066005c230b1406503230b089f066000323210b0850003230b050055c03230b080060323210b08066000326230b0850323ae0b08066001603230b055
  | 6, 0, 7 => 0x326230c0b0864d230b08061760034230b080650319230b0806623943b0b080660323550b063660323550b08106034d0b08064e603230b0205066038a230b08066230c0b080617603235546080660323550b11066960323080657603230b081c066030c0b08064e6
  | 6, 0, 8 => 0x233b0b0806551230c0b0806600030b0205065003903230b08503d3230b080665c230b081406603230b08050060323b40806576032302400806603230208061760353231e080665c03230b063661603230b0805603230b08140660355120b080665c03230b08106
  | 6, 0, 9 => 0x3230b050636603230b08d406603230b08051065c230b080617603230b08068d651032302080665c032308065765c030b08064e603230b08061761603230b081f623550b0806176160376230b086230b08061720603b0230b08066410323020806603550b08064e6
  | 6, 0, 10 => 0x3230b003655103230b080661603230b084e6030b02080506603230b08069e6001603230b3650332230b0806603230b24080661603230b063664103230b0806603230806579569203230b080665c03230b1406600510c0b0806500233e0b0806500032308060f5
  | 6, 0, 11 => 0x16030b08064e603230b08067c6230b080506176239b0b080617603230bd50806603234602080660003230b082c503230b08068760323080506576030b0805064e60003230b280653403230b0806603230b0636c760376230b0636603230b08004e60003230b2a065
  | 6, 0, 12 => 0x3230b06364e603760b08064e603230b08104e603230b081100603233b0b08066230c940b080661603230b083660003230b1036500230c02080650016230b0817500030b08004e51603230b0811616230b08061760016030b084e50359230b06366601603230b086
  | 6, 0, 13 => 0x230b08060d551030c0b0806603233e0b0806600230c0b0806523553e0b08066032308ca06576032394020806603230b0806b9603230b0806aa676230b0806176160323210b0860323d60b0806603230b080a4e603ad230b0806603230b080036600230b0800175
  | 6, 0, 14 => 0x230b08064e176032302cc0806600230b063617503230b080666600230b081017503230b110636600030b080a4e50323d80b0806603230b08111067632230b08066030b080a064e603230b0806d76000323063657500030b06364e503232508064e600030b08104e5
  | 6, 0, 15 => 0x3230c020806603230b085f0661603230b08176230b0811061764d230c0b08066000b08064e175030b0811064e600230b0806205230c0b08060d600032508064e503230b1e0806603230b081400603230b0806cf61603230b08146000323020806503230b0806d96
  | 6, 1, 0 => 0x8a230b080617603230b08060d6511603230b08603230c0b0806603230b0806b66230c550b0806600230b0817315921603230b08603230b1406366035323020806603230b0814106034d23020806634230b08064e603230b080017603230b08da06603230b0806186
  | 6, 1, 1 => 0x30b08064e1765103230b081060323550b0806603230b080620600032302050650376230b2806600032355110650323081406576030b0814064e603230b063617603230208060f603230b08101765c230c0b08066034d230b080665103230b0800600340b08064e5
  | 6, 1, 2 => 0x230c0b08105230b46081406634030b08064e651230b0806176160323940b08676230c0b0806651030b08064e603230b081731600230c0b08005030b08064e9e60016230c0b085230b08d40617616230c0b080660000030205064230c0b08050665103230b06366
  | 6, 1, 3 => 0x3230b0806476001603230b085230c0b08064e600760c0b08065
  | 7, 0, 0 => 0x323940b08066000323020806500230c0b080655103230b0806603230b080617603230b081406603230b080636600230b080617503230b081106600030b08064e503230b08064e60003230b063650003230b0810503230b02080666703230b080660376230b08066
  | 7, 0, 1 => 0x3230b08005001603230b0851603230b080660323550b08066034d230b0806603230c0b080660003230b08065
  | 8, 0, 0 => 0x3230b08065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff3801594f83c03305013e0fff801e01e03c033229ac1f
  | 0, 1 => 0xff0ff414f8003dffff8400f0cf0d59ef9fc0fc0f81e65
  | 0, 2 => 0x7ffffff83fc330781c00fca801e01f83c03025603e0
  | 0, 3 => 0x3fe01e13c0e0078060000f7f1590f83ff20007f99f
  | 0, 4 => 0xff080fff5f83c3fc3f87e67ff0ff01f8997fc3f00003f8
  | 0, 5 => 0xfff831400f83f2ff0298418f0cf01e07983c23c0781660
  | 0, 6 => 0xf3c61f866bc03c07ffc07f0c8f3ff5000001f0007be7
  | 0, 7 => 0xf00801e1f002b29f007f99bfce801594f9fffff07e57e0
  | 0, 8 => 0xff3f7e19002b09f07fffe70f333aa6b063fffc0780400
  | 0, 9 => 0xf0ff0e01e01fff3ff7e5c00000031fe18703fc0ff80400
  | 0, 10 => 0xf30f3fff007c3ff3ffe7f8ff3ffbfff003ffffc7ffe60
  | 0, 11 => 0xf03cc1ff9003c33c07ffe65a087c15fcf83ff3fd7f9ff9
  | 0, 12 => 0xffff0c01e00000dfff81fe5f03cc0000fe0030037fffe5
  | 0, 13 => 0xfcffc01e01e00140ff86787f00f0de19608001c3783e67
  | 0, 14 => 0xff0ff1ff5fe03f0cfa9a41e0007cdff9e1ab39f10003fd
  | 0, 15 => 0xfc0fc1fff813ffe0c879bff0f30f3e19003c0ff387b87f
  | 1, 0 => 0xf0331fff01bffe0c787f86f02cc9f95003c33c15603e0
  | 1, 1 => 0xff3ff01e61e000003f81e61fcafc1fe1ffff3bf07fdc00
  | 1, 2 => 0xf0ffc1fff1e43cc007e77e6f0cf01ffffe3c3f32ffdfe0
  | 1, 3 => 0xf00800006017fc3c07e07e0f0cffffe7f83c33f300001f
  | 1, 4 => 0xff0ff159ef83c0e30fe5400ff380001e07c0d00f8783ff
  | 1, 5 => 0xff0fc1e1f997fc3fe7e04000007ce1e0060029f0565be5
  | 1, 6 => 0xff080000a01ff33f07f9e7d0030c3e07996b09f07f9e65
  | 1, 7 => 0xafa7f1f81f803e0cc7e7c00003002062ffc0003ca82c07
  | 1, 8 => 0xc30401e01c015ff8003e0fcafc1410f83ffe03f86784
  | 1, 9 => 0x4cbfffff7ffff3fe5fe5f02cc95f6fe7c0ffffffd9a
  | 1, 10 => 0xfc001f9ff9ff2bf25653ffffffffff7ff7ff3cf018819
  | 1, 11 => 0x1e07810030017e07e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff281594500d4f36d65140fff281959e58d4f36a9aebf
  | 0, 1 => 0x3530d35945000035ffff940cacf2d5945032b3cb1a9e6d
  | 0, 2 => 0xd7fffe503fffb69a9840bdb281fffffc00302565140
  | 0, 3 => 0xd7f959e5bffca0000604000d7f594503ffca0656192
  | 0, 4 => 0xfff281ffe5032b3cb1a9e6dffffff959cb7ffca00006bf
  | 0, 5 => 0xffffff594502f6ca029aebfcacf2c6a79b72b3cb1a9e6d
  | 0, 6 => 0xfff3f795864b2b3cb7ff940cac253ffe50000000000000
  | 0, 7 => 0xfff281ffe502b28a0656192eee281594503ffca0777140
  | 0, 8 => 0xfff3f7958402b28a07ff940cac324a6bafffffeb656100
  | 0, 9 => 0xcacf2c000003fffffded940000d7e00181000000000000
  | 0, 10 => 0x3530d3ffe503fffffffffffffffffffe503fffffffff6d
  | 0, 11 => 0x353081ffe5032b3cb7fff6daca281ddc503fffffffffff
  | 0, 12 => 0xffffac0000000035fffffff353cda001afc000007fff6d
  | 0, 13 => 0xfff2806a61a40035fe56796cacf2d9586480034b1a9e6d
  | 0, 14 => 0xffffffffffff2b0c929aebf000d2dffff5ab28a00006bf
  | 0, 15 => 0xeee281fffd13ffcb49a9eff3530d3ffe500d4f7f9a9869
  | 1, 0 => 0xcac325ffe503ffca0656796353cdbddc5032b3cb565140
  | 1, 1 => 0xfffffe6a61a4000001a9e6deeefadffffffbb8a07ff940
  | 1, 2 => 0xfff281ffe5a4d4c207777d6cac201fffffcd4f36fff940
  | 1, 3 => 0x353080000003fffeb7fffffcacf7fffe503fffff8006bf
  | 1, 4 => 0xffffff594500d4c34d65140fff280001afd0935f8006bf
  | 1, 5 => 0xfffffffffdb7fffffded940000d7e00000000000565140
  | 1, 6 => 0xfff280000003bb8a01a9e6d3530d26a79b6b28a07fff6d
  | 1, 7 => 0xaca2817b7db72b0c97ff940000000223afc00014a9aebf
  | 1, 8 => 0xcac3240000000035f800000aca281110403ffca0656796
  | 1, 9 => 0xc5bfffffffffffdedf6d242c897b65a4d4f7ffff9d2
  | 1, 10 => 0xcac201fffffeb2ba25657ffffffffffffff2b3cb088829
  | 1, 11 => 0x6a7910000007777d6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 219 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 219 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 219 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 219 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 104
  | 6 => 81
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xef10286cd1ed28e1c07ad18f9884ecfd7bcef00e451458663d00c50839cb929932be09e130f417a519055744
  | 5, 0 => 0x8e3342a88df1d8618c46f3438be8409f8040f6bf7e36a1b87c315aec7ba476e07b296e9679d197a078a6f33a7367b880722f8e0270fe9cf270c17eb0703c87006e9c74856e28d1216dc62d876d6cc1456ba057dd6abba1dd68111a2b67de270962d13422622b6eff577f3bb5577b56c35683d463567cb6dc53ae924e4eae918e4e0b2e3e4c8de63345ffc436449daf364367785f3c8adb583c52b27f3a0ab41c39062b6a37eda86735c85379356a32e5340ee73f302eb0762f47379e262d2af225b22e89257f97fa227926151f126a0017b9423b1613da6815bdd65d14aae8071081c7760dbd5ba20cb0f0eb0bc98e2a0972852f0958518a0246cc45003dfdb7
  | 5, 1 => 0xfdb93c9ffc6186b5f903eb6ef78c8e74f6c914d9f3c163d6ec53b61ee79e3ee7e793b512e2a8d418e1626cf8d93b5510d8b524c4d818a8f8d3cdd285d3b39ee0cfa1ef83ce17494ac51b144fbe9bd267bce3bcc4bc713771ba7d977cb94d7219b927f93bb8d2fa4db5e40242af589515aa39cdbda5e2e6eba52d3158a0c4e4dfa06f108ea06734049b2c89f19917ed7c949fb246940885de9256e2798f4b2bce
  | 6, 0 => 0xaf4f0081aa84bb06a5e2e6eba1eeac36997e9dea963660d1954c8cce91f62c1390aa02728c44f85a8be8409f7fc5eb4d7c89c1b17be4219c7a847ae57a3741957824b7996fbbb0286e2182756de3f2776ddf7d246b70d9b56b56a6106adaf0ae69f63aae66643a24663d229663f25c0d62457c0661f5ebf25996289b56baafed567cb6dc56438df5551d18f754cfd6d55496adee5468cfd84dd5ab3142a21130410799a83ed52790362910ed340ee73f326207382e915dd12e81d06f2cc3c8fe2b02e9f0251c74f32485f879236f980021b3bee6153da8bc12bc9db91081c7760ed4e76f0cb0f0eb0b0410e4066ea6de041d7e7501a7245e00d5415c003c1023
  | 6, 1 => 0xfc6186b5fab4a6aef7570b67f51c34d2ecb5009be0fbf411e0ba0062d8b524c4d70844bdcf4fe8d5c5933e73c53e9485c0aa4293bc45387bba7d977cb57fe6b7b437223b
  | 7, 0 => 0xfab4a6ae6e2182753ed527900ed4e76f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x30040000801000000840000c41000003840000061000002840000841008420080000000008021080000c8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x13311131210
  | 5, 0 => 0x24a1078a5052a192212628527206524
  | 5, 1 => 0x5502279425210a22a777419470220248
  | 5, 2 => 0x905a276592a20728277242802000227b
  | 5, 3 => 0x72200029
  | 6, 0 => 0x2292202a222224a22022a25222222222
  | 6, 1 => 0xb92a22227520729257222652a9222292
  | 6, 2 => 0x22202022222275227
  | 7, 0 => 0x2222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 103 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 103 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_512 : ∀ i, 512 ≤ i → i < 526 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 512 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 526 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))))))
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
private theorem z6_304 : ∀ i, 304 ≤ i → i < 308 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 304 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 308 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 8), (4, 12), (4, 20), (9, 8), (9, 41), (13, 12), (13, 45), (16, 20), (16, 24), (21, 20), (21, 53), (25, 24), (25, 57), (29, 28), (60, 28), (32, 40), (33, 41), (36, 44), (36, 52), (37, 45), (37, 53), (60, 44), (61, 45), (48, 52), (48, 56), (49, 53), (49, 57), (60, 52), (61, 53), (60, 56), (61, 57)]
def r1sG : List Nat := [0, 4, 4, 9, 9, 13, 13, 16, 16, 21, 21, 25, 25, 29, 60, 32, 33, 36, 36, 37, 37, 60, 61, 48, 48, 49, 49, 60, 61, 60, 61]
def r2sG : List Nat := [8, 12, 20, 8, 41, 12, 45, 20, 24, 20, 53, 24, 57, 28, 28, 40, 41, 44, 52, 45, 53, 44, 45, 52, 56, 53, 57, 52, 53, 56, 57]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [67333226235912]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 6
  | 4 => 187
  | 5 => 505
  | 6 => 271
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd9e9f5bed5dd03cebbab7efaa991e7b1a21a92f15f121616
  | 4, 0 => 0x4bf3d9fb4adce40648e94d284893dc2f481225e146c61fd34641529344f991df43855099432d4c1c41a5f9fb414551df41040b834003c12f3ddd5dd73775ecaa363cd5943591092133586c0a32bd3e5132650d6b317aa38f306bbb5f2fe8c6162f8de0812e75bd172d0bd73a2c22616c2bb5165e2b42ec9926e0c60423cc85062316cd3f2270b37621b9c7901f7d21181d2cb8ea1ca1ce671a8d4d6619db4a8919a8d6d21958b31c18189de317d60129171d28381691559515adcdeb148a6ab6144daf9d139538881107db330f78c9810ea575410df1938c0c8537230b8769000b781e4109187a150711dbb00660c92705931cc80520b3ee04253e43032a5e39
  | 4, 1 => 0xa16e042ba0fc22d0a0e8702f9f4ab5d79f32f87b9e98a09c9ac13b9b9a3348529937d2a798e52c049872a2f796a5152595f15f8f919373f08e0438db8de520cb8cfbf9a68c52cbe28b44661a8b05df668a71a343881a92ab873b5e5d86fdcfa6863fe8b281a86e68810fb3ca804941317f887dd57b77823178f8d9117534694574de3c3474dcb3b972aceabf7211b65c71c9386871718a9d6f9cd98d6f3955c66d5bccb5695d07da68c4526b684a144467595f8163818ac661fbd3796143ab0f5f19cc675ea9b7765e2bda985b1806fb59b8aa6a58b06b3558073d71565539c9561efe4355a2497254121f3353ea7d0c52fa433051eec49b51445dac505bf27b
  | 4, 2 => 0xfc5aa2d0fc1b6126faf33bf7f9bea333f84e765ff73ff1cdf200ae92f1c8825af1385a19efae8df9ee252505eb412246eb07cb4bea7f4d72e9bea4eae9237731e8aa9933e766bdcbde6b19acdd491e64dc4a11fcdb2d3b10d8d6ec56d839a8b2d6db7958d46ed3d6d44f82a5d1a67639cfd9afd2cdc92178cd836118c96fe4dec9593ba9c91b4898c85ad736c6a7ad86c426a824c36dd51bc3632477bd7a8520bc46b1dfba8b7723b9cefd60b8eb7f71b840bc01b834d19cb5731679b53e0799b4d7e8c0b49f451bb22ae270b075eb26b06fe01cabb7bd41aad3d5bba5f3957ca53ce7a7a48b5de5a1a75b26
  | 5, 0 => 0x11691bd3115d0575112719b611209ddf110a6d1e10c8f014108a790210542b00101ee34a0fd2de0c0f78c9810f6bc1ad0f11b1680ef43f040ecb176a0e4944db0e47204e0de1708e0db01a610daff0450d8218a10d5c71320cb1bada0c8537230c4e07950bf9cf7c0bf68d020ba20d7f0b8571e30b8311020a105bd409ceed2c09bea804098448750955c10109481f3808b46d5107b6c15e072aadff06b0c4f8068af620067f755c067a38a30660c92705b6e1e0057a15a104f4d093044cb47404253e430418366f03f1b3ce031b2553028537e501c1c96101a8590f0186dbfb015338f0012a82ad00f4937200b386b000a6443e00a02388003f11ec000d6ce7
  | 5, 1 => 0x27dfb35b27d5fd582793946b2771f82227660ece2692c3d42626ca0d260e119125a9ce3525974e292594ed48255aeae324e66df72432148e2402571323b78a992366e6fa231217162301506d2272cc742270b3762263aba2222419ed22221b822172c6e720669ae42011ff711edfe34c1ec9c42b1e8909d31dfb0b3b1dfaa2761d014d981ca8e4481bde04401bceb47a1ad33ecf1acee7a81a9c56a61a653ca61a5642f719e4467b19670b8218ba632d18affc7018135bbc17be8bd816d8fd211610b7f5158f3a4a1522786a149baa76144b2e1f1449aeca1435a1ab139d790f13984eae136407941360375c131711b5130556dc12cb58851204503611c690ba
  | 5, 2 => 0x3ea21b4e3e589e893e0a36753ddb6f1b3d6408863d505f543d06ba2c3ca731903c9d8fd83c8f9ef93b4cc2cb3b1ae6b83acb03cd3a18a11239aecf43398aadc9394c2e3338ede8d638a1b82a388f381e3866ed3a3775ecaa374200b3370e82a136944e60367a1bd4365ed0ef35fc7a9c35da45f235a9be0d356230193548c50632b99a0c324bea3c31e8ee4231c1ae2031a4710f318ae85530ead967306431562fb70ff42f77788f2f5b2bd52f349eed2ed5ee352df8abec2d96f44b2d75a4bc2d5d269b2d3c86422cdb04772ba7e6652ae146b22ab03ddc2a4871282a2f97ce29dbf89529d0e71629c908ba2908a1ea2854d8d6284e49db281a625f280a9010
  | 5, 3 => 0x57625bb057395e0956f50bdc56692c87562eb4df5558c17b5552437f55521963554f434e54dfc39354ccae1c54c59107542f4e3753f5334052f87eed52d4984452a317d65288e54a524699ac51fbc0d4518247e75166967d50dc182b50db7d694ee7e5174ed8dbd74ec3de864e8cf07b4dc2edc24d6b76254d4963664c863c6e4bfdb4634b5b90814a2b3b32492efa59485a1a0e4855afce47bd00bf47810d064728e9df470eb75346f30e6e45a1e3564543d4314441741443e2c35c439459d943039db142e490e542aef9e9426b12b741e7d99e41cda712414e9f70410bc4fb40fec09d40fdbce5409e41784062afde4024a7db3f6d7f3d3f00cc063ef6d508
  | 5, 4 => 0x7e4549697dd7c6c67d6810a27d3ff3027ce76f487b9b1b097b7478507b4509447b2a51a37a8ce104788d0285782e51cd77910e297633680f7517cdda7506532c735964f572aceabf71ee9ff670d8fffb706d88337020ed126fc0912d6f4395556f201ece6e34ecf26d994f686d3977476cdac68f6bdb527c6adfdcd16a48090d68b0a12066ad73996673bd1365cc823964b223c3645e807263ff03c663a6ba4662ba89ee6249c390620e693761dfcf0c617efe5e610955ca60a8ff9c5fc151565ef21cee5ebc3f8a5ce82c8d5cd1ea975c99d84c5c26e44e5bfbe4bf5bec354a5b2031d55a2d5e9659e07bb959b14e03592662d7591f8f3758c2c6fd57f6541e
  | 5, 5 => 0x9a94785a9a75df4b9a130a989977dcdf991608aa98fdb23498f0ac009881ac3797e650a6973b6bca9654f39d95dcf760958cb630957eb20395646c7b94fdd14394e602f493ade7c4932719d0930ae50192c8c179924fd75791d15784919373f091581409908fbf90903502958f95dc788e8d9d438e6c62458e0438db8d74ee898d6b1da88cfbf9a68ce55bbc8c52cbe28c0a5a3f8b84ec7a8b81a0be8a97106b8a529e3a892b520489160a6188a78b8488a14e81887adca88801feaa872f8f2986eea647863fe8b28521803784e4387d84c33984849fe2548464caed84546dd483f3fa3a835d09a882bd0fd68217926a812cd6e78031613c7f9381397ed33c71
  | 5, 6 => 0xc38738e7c323ea7dc26e32b6c240d00fc17fbc9ac093a689bffcc876bfcd030dbed4868fbe76b536bcd99cd1bc60b320bb86eccebb1a307cba8b7723b9567327b90ec94bb8b9e5eeb8ae90fbb839c0e4b79335e5b6b52ed5b5e8bb0cb479a3f1b3b46dcbb057ec10af75e014aef00c26aed895f6ae56697bad97e587abdc9c9aab225252aa3141d9a9df8752a8f8fe4fa88571d5a873da96a821e024a7a89ca9a6e04830a6694127a614c6d9a540d46da4ea823fa4b23967a48b5de5a467faa6a4353d8fa383d79ba32fadb0a30692f0a1a75b26a063079da0273b899eddb69b9e9d4b659db7f1b39c92460d9c6e5f649c28b98e9bb208479b72c69d9b49b8c9
  | 5, 7 => 0xfc6e0deaf8bf8a8ff68c5e80f67ca952f64459fdf4bf56f8f4094a65f37f2f31f364a490f1db3b9cf15e3fc4f09bc323eb38d342eb291e14eac66b09ea34497de9bea4eae9237731e7f12135e619ae35e50847d4e4646dffe3242467e21ee07ce0d6e9f9e09cb756dcbedeaddb2d3b10da7f88f9da4bd75dd9d18adbd96dd726d8d6ec56d7567f0ed6007773d4ee7435d4e86e98d46ed3d6d31f757bd1bc72e2d160079ed0cbf88ed045f5a7cf470800cf402b8dce7ed6c3cd836118cd735471cbe731c7cbe35abacaf58248c9ca4074c82cc99ac7dcbebbc7ba69b3c5df0261c50e3f70
  | 6, 0 => 0x2e2278742dc3c7bc2dbb72532d299f7e2c9b71eb2c3cc1332bc8ddfe2b5fa7332a41d77529aa03b12854d8d62682b4e426460bbe2626ca0d25a9ce3525974e29243b9df4241d2fd82366e6fa1ef1044d1ddbc15e1cbf76191bde04401af280801acbddc71a81b71a1a653ca618e97c3c18affc701886e88916d8fd2116bb6d73163e719b15d43e8b1522786a149baa76145db8a3145aaf3b13fb8a60121598db12045036110a6d1e0fc4edaa0f85a7b30f78c9810f7852890f6bc1ad0ef334200d14f4620b8b0e640afefb050af9e00c09449fd605cb228a05b71bd005304ddc04c36f2003b5e5e90328fdf2019f1084018aaa500165ceae000d6ce700006513
  | 6, 1 => 0x54a275ab545cd50b543bc2c852d49844524699ac4ee7e5174ecd458b4e2ffb6d4c65983e4c06e7864a9ddf6a492efa5948cb8ba9485063c647dcd74c4779459b470002204637ada745ab9a48456c2c50449fb971449839e4446a71bb4441741444099ede43e2c35c43bf601d43bc545e438ca306437d8b7f43008fa742e5c3df4287132741e7d99e41cda7124149bbcb40fd494b40bda86c408c29693f7c887d3dbf83563b801f053acb03cd39c39dbf393df5b33848117737bbfe1837430bf5358d480d34ff152134e41ba734d6177a345536ba343d686b332976b233054d3b327c7d04327939dc32624a7831a0703c3191ecb130ead9672f9ed8a72efcc05d
  | 6, 2 => 0x8cd8e3ec8c7e9ded8b84ec7a8b7f2d768b14505d8afb7ec68a4c3b80892b5204887adca886eea647857113ac856ec4e7827b89de817645f3802e4f707dffc10e7d0dd7437c198fe07b80e0d17b7478507a1ea62279ed71c779bff56a794d8385788d0285782e51cd778349ad76ade4857633680f744bcd4e7445d9ac7276daf270235e056dd63c3a6d3977476cdac68f6cb46a0c6b5f37666b3e973e6adfdcd16a48090d693fd6736921a5eb6888f6dc6711cf2a66c80b756685bbcb64c593d5648c8d7361c1332d5feb0c005f542ded5dce1aad5d356b9e5b74803759e2dc9a59e07bb959720897595dcf5f58b410995842d63c5791265b56955d3e55fcae2f
  | 6, 3 => 0xe2065f60e1c2782edff5a6efdd32d492daa42842da226944d8d6ec56d7f91da1d7be52b1d614e71ed1191397cf0e756bccb48c12cc3269eec9ca4074c99fd69fc7ac3e4dc7a5af52c771c7d6c73718d2c5df0261c57e2f84c50133acc17980f9bfbe005bbf6964e8be2129a2bc58b30fbb2619f1ba8b7723ba2aa446b9c634cbb9bca21db9ada86eb8eb70c5b80761e7b70e598cb479dde1b061d295af7648c1ae6916dfabdc9c9aab5134f3aaf972f6a92652a3a7305970a6e0c42ea5e25b97a48729b8a3491945a05639b79ffda9b59fbd8aa89f558bab9a8ed05999574d219816f0069360afdc92bc0a07919373f09132a11390b5a53b9037c3bb8d6b1da8
  | 6, 4 => 0xfbf13dc3fb7e49c5fb439ac1fa77974cf908b37af6b9c127f68c5e80f4a6a8c5f22bfdbbf0bdfbf4ee3f4a8eeca0c8dde8865fd0e5537acfe4f948cd
  | 7, 0 => 0xe8865fd0e3c1d732c7ac3e4dc5df0261c57e2f84c50133acb9bca21db479dde1788d0285782e51cd7633680f6921a5eb6888f6dc66c80b75653667d859e2dc9a390efd9130ead9672f8f293226460bbe1acbddc71944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c000000c0ccccf300330000330033c0c00000c0c000033003300330033000c0cccccc0c00003333333300000000c00c00ccc00c00ce222222222222222
  | 0, 1 => 0xcccccccc04040404000000022222222cccccccc88888888303333303033333ccc0ccc0000000000330033003300330cc0cc000cc0cc00033003333003300
  | 0, 2 => 0xccccccccc0c000030300000000000004444444444444447333000033330000c00cc00cc00cc00e220220022202200cccccccc00440047232323222222222
  | 0, 3 => 0x44404400444044033332222222222228c8c8c8c888888880000000030333338888888888808883222222200000000ccc8ccc888888888000000011111111
  | 0, 4 => 0xcccc0000cccc03333222200000000ccccccccc8c8888b030000020200000888088808880888333333330101111100000000ccccccce233223322222222
  | 0, 5 => 0x80800000888888880000000303000008c8ccccc88888888101010133333333c0c0c0c0000000033333333222222008888888888808803030303030303030
  | 0, 6 => 0xccc0cc0000000003322332222222222cccccccc000000cf333330000000000ccc0cc00c0c000033333300222222000c0c0c0cc0c0c0c3332333200000000
  | 0, 7 => 0xcc00cc00000003330333033003300cc00cc00000000033333333030333330c0ccccc00000003030030330300303cccccccccc88cc8b300330022002200
  | 0, 8 => 0xccc0cc00ccc0cc03000000000000000c888c88800000003330330033003300c8c88888000000033333333000300330000444444444447333333300330033
  | 0, 9 => 0xc0cc0c00c0cc0c2222220022222200c8c888888888888a223223322232233000c00cccccccccf222322222222222ccccccc000000003000000030000000
  | 0, 10 => 0xc000ccccccccf333323200000000cccccccccc00cc03333333322202200444444004444440202020202222222204044444cccccccc000000033303300
  | 0, 11 => 0xccccc8c8888888880000000333033300088008888888888000000033330000080808088888888a223222322232223cc88cc8800000000000000033332222
  | 0, 12 => 0xcc00cc000c00cc030300000333333338800880088888888333333303333333cccc00000000cccc011001133333333ccc8cc8800000000003003300030033
  | 0, 13 => 0xc00cc000c00cc03333333330000000c0c00000ccc0cc03332332222222222c888888888888888033003333333333c0c00000ccc00003300330033303300
  | 0, 14 => 0xc0cc00ccc0cc00cc0300000003000000404444444444447330330022202200c0c0000000c00000011001111111111cc88cc88cc88cc8b303333333033333
  | 0, 15 => 0xcc00cc303333333333333cc00cc00cccccccc000000033003300080888888888888b23222223232222200000000c8c8888a222222022222220
  | 1, 0 => 0xc080c080c080c083333333330303030c000c00000000000000333300003333cccccccccccc888b030333330303030cc000000cc000000000000033223322
  | 1, 1 => 0xcccc0000ccc00000000303000003030ccccccccc8c8c8c8303030303030303c000c000c000c003333000000000000c0c0c0c0c0c00003333030333330303
  | 1, 2 => 0xc0c0c0ccc0c0c0cf0302020303020200c0c00000c0c0003330000033300000c8c8c8c8c8c8c8cb330333030303030c0ccc0ccc0ccc0cf333333333330000
  | 1, 3 => 0xccccccccccc0ccc3300330030000000cccccc00cccccc00000000030303030ccc0ccc0ccc0ccc32323232000000000c000c000c000c03333000030300000
  | 1, 4 => 0xccccc0c0ccccc0c0333033303330333c0c0c0c0c0c08083030303033303330ccc8ccc8ccc8ccc8303030300000000c8c80000c8c80003332000033320000
  | 1, 5 => 0xc0c0c0c080808083330000030300000c888c888c888c888030003000300030ccccc000ccccc003030303033333333000000000c0c0c0c303030003030300
  | 1, 6 => 0xc0c0c000c0c0c00320022003200220004040404444444470300000333300008c8ccccc8c8ccccf33333220000000088888888cccccccf333000000330000
  | 1, 7 => 0xc0c00000c0f333333333000000cccccc00cccc0003300220033002200ccc8cc88ccc8cc88000333333333333cccccccc0000cccc000333300000000
  | 1, 8 => 0xcccccccc0c0c0c0f3222222000000000044004400440047300330030003000c0c0ccccc0c0cccf3003333330033330000cc000000cc03333000033000000
  | 1, 9 => 0x4444cccccccf0300030303000300c0c0c0c0c0cccce32323232323232304040404040404040330000003300000c0c4c4c0c0c4c4f333333333333030
  | 1, 10 => 0xcccc8888cccc888b333000022220000c0c00000c0000003322222222222222c0c0c0c0c0c0ccce222333322222222cccccc888888888b333030033330300
  | 1, 11 => 0xc0c0ccc0c0c0cce233223322332233c0c0c4c4c0c0c4c4101111101011111000000000000cccc0030003000300030000cccc0000c0c3333330033003300
  | 1, 12 => 0xccccccccccc0cc03333303000000000cc00c000cc00c0033333232333332320000c8c80000c8cb333000033333333c0800000c0800003333303033330000
  | 1, 13 => 0xc0c0c0c0c000c003333333330003000cc0ccc0ccc0ccc0f333333333333300ccccccc0ccccccc0303030333333333c8888888c888888b030333030303330
  | 1, 14 => 0xcccccc00cccccc000111100001111cc00000000000002222333322223333cc00cc00cc000003333332233333322
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20009305000830407003060500304000330201003
  | 4, 0, 0 => 0x204051d40416001c40204051b40204000c4041a050040219040540204051841704161540214130040205120a41104050040204100540f040500402040c0e40d02040c40b05000a4
  | 4, 0, 1 => 0x5150a21404000c2142a02040540405211840204052940228002742605000a42502042440204230c4041005214040c210e42204050040d040c2140205200a40204051f4021e040c4
  | 4, 0, 2 => 0x2043a0043902380543704000c40236040c43504050043404051543304160040232040541404003143004050040204052f40d0b0405404052e0e40204052d40405002c4042b050e4
  | 4, 0, 3 => 0x24748124020405204140628004024746004044505004443d050044305000a44204050040d26040540204054140b04052344005003f43e3d0500404052f2143c04003b40b0405004
  | 4, 0, 4 => 0x204055240405005140405005040204004f402150c0a41716000a402054e0a4044d4305402040c1840204054c40405004b41e260405402474815402044a054490405004040512214
  | 4, 0, 5 => 0x204055a402042d0c4553d050040405522145905000a40405005840405005740d0443054024d050a456040500417044d164370405154550d3d054540204054020405534370405124
  | 4, 0, 6 => 0x1704160040204054e4610405004024800604025f040540405005e402050a0e40204120c40d02050a4170d041640b04000c40204055d4190b0405404055c0e40204055b4142800084
  | 4, 0, 7 => 0x2670500404150c2140466002e404054e2140204056540247006440d5904054050a210e40d050a2146304280042604000c4021e050a455363d0540205000a40204150c4040500624
  | 4, 0, 8 => 0x469002140270006f46805002143705000a46e0d040540236050a4044d0521404056521402046d004026c0405402046b0545505006a402046900402680500405000a21402044d054
  | 4, 0, 9 => 0x204057840d020c0a40277007640d04052140204057543659040540d02474840274040540273000a40443000c4046d00214020405724043d050e4553d000c40d0204054027138054
  | 4, 0, 10 => 0x2044d0c40267000c4473d160043704050040236040547d05007c44748002140d37040540204057b402047a24402000c0a404050021402050a1840405007940247480046c3704054
  | 4, 0, 11 => 0x4050080436040521402047300404057c0e44737480040405160e43d05007f41704007e4553d051545904000c4000c0a214
  | 5, 0, 0 => 0xd02040c40d028804285020405870058614042b15502047a000c5020405003b5020405850052604280084502140428535830d020405502140482005021405150a5390d02040550481050021502340405005021404000c5
  | 5, 0, 1 => 0x27705000a504008c84215028f04280050d0204288e556140428005042805152150405008c215550d143d2858d020405005020548000a5021436048c5000204100540d0204050c50204058b15502040500645028a0489005
  | 5, 0, 2 => 0x21404970056e020405005021496000a5021400950a5029428000a50d024704055029305000a5000204051841492042b00539020405005028804158c5020491050050d021404895908a0489005042815842150d02043d055
  | 5, 0, 3 => 0x14042852215040500219c50214478b005145928000a5020405000c5140428005850d02149b8b5149a28000a5000205150a402040500995000204000c402880428005900d02040551404280057502040500765029828000a5
  | 5, 0, 4 => 0x21404a400502a3040500502043d05005020428008e50204820084502040500a25021404285a50d0204a128502a004280050204000c8459f02040500502049e050051404000c215029d04000c555143d28005027004000c5
  | 5, 0, 5 => 0x550d020405502140400a8502149b8b005020405210e50d0204052151404285c0e5020516000a5900204050050d02a7040551404432800502040500a65341404284e5024704050050d029b040550d021404a5502140489005
  | 5, 0, 6 => 0x29b0405005021404a5005553d2805005028a04051550004000c214880428002150247058b0050204ad0500502040500ac504939a0500502ab040500514190b042850204aa05005170205000a5341428000a514042b00a95
  | 5, 0, 7 => 0x2713d05005020489050050428008e215140428005e50d0204af0550214280a0e50204050021502149b8b23502a704050050d0214280a5908a28000a5553d280084502ae04280050204a12b0050405000c215021404108c5
  | 5, 0, 8 => 0x9004050021514042800625029b058b005470405002150443280500502044d0516555043d05005020489008450214048c18514048900215025f14042851404a40021555020405005400205000a5043d0500215140b0405005
  | 5, 0, 9 => 0x204af050050204660500504a1280021504aa05002150214041d8c50204b3000c5021428000a5b2140428005020405b10050d02040548502b028000a5029b8b00845149b8b0021502140405125029b04052350214158c0a5
  | 5, 0, 10 => 0xd14049a2850d02280a845a70405002150d14280a2150236043d055000b0405004020481000c5023704050050d0228050a50d0294042859b040500215021e14280a502140428b550d020493055020428b40055514363d285
  | 5, 0, 11 => 0x1404284e215020428150c5020477050050d0204050a50002040512417042816005b9042800b85020428054e5021404b71554737040500555040500215021428230a5020405480050d1459042850204b60500514280a210e5
  | 5, 0, 12 => 0x2c22800c1502c004050050405b10021502040500bf5022805000a502940428005be02040500502bd04050050214044d285029d81b70050204bc0500502047a1600502bb0405005261404050050204284e84502040500ba5
  | 5, 0, 13 => 0x29404282350204000c3b5551428006a5020405000a50428b40021502040515845029d0405155170d0204055022b05000a50294042b0050d3414042850d0205000a5046605002150228000a8451428000a2150d020405165
  | 5, 0, 14 => 0x2058b000a50294048b0053414042800502044d2805514042865215020405007c53c020405005043d051600502040516005002604050040204c405005900d8a0428504054800215021404c3155020405006a502c20405005
  | 5, 0, 15 => 0x4051521428000a84215c70204050055904280500514c60428005140b0428155020496008450204009584502040500c552805000a215140b04008c594042800215021436280a5049305002150204050095517020405005
  | 5, 1, 0 => 0x901e8a0428502043d000c502040500cb514043d280e5400204050050405000a2150205000aca5027105000a50d02043805502140400c95908a0428005c8020405005021471382850288008c0a559042800845049a2800845
  | 5, 1, 1 => 0x14365904285029d812815502043805005170405002150214ce000a5040500217c5900204000c502b0042800502140428725024704000c5027d04050050405160021502140400cd502044d0500502880405005020405cc005
  | 5, 1, 2 => 0x2d004008c500553d05004550204000c514042800cf5715904050050d02042b0550204000c21502a704000c5020405006f5020428840e5047a43050050d0204288450d140428215020428050e50d020428055021e1404285
  | 5, 1, 3 => 0x204c3008e50d042805215043d2b050051e140428215021404054e50d0204058b502042b05005021e04280550205000a3f50004430500402042800845140428002150214280a185020428050050204158c8457d040500215
  | 5, 1, 4 => 0x204058b005000d02050a41404109a2850d02710405502472848005027a05000a5020448000c5021404d300502140428d25020405002e5020428238450d0288048c5042884210e50d04288421502d11404285042805210e5
  | 5, 1, 5 => 0x28804008c5001704160040d040500215000204054e402470448005042800842150228000c0a5020493000c5021e0405005042805002151437042800502d7d604285020405d500502143604285147d28007c50214d404285
  | 5, 1, 6 => 0x29d05000a502043d05155020428158e5029404050050204000c0a5178a0428005d8143d28005000205000a4143d28007f555143d2815502470405125020405150c517040516005042b0500215000204150c4149b0b8b005
  | 5, 1, 7 => 0x214c3000a53c0204000c537042805005023604280551404287c0e5021404ce00590020405155020416000c586042b0084502470405155040500212e514049a0500586042b050050205000a845021404891559b0b0405005
  | 5, 1, 8 => 0x2a7040515534140405005710405002158d021404af50002044d0548804008c215024704160050d02040524502149100ac502148b00da50204000c955170204000c502260405005140428008051436042821502042800d95
  | 5, 1, 9 => 0x341404b700502040524005021404dd005021e8a040550236040500502040500dc502d80405005020405007f555020405155111404280050059040500402040500da50f140428005020405152150005000a21402040500db5
  | 5, 1, 10 => 0x20410288450204000c6f5020405e100502e0040500502140400df502041028055021428200a50d0204280c5020405007e502473d05005020405003f5020405460050205de000a502149b00a650d02047a05502140428185
  | 5, 1, 11 => 0xd0204000c51404282b0e51428150a21502008c0a84502042800e350d02040518555023d05005029404008c5140428211850d02040584502042805185e20428005c5000204050e417042b05005000d020405402040548155
  | 5, 1, 12 => 0x2e40405005341404008c50204050060502321404285000405210e4000d04052140204051615502040500185047a050021526140496005020405008450270040500502044305005020405150a50002040500402042b000c5
  | 5, 1, 13 => 0x401428003f50205000c0a50002000c0a40205000a76517020416005027104000c5020405001c500040500214029105000a5024705480050204e5050053902143828500024748004020405005c53514042800517020405155
  | 5, 1, 14 => 0x205000a21502a705000a5491404280050d02048c845250d0204055021404e8005021404282050037040500400023604054020405b3005900205000a5e7020405005024705000a5020405de00502e60405005023d05000a5
  | 5, 1, 15 => 0x244040500502eb04050050204008c845250204050050233040500586140400ea5550205000a50204e90500502590405005
  | 6, 0, 0 => 0x214ed0428006021404812815602140481008c69002140405006021447040500602140438280060214043d0500602140428008e602d71428000a614042800217c6170204280500602140405000c6ec0214042800602147d042800600021404000c50288140428006
  | 6, 0, 1 => 0x2a714040500602d71404960060002043d0500500020428008e5147d042800216ee0214042800602149b040500602140428158c60055143d2800500020405000c51471590428006021404a12800600000204000c40d021404282b6000288042800502148a28000a6
  | 6, 0, 2 => 0xd0214710428602140b042800600029b0405005000204a128005860214040500614043d282b0060002149b8b0050d021404288b6021404282b006021428000a3f600900204050055502140405006000247040500502042800848e600021404890050214040500216
  | 6, 0, 3 => 0x204282b008461404282b002160d02d71404286021404008c9960d020428008460d140428002160204282b0500602140405480060d02042805006021e140428006005502040500502d78a0428006021404288b00600020405002150002a70405005000d0214280a5
  | 6, 0, 4 => 0x2140428ef0060002140405155861404282b006021428000a846149b0b0428006029d1428000a602149804280060214043d2815602142805000a60214043d008c60214940428006021404008ca26021404930500600021428000a50214042800ca6029d1404284e6
  | 6, 0, 5 => 0x147104280021600022805000a5000294042800502149b0428156000204930500502149b04008c60271042805006021404051600602880428008c60226140428006000204054800502140405000a61404288b00216900214042815690021404008c6020428058b006
  | 6, 0, 6 => 0x2140428007f6550214042815655021404008c600145904280050014049a280050214042800da60000020405154000228000a8450214042815216001428000a2150214042800db602f014042800602a7140428156021404008c21602a71404008c60271042800846
  | 6, 0, 7 => 0x214042800b860214920428006028a04280500600170204050050034140428005000204051600502140428003f6021428de000a602d7042800846d71404280021686021404008c600020405000a5021404f128006021e148a04286021436042800602d8140428006
  | 6, 0, 8 => 0x214042800c1600021404158c50d021404281865502143d280060d021404288460d029d14042860d02140428056000d02140428500908a04280050d0214d60428602140428f200602148128000a60214047a2800602e0140428006028a042800846029d8a0428006
  | 6, 0, 9 => 0x2e414042800600140428210e5000d020428845000d140428215020428f20084690021404890060214042800186000d02042805500021e140428502047a28050060214042800846029d14042800602140428150a60214042805006021404008c0a60214d60428006
  | 6, 0, 10 => 0x214042800f4614042800842169d140428002160002042b050050204280500846000d0204050051404280500216021404f32800600020428008450014042800215021404058b00602149128000a60002042805005c7021404008c6021404e52800602140428005c6
  | 6, 0, 11 => 0x214042800f56021428000aac60004280084215b9021404280060214ed04008c60214042800ea602d714040500600042805002150002143604285000204058b00590021428000a614042800215c602140428de00602e614042800602143d28000a602881404008c6
  | 6, 0, 12 => 0x2042805008c602140428870060204812800846390d021404286029d048128006029b9404280068d0d021404286021404282b15602eb14042800655021428000a6021459042800600000205000a4021428000a21602a71428000a6000271040500500028804008c5
  | 6, 0, 13 => 0x90021404280060d02a714042860002047a05005021447042800602d71404008c60214043d2800602140428000c600021428150a5900d0214042860002140428185390214042800602140491280060d0214043d28690028a0428006020428008c8468d02140428006
  | 6, 0, 14 => 0x550214042800640021428000a614043d28002160214713d280060000020405004021404280021602a7140428006021404ad280061404939a2800602ab140428006021404aa28006550d02140428602140428210e600000d02040540d02140428216029d140405006
  | 6, 0, 15 => 0x140428b1002160214042800bf6021404bc280060d021404280a6551404280021602140428480060000040500214a714042800216021436043d286029b0428008461404aa280021602140428b1006901404280021602149b288b00600020405008455514043d28006
  | 6, 1, 0 => 0x4002140428006140428000a21602147128000a60d02140438286c8021404280060014042815215000204008c8450214042800c56170214042800602140428007c6021404281600602140428006a602140428000a602140428051560d021428000a6
  | 7, 0, 0 => 0x90021404280060214043d280060002042800845001404280021500020428050050214042800846029d14042800602140428050060002140428005000d02140428502d714042800600021428000a50214710428006021404288b006021404282b0060d02140428006
  | 7, 0, 1 => 0x2140428000a6000214042815555021404280060000020405004021404280021602a7140428006
  | 8, 0, 0 => 0x2140428005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0c0b3ffe1811e1fc303300786078780f3f4c01ffff0003ffff0c3d6593e78
  | 0, 1 => 0xffff83020000f9e3fffff3c079f99fff0fc80001e7e1e1c0000f3c079fb878
  | 0, 2 => 0xffffcc01e18100014d360c3ffe07f80ffc3c3c34100f9e3fffe0c3fe7f7e78
  | 0, 3 => 0x50408001ffe5f9e2becdf3c000019ffacb27cf1f9e50003f3fbf3c00000187
  | 0, 4 => 0xf000ff1ffe50003fffff3c78606600a0b07cf1ffff061c0001fffd7dfbe78
  | 0, 5 => 0xa0807cf000009802befdf3c0180bffff0fc8001fffff9e2b2c9f3c787e6666
  | 0, 6 => 0xf0c08001f9e5f9e3fffe003ffe04000f0c0cc01ff81f9e03c0d3337e7f4000
  | 0, 7 => 0xf3f0001e1f9e1e3c3020007fffd9ff0f3f0001e1879867fffff3c78607878
  | 0, 8 => 0xf0c0fcf1e1810003f3ca00078607878fcf28001ffff061c00340c3ffffc787
  | 0, 9 => 0xf3c33cd5900f9e3f3cbf3c57dfbfff0f3f7ffff9e5f9e3fff200078606000
  | 0, 10 => 0xf037ffffffd0003ffffc3c7ffffe78534083014160f9e00c35fff80003e78
  | 0, 11 => 0xfffefcf00000f9f830c9f3c00003f800c027cf15f66ffe7f3ca00000003ff8
  | 0, 12 => 0xf0c0b0f1e181fffe8201f3c079f9fffffc080fe061afffff3ca000079f8187
  | 0, 13 => 0x30f1ffff8003c303f3c7e797e78fcf2fcf01e7effffc303f0078607e78
  | 0, 14 => 0xffffcf0e000018000c340c3f8607e78f0c08c00061a061ff3cbf3c7ffff9ff
  | 0, 15 => 0xf0e1e7effffc303fff800038780c327cf1f9e5f9e00001f3c56583e78
  | 1, 0 => 0xf0f0ccc1ffff999bc302000001f807ffffffff1e1ff999bc303c0000003e78
  | 1, 1 => 0xffc0fc000078019bfffff3f07819999f0c0c0c1ff810003c3f33007fe1ff99
  | 1, 2 => 0xf0ffcccfe1e199803c00cc078607e00fcfefcfde1f9999bffff3f3ffffff80
  | 1, 3 => 0xfffffcfde1818003ff03ffc00002666f0fcfcfdf9fd00000000c0c7fe06600
  | 1, 4 => 0xfffcffcc1e7e7e7fc3f3330787e7e7efcfefcfc1e060003f303f007e607e00
  | 1, 5 => 0xf0fcccc1e1819803f3cbf3c001e0606ffc0ffc1e1f9fffc0000ccc87801998
  | 1, 6 => 0xf0c0ccc1e181e1e00c040c3f8607f80afbf7fffffe50002b2c9fffffe04780
  | 1, 7 => 0x30033ffffe003ff03fc078607878fcf2fcf0007efffffffe03f801f8000
  | 1, 8 => 0xffffb333f9e500000c340c3f8606060f0ffccffe1ffe1fc000003c7fe07800
  | 1, 9 => 0xd7fffe1f998183c0ccffd7d9bff9030103021e001e003c3cccfffffffe6
  | 1, 10 => 0xfff2fff1ff81f803c3030007e797e78f0fcccff597ef9e3ffcbf3c7fe07f98
  | 1, 11 => 0xf3f333f5f7effffc3f733381868187000000fe1e06060400fc0337fe07878
  | 1, 12 => 0xfffffcf1fff90003c303c307fff7ffe003e00fdff81ffffc3033007ffe7f80
  | 1, 13 => 0xf0fcc0c1ffff8183ff0fcfcfffffff8fffcfffc1e06fffff3cbf3c787e667e
  | 1, 14 => 0x3cfc3ff80068007f0c08001597ef9ffc303c007ff97ff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35281a5795ae4b50d4a3342656bf97bcad7e5a9fffe5140000300056591450
  | 0, 1 => 0xffff3ab200000003fffca28656b997bffff28a06a501a13fffcfff9a946d2b
  | 0, 2 => 0xffffeda86a5010014d375d7ff947f8400d4c0c559645143fffcb6a5eff1450
  | 0, 3 => 0x534dd75fff745143bacca280000092bacb228a159645143fffca2800006baf
  | 0, 4 => 0x35ff0dffff745143ffffb6a1a940400acb228a1fffe75ec00035d7dedd1450
  | 0, 5 => 0x2420080000018a13bbdca282100ebaf35fc0881fffe5142b2c8a281afe66e6
  | 0, 6 => 0xffff28a1ddee5143fffca287fff9450ffffeda9fffe5143280f95b7fff9450
  | 0, 7 => 0x35280801fffff5ef2b5c8287fff9d7bcad720a06a579a77ffffebde56b9050
  | 0, 8 => 0xfffffffe00000002b3d8a287ffffd7bbdba28a1fffe514001175d7ffff96d4
  | 0, 9 => 0xcad432c559645142f6e8a28565914500000d75f59ec5143fffca2800006000
  | 0, 10 => 0xd75ffffc5143ffffebdffff9450534dd75e4960110109175d780006baf
  | 0, 11 => 0xfffe28a00001aebc908020000006b848802202159645143bbdca2800006b84
  | 0, 12 => 0xcad732f66a51bebe22488287fff9fffff2828562211aebffffca2800000000
  | 0, 13 => 0xcad732f7ffffd140d4a37d7ffff9450acb228a06a51bebcd4a37c2656bfbff
  | 0, 14 => 0x3528cd086a501a1109175d7ffff945035280d082211aebfbbdfebde56bf97b
  | 0, 15 => 0x50995afefff2b5fdff8000692b889220a17b75db50000314256591450
  | 1, 0 => 0x24f4c8c5ffffdbd80350020006b807bffffffa86bff9bdb2803c800000692b
  | 1, 1 => 0xff28ff0801a8018bffffb7b6501991900d4c0c5fe505000d7f33627f95ff9d
  | 1, 2 => 0x35fccdcc6b719b132800c807f947f84bdfeededffffdbd8d7f33737fffffd4
  | 1, 3 => 0xffffffff95afc143fffffff800062a6ffffffff7bfc5143280cc8cff947684
  | 1, 4 => 0xfffcffcdfe567e74d7f33621afe6fefffffffff94064042f4a3b427f947f84
  | 1, 5 => 0x35fc0881fe51da12b3dba391a940684fffcffcc6bf9bfbc0000484e5019919
  | 1, 6 => 0x35fccdcd1125c14108075d79a946f84eef73af7fffe5142b2cbfffff941684
  | 1, 7 => 0x30033fffff543fffffea65497950fffffffe01afaffffffca3d806b8050
  | 1, 8 => 0xffff3ab3dd6451404420142656bf07235ffcdff95afe5ec035c03dff947d00
  | 1, 9 => 0x45d75e6a519a13280cc9df7599d59420112126a501a13291cc9dfffffff6
  | 1, 10 => 0xffbaffa9fe505000d4a32007759145035fccddf59ee5143fffca287f95ff9d
  | 1, 11 => 0xca0332337b745b50d7f7377a122892b0000005600000000035c0397ffffd7b
  | 1, 12 => 0xfffffffffff851032b53cb17fff7ff600d600e5fe51febc90832007ffe7fc4
  | 1, 13 => 0x35fcc8c5ffffd1cb2b5fcbdffffffffffffffff9407eefeb2cba281affe6ff
  | 1, 14 => 0xd7fc37f8022802bca00200159ee51ef2b5fca87fffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 246 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 246 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 246 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 246 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 49
  | 5 => 134
  | 6 => 72
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf941892df918505ef2b30048ecf8207fd80f1caad58e35b9d14fb44cce7ed6c3c988a05bc7ad7398c5df0261c04be531bb86ecceb1c56d22afb141f0ad53fb3ca614c6d9a5b4a8199eec588e9aadd721965dfaae8eae152d8de806eb8bf46e997a8ce1046f9ac8a567ebb1a461f3ec5361c341e157a8e02857625bb0534382b84ed8dbd74ecb57ec4ccd6cbf44acc048446a71bb4351def93d64088624a0363323d3c35422457e7d20c1e19b1caceb9b1ca3491f167edb231443503f101ee34a026d21a8
  | 5, 0 => 0x5ade524559e2dc9a5507004652f8a90952ad65d051411f5a4f08a7674edcd8594ded255b4d66337f4bb4c6864b9c8b3647ab8b3d475296d44717e7d045816c3d456c2c50449fb971446a71bb40fd494b3faeb5c83f5173953ea26ebd3e8a5df23e4935653e43be053c48d4473a63ed503a053c9838e83da2380a52da3776e01f3644dc0935b5602534ff1521345aacdf32f5aa27310f53982d3f6c622ca8cbc02baa31592b4bd410290721a125408a66234cf2142119b73220b66b361fa0a6a81ef1044d18503e881843077417f966d616c45654147a7c800ef22e1c0ec333150d64d72809fda6f40969a0f7093d28280743171b03cc6c5f011aa758000f1e6e
  | 5, 1 => 0xec24d236e40425bfe3c1d732e2a94470de47d385dcbb6dfddb91da27da00368ad51e1286d25d6b5acf80ddeecaa9891fc9e1d897c7f5c03fc5df0261c3f79baac19ce3f4bfa36108bbfaae96badf505cb8eb70c5b861d145af7648c1ab7def33a9f62699a7e76667a4eea8e59d7c73a79c93db299962312e9898eea495e0932293916c48920a65bf9037c3bb8de0d1678bf46e998b928a4c8a549c388a0b83c387e2fc8587b5ed2c8460906081a986347df473ff7d5789437afdeecd7ae8e7727a661b0979ed71c777668221739bd7f672f517d071f3a92570fddbb06dd63c3a6ce6b9346cbbb0a8653667d862a3352a61c1332d5f5e2fd85f05f7135b7f1965
  | 5, 2 => 0xfcc6032af878e121f700459ff6b9c127f1812d87ef0163a3
  | 6, 0 => 0xdea8d90cd59c4180d3b21256cc003137c85e8718c497efddc2a4578bb750cc4db61bbbcbb447dafcb420d20dae1a988ca8c1066ea7e76667a323d1d69f6683e597d046988e58c91a8785bcf0747577fd6ed843656a00ee9669393e0e674d25b6653667d85ee01e1c5ade5245583bcc1551b16e51499f19ae494068f6473ecbde44460e5c40a3b3863e493565390efd9136487f013537f899345aacdf2f8f29322eddd8cb2ec86fcd2d3836de2baa31592b4bd4102af4f3c32ae9efc32962e93a270d52a324ef504523b7f5d7234cf21421232dd12100ebab1a404ce9195f74301944d73e13e1957a124c7d4708f8b39003cc6c5f01fcf0900182928b0112603d
  | 6, 1 => 0xfad67edcf204cb47ee343dd0ed448ad2eaf3f0ade6a9fc4be66f4d47e3c1d732
  | 7, 0 => 0xd3b21256c2a4578ba323d1d636487f01
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8002880140802001202080314802008010080000c8100000084034480200080388020480200c902080124082000002840000c0100000204000000000000184002006200003104000080100000384034080200512008031080200c8020802000e200c02008004880200800188010480200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x90814188819904090e52048431cc3208a418820
  | 4, 1 => 0x641084108824108440486
  | 5, 0 => 0x235ea7b96a73946541ee7b9ea225ca6b0225a921
  | 5, 1 => 0x73a2a555b498a4a791515c14a7aa2e7a5514b94a
  | 5, 2 => 0x8394450d4adab5914544c29212bdc9161cabd906
  | 5, 3 => 0x6a5ce5394a0a42a5778b70924521b15294f5296a
  | 5, 4 => 0xea6a441
  | 6, 0 => 0x75dee7394e7b92e73a0e73dcabb9ce73dd7535ce
  | 6, 1 => 0x725ce72dce4dd4e729cd7354d6b9ce739cabc52e
  | 6, 2 => 0x739ce725ce
  | 7, 0 => 0x739ce
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 187 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 176 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 187 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split z4_144 (range_split z4_160 z4_176))))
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
private theorem z5_496 : ∀ i, 496 ≤ i → i < 505 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 496 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 505 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 z5_496)))))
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 271 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 271 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 8), (2, 10), (2, 18), (4, 12), (4, 20), (6, 14), (6, 22), (16, 18), (16, 20), (16, 24), (54, 22), (60, 28), (62, 30), (32, 40), (34, 42), (34, 50), (36, 44), (36, 52), (38, 46), (60, 44), (62, 46), (48, 50), (48, 52), (48, 56), (54, 50), (54, 52), (60, 52), (60, 56), (62, 58)]
def r1sG : List Nat := [0, 2, 2, 4, 4, 6, 6, 16, 16, 16, 54, 60, 62, 32, 34, 34, 36, 36, 38, 60, 62, 48, 48, 48, 54, 54, 60, 60, 62]
def r2sG : List Nat := [8, 10, 18, 12, 20, 14, 22, 18, 20, 24, 22, 28, 30, 40, 42, 50, 44, 52, 46, 44, 46, 50, 52, 56, 50, 52, 52, 56, 58]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [68437049608200]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 32
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfb407617fab0aa91f8cae8c6f18e07f4ec84f775deb8ba73ddb691ead8d19b36d759293aca011d10c747c78db26930b2a95ca7da9dd4925792fd768e91954e3a8e2ac68d860526838495cf158134bbfb7a48f0047205c5895bfc8bb45520dbb951db45433a8166bd31c95a622a259ded226651e7218ad9fc19c299cb07f9df38
  | 6, 0 => 0xf9219bcde96adfead8a06880b9f5ec8eb88e7d9fa92b7524a4e5cfaca213004785d3f3cd7d2307bf5e1e4c774a759e841a38d8140cca49c002274ca8
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a141414141414141422222aaaa2222aaad555555500000000aaaa0000aaaa000154015401540154028282aaaa8282aaac444444444444444
  | 0, 1 => 0xaaaaaaaa0000aaaa00015555555555542828000028280000000000055555555aaaa00000000000141400001414000002828282828282828000555500005555
  | 0, 2 => 0xaaaaa0a0aaaaa0a14140000000000002aaaaaaaaaaa8000555550500000000000000000aaaa000014155554141555568282828000000005555555505050505
  | 0, 3 => 0x155555555414141428282828282800000505050555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20c409288d10214625018a410408580c404abc46021462301ca31012c5209404290620354460218a358940520809428c4601d483118aa4188205
  | 5, 0, 1 => 0x188d6028d620255e31180ba18a20520c59028c460616031180a3145405588c04292e25014625580b5588c0518a204ad0623014823150a3118135
  | 6, 0, 0 => 0x8311a20620c4650180418940520c460258031180c5010620254831180c620c46021804118085a9062301803588c0520d62301897188c0600c46881744188c06
  | 7, 0, 0 => 0x4188c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c7c7c71e262fe8ffffffc00ffc0fc070606003e3ff8ff314d466
  | 0, 1 => 0xffffe3f801f8ffc1c0070000003ffffc0e007c6070001c1c70e007e07f
  | 0, 2 => 0xfff8ffc7c607003fffff01fff1c0000001c0039f8fffe3e3801fffff87
  | 0, 3 => 0x7ffff1e3e3e38000e0e3ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebc197c75e227be9dffffe000ff14fea6275e8accbefaf7134d4e6
  | 0, 1 => 0xffff0158075ffff34105080001fffff1400019087543341c50e01d602b
  | 0, 2 => 0xfffcffe19080003fffffa9fff80000000fea66f78abccbe0001fffe287
  | 0, 3 => 0x7ffff5e0cbe3aa19a0ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 34
  | 6 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xefd2193eb6b5183ead2020c6a0ac575152afef9e015bece7
  | 5, 0 => 0xfd57dbcaf0e41255f000ae98edf4d34fe86f3f81e644ef07ca9d51f8c85d54a0c6330426b8fa4c25b6cffbabad35c20ea2e7aaa29eacabe195bc810195a2cace93787a5480eadf436ded23786bc2d2fe6a82caa15193a7eb4e9972aa4a70dfc03b0dd7452e46ccdc1d69c6ab1c9920c11a6ed04717b655ee11f5319b0c99170a0668c33a012aba31
  | 6, 0 => 0xfd6d7d12f438b0ceef945754d1229a47c872f5e8b0c2758f9e7b792b9c0899408159b529616ad6cd5f32b75e516275354a8681083ee011902957f7c720b8053b1c67ee0b1a3d9d9112ad22850c99170a01faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4000e1010001840400c81000002840400841010003840000021000030040000c4101000284000000000003204040080100d02008004880200800388020480200c82008030080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa418820
  | 5, 0 => 0x831ce4ca5189a0b43dee39ccb5358b32949320e6
  | 5, 1 => 0x1a8
  | 6, 0 => 0x8422689a1139cd08422739cd08
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 8), (2, 10), (2, 18), (4, 12), (4, 20), (6, 14), (6, 22), (9, 8), (9, 41), (11, 10), (11, 43), (13, 12), (13, 45), (15, 14), (15, 47), (16, 18), (16, 20), (16, 24), (19, 18), (19, 51), (21, 20), (21, 53), (23, 22), (54, 22), (25, 24), (25, 57), (27, 26), (27, 59), (29, 28), (60, 28), (31, 30), (62, 30), (32, 40), (33, 41), (34, 42), (34, 50), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (39, 47), (60, 44), (61, 45), (62, 46), (63, 47), (48, 50), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57), (54, 50), (55, 51), (54, 52), (60, 52), (55, 53), (61, 53), (60, 56), (61, 57), (62, 58), (63, 59)]
def r1sG : List Nat := [0, 2, 2, 4, 4, 6, 6, 9, 9, 11, 11, 13, 13, 15, 15, 16, 16, 16, 19, 19, 21, 21, 23, 54, 25, 25, 27, 27, 29, 60, 31, 62, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 39, 60, 61, 62, 63, 48, 48, 48, 49, 49, 49, 54, 55, 54, 60, 55, 61, 60, 61, 62, 63]
def r2sG : List Nat := [8, 10, 18, 12, 20, 14, 22, 8, 41, 10, 43, 12, 45, 14, 47, 18, 20, 24, 18, 51, 20, 53, 22, 22, 24, 57, 26, 59, 28, 28, 30, 30, 40, 41, 42, 50, 43, 51, 44, 52, 45, 53, 46, 47, 44, 45, 46, 47, 50, 52, 56, 51, 53, 57, 50, 51, 52, 52, 53, 53, 56, 57, 58, 59]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [69540872980488]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 56
  | 6 => 927
  | 7 => 1448
  | 8 => 294
  | 9 => 18
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfbbb6c934eab8c0
  | 4, 0 => 0xf7c433abc41062ca7341bd275ee160d3
  | 5, 0 => 0xf9ebae8cf9d45850f799dbf6f3cb61d7f07a1718e0bed2d6e098b784d7a50427c9994a91c50363a8c457eadfc178162bbc758fbcbaadd56ea9eefb2ea2ff1743a06c7d849d88f9099d5953eb94a7030393e724658faa05f68f4176b68c2550a985faaa2284360201802983d879b64ffb78218ed877c0c6b5732a1fc6640326284f6560754f48f33a4ef981f54cdccc9b498e224b45edd4cd457a83133cf59fa738444d803662903532dec1332dddacc92bcfef962b88375127818dc723c6ce551bea07001a3c328511b74f190c3078ef0b278f7207a070a502e354b501a443ad
  | 6, 0 => 0x10fff17f10deba92107a047d0fb318380fa0cc7c0f9725500ee048c90ed0f34b0e93c4860dc2092b0d7d39c90d1362a10cf0b81f0c18cba10c12482c0c0cc9da0bccdd8b0abc77530a8b71a00a6d209a0a532bb40a1a13b109a7e2cd097075370950fac80942b701091d8e7b090c0b1d08f5bfd708d7f62e08727ce0086be08e08362e7c07d0680207cebc16077b0fda07617f8006bfcfb706bd92c306b6b9590624b729061ec7a905f74ccd05e742450532c47d04e3002604bd68e304939d33046b70fe0434951c043306d8039668b1037ac8dc037194fd034f39eb0348ace502e354b5029b3eb60207ae4701e7fea10192c8da01925d2d011db4aa0088d99e
  | 6, 1 => 0x226f9140226a02232249533721e76ce121bf01dc210efa1120e3c69320c9d8b120bc925f203d286c1f72f2ff1d20eb931c92f1f81c4e65401c4d3de91c1007791bb9f6c01b8f7c9f1b6b76521b59c8011b58a0251b32c92d1b30be7f1af96e881ae244501a2f68631a2c019b1a24a5611a1a23e11a09fc28191f3911191751fa18bcbda9185710971823fdfb176307ee172686b116cf6f1d16c53c49164700ce160f26d41603466915f441b515f28d4115ec3cf415bdb8481592adea158e544415425a9614c27d32149237e41485e53213f2ead713dd30bd13af173a13520f4512bbd0e1128a2b2f1216be4a11c9847611956f6f11757c481119509a1101ff3b
  | 6, 2 => 0x35d92fb935b0074a35abd0f235ab71283540bb04353206af34de24d2348c6820343346b533de89f733b94b8532f5cccd32dfb30932dec133325beb013247f157321a9f653187159a313597be311b22433118695f310562e930fcad7c301948872ffbb9712f95f3aa2f795b162f08bdc02eb088df2e90df862e74086d2e5efb312e5e23e02d8d7ebc2c85a2af2c2b6b342b80f2122b7a5df02b3a16e62b0c02622ad627332aa5db6c2aa254e82a5366712a24e02d292f06da2884ead1276f0375272f3c1c26937e4a2684ecf62661e4d325d095f625a5a0052596d2e72591c76d24cb68d524a4250f2437cb3a239e6780232ffe7923293976227ca901227c8dde
  | 6, 3 => 0x457a8313456aa741455a05144550fb14453120684518752444b3d84944b2ecb544aa9bdd443e78e943f772f543c11ad943b78a8842fee4d342e5373c429821b64282cfac42823377420dbfab41696e25415c31d1413a32af41329243412c759340e30ec9400ae5083fc4c5303fbf8a8c3f8ee6df3f6a061b3f36a0ed3f313b653f082ffe3efd24a93eac3ee23df477883dd67f2b3dc87bbd3dc03a343d5f548f3d1ea3513cf59fa73cede8273c5a5e5c3bcfa0093bcb6f1f3b3b70523b353bd23aef136b3abc37383a94d10d3a231f3039caac4c39165968390ed93c38fdfda438f4e940386a73d938524fcf381fb65037e054703701fbfb366023d636369b91
  | 6, 4 => 0x589e91c25874520c58403d0557f1cccf57acccd156f6e1ff56cdd28f565eac9b565b5541564b9a125639caf455fba6e954a7180b5378c55653746fa1537256905335f5b3531a0384519e5f3b517828695142ea295130907950ca2ea2508fcc4d501d6a82501b42cd4fdfa9354f780cbc4f478d574f02fe524eb663804e244a6d4e0c4d164d3824334cf01bbb4cdf23e64cc9953f4cba32e34cb7f1b74c9fe1ca4c90bb044ba0153e4adf62b24a2596724a21ebca4a1c629349f37a7b49bf465c49a50a454968147648facd0148b27bdd47b02abb477f839e474fb1594733a73446f8474e46e3b40b467c1341464da80f4614f94a45ffdd2745b3e40645961492
  | 6, 5 => 0x6b217d3e6a74f17b6a4935166a0f2bb469d911a269d4070c698d51ba6914cfb968e3ab5068dd5b0368db143a68d7dbfd68d768d3687d845a67d4245a67d0e3a767bbf868677703416774a6476709bfad66d21379669c755566427f5765212ab164d20cc56493b3bf63cbb92963bcec0b636ce749635ebbd4623b56fa620c384c6204959761ef872861db8c1561a43c1e618d11e66143e9b46129ab6360fe35aa60da35f960acd56c605add076015d7015fdde8385f77e4895f01de2d5ebe7f665e767efc5d5c84885cd723815c9900dc5c4218d75bc9143d5ba9e6d95b5cfe9d5ac3bc3c5ab5e2cb5a8a50e75a3605d159fcdcdb5929e6645922278758fb8117
  | 6, 6 => 0x79345de279290d7c78d0c59878c60afa7895d0587882e57c77c5efd977a2553a7781c250776e750a76f1123b76ec128576c4582a769ac6a3764757ae7631dbd77625546f7623f99c7620850d76066d947560af4f751ed6037509c8c77508f1767464292f7443e45674391d8f7429a63f74297a2b73b6ee6573b0d8a773adb06e7397e238738f9172737d137a7368726472ef6dca7264110e722bbfa871ca5212715349d870f589a170cd75bb70c44dfb7014f6586fd9d4706fc703e26fc60be96f66f5ca6efee2c36e7535ff6e4ae6106e19d10b6dd3625f6d9b04a26d70ac7d6d3ad14e6d1d1faa6c87ff4d6c41a07d6c3c95036c0f13766becd84d6bb11afd
  | 6, 7 => 0x8ceaabab8caaaabd8bfd865e8bf41a728bc342ba8ba553578b392fdd8b30a1b48b0fcf348aa13e2d8a62581e8a430a0a89b53b01899004d28957915588931dff87fabead87ddfdd887dd5fd987cf42e18747daee870f45f88700d755868a24cb866f92c68614d3b185daf65585d0d11885a7f23f856b869a85572c8c852c487a84f9bbec84eabc62847349538443793783b9f6b98365906882a666fc82763cb58268dd07822e35888166d931814528db8143b403812d5b9a80cf7f45806444b77fe568997f85c0f17f45c8f47eb1071a7d0cd6c47d0a998d7cb0de5c7c19adc17bcc9cb17b9748317b8a7db27a89578d7a84606b79edb07c798a809f796e3fc8
  | 6, 8 => 0x9cf72aa59ce4988a9cc503779c9628549c85a2a99c723a899c2a12409bcb48929b9687a79b86d1a29b8360ab9b47b2cd9b1ed1ab9af07c7b9ac977529a755b39996d315099297070992260f1989e750f985fa741982f26419822f5ff97f2fa6197ea209e973a99e3970ca1b39622da5295f002e295e8281895c8393595949d78958785a494f4f3e193f1931793d0116d93a6523f939ae9519394d2ba938dc2bc9389f17c934aaf60932ed8bd92b0a89b928004ee922604db9180cfe5917016bd915a6fbd90b22092904fd7db904a1df6901815b3900fc1608fe5b8198fe026ea8f8ed0148f4176b68f15cb7a8ec0be188eaec0838e33b0768dbbdc4f8d3fd21b
  | 6, 9 => 0xada5c025ad9cc5a2ad2d0782ad2723e0acd87e42ac95f2dbac707ba6ac59af4caaf6e492aae45b57aabed0ccaa67b9a1aa5a0e26aa4d43a7aa38ce75aa16aef5aa143df1a9f191e9a94c7350a93d3f05a86bf134a820de04a70aed3fa6ec78a7a6cb4472a688b5cea669e365a5c365efa5a269a9a53f7401a53f08e3a4ac9056a477ec72a40c4f3fa3934aa5a3393f65a3273505a2ff1743a2acc598a23e55a1a1f41c61a1c6b572a16e89d2a120199ca115687ca08c50c1a069d6e7a033f8dc9fedecd69fdc3e859fbcd9479fa64ead9f7be50c9f58fd9b9f3501339f2654199efdaaf79ea6c2f29e9c9a659e4115379e2dbe589ded1abc9dc1a8b89d7ba737
  | 6, 10 => 0xbfef41aebfcab2d2bfa92e9bbf7f9a22bf79e993bf666da2bf2db312be4d22d0be42ed08be129b4dbd883942bcdca96dbc7e6fc9bbf07120bbcc3249bba463c7bae3eb25bae29a5aba302259ba2de7acba224492b9c33188b9720104b931e345b9313c49b91d8855b91a75eeb8988233b83bc209b7fe176eb7fb3156b7c5596ab7c0d4c0b79a5391b7796d1fb748f89bb6bfc3eeb6780badb641c3d7b611c360b5d8cfaeb5d89775b5a0a8acb4fb80c1b4c8bb29b49c96a5b4906b40b47e2ff5b445d238b3e59ee4b3cfd94bb39d3fccb332ff63b2671347b1cc4ad4b1a27f24b0af902bb05e1bdcafe72911af81c9c5ae4cf411ae48495badc9d1c5adb48d43
  | 6, 11 => 0xd36f564bd35f2e92d3443281d3225edfd2746b7bd2555ac5d24da9f0d211f013d1793065d172923fd14c0bc3d0b83a58d0925f82d024a187cf1f3b3bcef64ed2cee386aecea58c43ce978d00ce35819dcdf2a884cdba138ecd5adfe6cd223904ccb67022cc99befecbfaf964cba48982cb25668dcaea8af8ca5dd8f8ca4bfc53ca365a8aca33ecfcc9a1d3e9c9683370c93cba1fc90f3aa9c83a010cc8357b33c813bd00c71a983ac6c5f9f7c690362fc5fd5fd8c4da5dd3c4c3371fc4473bb4c3dccd37c3b7a45ac3b3b1e9c3a85e1ec2cd3ad5c2613d87c24af241c2354b48c218e7f1c20d7555c1dcf752c1a159ecc18d189cc108e471c04d1be4c0190d5e
  | 6, 12 => 0xe603cb31e5fce525e5d121afe5519088e4dd538be4cf905ae48f4950e46134cce4605ebce458c67ce3fb0dd6e3fa5b0de39021d0e340f5eae33981e4e2a57a7be24f9cf5e1f00fbfe1ce3c1de19b4a11e073db1ddfcb9e8cdfc1c5eedf4942a5deea70c5de361de1ddac5ce8dc992a8ddc3f6b0edb843c0edb7868cbdb504913db19ed00dae0771bda9c60adda814efcda7043bfda38f8fdd9c2dd0ad9a56f32d922ad33d8f6448ed8ce1f12d8cc1464d83a9547d81ae453d7e50924d6e4f247d6c95db9d6ba8ef6d6a29ec2d66796add62597cbd5ace93ed5738beed540d39ed4e4af09d4d1b38dd4b5b823d4621fb9d4218f06d3fa8340d3f250b1d3ca03db
  | 6, 13 => 0xf4749f5bf4508dbbf41359d4f3c22a74f3b04063f378519af35eb74ff31fdeb6f2efbb69f2a4f683f26b8bd2f2637c39f258e8c8f24a1baaf1f32301f1ecd2b4f1b97dcef0f8113df0de38cbf09e1a1af09c5f7ff0867af2f025fc4fefe80c9befe163bfef8bcdfbef84ff26ef81d8d4ef7d8175ef2e6223eefa9cf6ee7bb875ede19a8aede0eb80eddb106dedbed1ffedb5bad5ed97463ded88791fed24fa29ed237ae7ec4aff37ec4582deebb11d6beb575deceb22ba08eb1e38d0eb1c0bcee9fcca18e9e6c783e9d63afce9be52c9e8eb2614e8e92337e8ce8d80e880c481e85df02ae8341b1be80808dae7cae732e6e2b126e68eaed0e667a6dde60cdf95
  | 6, 14 => 0xffdc09dfffd1faa8ff240698fed58894fe702700fe090ab3fdf3c631fd93ab53fd67e5f8fd51cb71fd055c00fcbd281ffc616704fb7388bffab4525bfa8b67aff9973a58f93ef8d1f8882309f79ec67bf75a5dc1f7560a7bf74ea1d2f72bb195f706d4cbf6b486f9f5d5c05cf5851674f51ca23ef4c51ea8f49d51e0
  | 7, 0 => 0x95537f909539c7e093db68008fe9e9e08f0655608da97c208cb9ce10883b66b0882600e0868352708667a42084e74ff08485be908359101082d6e130809d37407d5316f07983db607672f7506dd0edc06d33f7406b6b95906afd4fc067b1f67065b88aa061ec7a905ab6a7705a694300583d1110563ee9c0535e85f04f5e95404d064d104b2361a047295a704715e16043d33b90434951c040ee78f040897420405c0820405487603fca6ff03be42c30371beab0313d5cb02dd3e2d02c7e1c602b01699026f38e5024b0db502463e47021a30de0207ae4701ce877d01925d2d015f40100122554d00d4b60800bcc88900a8eff100774568003b05090010041b
  | 7, 1 => 0x15c5698315bf0bfb1586e4e01585bdc915613a26155737d014b70344144ddb3d1409e8871407416d13f82d0113f3fba013991b621370e8061357233a131b09ef1231c29f122eb87a1205153611b319ac11ac34501194d57e117fb2ac1168de381157991f11319c93108beb8e1056c74b0ffd599a0fd8b3870fb172a50f795cb40f27162b0eeac9300ed778d70e7188dc0df46e470de5c5b50d8f4d4d0d8e646b0d7a569e0d7454fe0d1a20270c2d1daa0c1531220bf7de240bf1fbec0bcd61570ba8a9e60b9d7a580b7a8be00b70e1e80b56d81a0b1096c10b05ba070aea59960accf95f0a9a14fe0a4e56090a3f15330a26329309a29e11097f42550976de25
  | 7, 2 => 0x226a02232265173f2254b62c223fc74c22271cd421d2836121cc0e4221c27e8f21aa2ec1215e08fa211c3c7920e1811e20cb0c8a202745e32016bee3200d97641ff483da1fe198081fb5a0c21f8166861f0fd3db1ecd9e481ec8cee61ebc945e1e6e6ef41de8e6291ddb25f71dca328c1da33ebf1d9d2b8c1d859dc01d844cf21c9da3181c6ef0421c0377111be4486a1bbab6d61b59c8011b30be7f1b1184651b0cee2b1af5031e1adbedb41adb9ef91a939d131a812e9f1a1a23e11a0397ba197ea209196c97d4192786de18f4e10a1882c7a1186b5e8c18230caa181b6ec817af59281783d36c16fc749216f70eb916b0e2381682538b160e8ae415eaa8c5
  | 7, 3 => 0x2ca651be2c9c3fd02c7d24fb2c25c0b62babe0ba2b8e1d652b6d142c2b48e44f2b411ce62b2f03cf2b18b8892b1126e02ad2a9b42abf74ef2a9db1492a8f35402a5af2ea2a4abc0b29ebfa5729c7eff62990012d2989f1ec2961a88329475b41293c0fd5293216bf29286183291beca428e07b21289e2b76289694e72885da4d2870985b28499ec42830cf20282e0aca28108f71280ef3e62807443f27d6d48b27b11bd22787b39d276b2acc2737a5c42726dd472721ef7226c5dee725fd7cc625a5a0052597e2692591c76d255eaa502549209625029ba324fe889724be376824bc32c9245634cc2405f5cc23e95a4623dc4e5223d28053239e67802343ced9
  | 7, 4 => 0x376553483754d5b5374cd303374a03d6371be02136c90eb036b9fac336831daa3629f56a3627adec362670f835fccdd635b0624335ab712835a9966935a126343592f5843576bc21353b9121351b3eba35140e903508451a3502d30835017f8434c3851934b3dda734aec5c534986d8f34779434345c489934271f1633f8b6f933ae2858339a4d6d3358e4c73326806b3220606e31f3ad7631e569ab31df824c318797d6316e3c8730f8fd8130da716d30d6f4ba30c2219f30aefd9e307c5741304644a5302c87ea302a0ae32ffbb9712ff748642f6289282f244e602e65c3952e28a2bd2e1d68462ddbe4da2dab412d2d7eac952cfa89a32ce31b062cbb319d
  | 7, 5 => 0x43b78a8843546aa6434e3b20434d3af7433f11f4432629ee42d94c2d42b50acd42a5c7fd429821b6426dd9344224a1e6420dbfab41e6977c41e0677f41dcf2c141be401941951fa441850800414e70624132924340e06b1a40b4e71b40b04b7940aca414409f8ab44046e1d33fdb3b543fc6f07c3fc4c5303f6a061b3f6527fd3f36e8fe3f313b653e611e2d3e5f99323e313e683e294fff3e0ec8b53e0301fa3df6acf93de6cc3b3dc87bbd3dbc044b3d7b3eea3d1f58a03c40a4bb3c3d1c933c2cf4da3bc75aa43b9517d93b58f2743b02a7df3af510bc3a5731083a46f6ad3a2919be39d5a7ea396fe223391f6c3e38f267cf3805db1037c16493376907f1
  | 7, 6 => 0x4e7a19874e42b01a4defb77c4deb64974ddc293e4da4610d4d2efb144cf01bbb4cc8d41e4cc0f5cc4c87034d4c6c22724c3ee3be4c07482c4c05db054b5a26174b550f714b1f7aec4b1926724a9c663a4a83d9f64a43c5f64a14e4534a0783ad4a04c6984a04bd4649ffafd249cf871249b03c2b49a50a454994dbb9497d21a249313e4e4909972048fdf2d748acad09489e7dbe489636af488d51904887d5014852601f4815f08247cd22e347beaac4472212fe46f8474e46e5d29f46618f404623f1104605170145e42abb45d861aa45d1eda145b3e40645a4de7d458ce263457ce102455d9ea8452dec8244c189474477af8f445bc3804433319843e3fd0e
  | 7, 7 => 0x59a266a45997d10e595bb8d458d6963f58c2ef5958acce9758ab8d10589c88865874c9ef5813abce57db40a85763b3b6574884ba5729058f56f76e8856d73f1f56af60d25697767c565a3d7756415b8a55eaa365556da6c755207afc5518c57f550f9dbf54ee6dc7549473ae54920a8054252434539a0e00535d66b75298dbaf528cf0845285773552652dd5521eb22352083abf5205fd8a520551e451fb152a51db4f1a51ccfdab51b0acdb519afdaa517322285127dd34511a1aa450f73d0950f4e59f50e9e2c950d632f750b3d838509cfade4fee5b804fe884164fa96c344f9b32ec4f780cbc4f2d2da44f29c5d04f1147d84f0a1a614f0945814edcb80e
  | 7, 8 => 0x659a57926551bb756543c7556526b9a2650c78006485f38d64747c226459fc4764584ea0643765ef63b72ebb63a97e40634870ae62d6318562d4eeda62796e4d6272417f626b7b616245d47962148a7061eea8e661e2833e60d35735605add07603fd0126001d5a75fdde8385faa2c4f5f165cf25ef79c135ee9bd685ebe7f665e959b8c5e61fff75df298bb5da3ca9a5d97f1e35d6f4c635d2679ce5cfb27405cd6a9295c4617e25be34c245bc170ea5bbd4f985bb9c0fe5ba845b75b8c30f95b74d47a5b6f09f15b5d46ae5b3254e55b26af105b1b4a615ab8a9c85a9fbe915a94f74e5a895bc55a6ea6af5a295faa5a1effc55a06035559feb5b459c808ea
  | 7, 9 => 0x6f847fa16f2dc9df6f00e76f6ef5db166eec8df16eb17b956eabd4e56de2735a6dd672446dce963a6dccbd086d72199c6d70ac7d6d3ad14e6d025b646cfa59176c873f416c3d6c836bee9c076bcc8d236bb38dc86bad69396b54a6466b26e9e46b0c8cd76ad963c86ad5748f6aa077376a75398c6a74f17b6a0ced6c69b46fdc69a27c506951e5e669415288693c5b7b692befcd6916a8926914cfb9690fe4d568ff83c268e3ed8f68ddca6367f8c41b67d5fceb67c3a345679bae70677b37646773c1ad676e54196709bfad66eb36e166c18c7966aa643a6684cbfb6675b2da6661719b66606e586653a3d966531f0b66484149662de15d65dc5d0165dc2b35
  | 7, 10 => 0x7b62a7bf7b59935b7b1b91e17a451b0379fd2fbd79faa64479b86a15798d994b7952a44e79243588790cfcca78edd80778d8d13c789e7b0c7882e57c784fc85f77c5665477ad50d877a5651f778e1512776cef3577478b1176f1123b76af784d768b95547607a4ff760329bf76010ff075bace97758859847581b5ae74f44fdf74e94d0974d7cef3749b279f74391d8f74019e5873ff5c9c73f750a373e7ee5673b59d9373722950731863f272dfee08729b2e077274b9487256ae50723416fc721101157200f1ea71ece1b871ebea7c71cee00e71afb552717d774a715349d87135fb6f710533a27096dd277060cb4f7050cc06704a65906ff228d76fc2e213
  | 7, 11 => 0x87b698fb87a82a1f8792ba9e874a584a871b03d4870f45f886e6c53d86de67ba869ca762868b04e486453eb986179e7a85b1d8b385a4cbd18594be7585646c2b850bebc38453f5e784278e49838cae8a83875cf0831da5f9831991368315c73283114e2f82e8667382e7ea2982d30a0c827a612b824db90b823fe56f823b24c38232e664819b4b08814c09da80d3e754806fcaa4806943d1805dc39f805199b4801b2c617fe568997fca39d47fc8d0e97fbcb9d87fb49baf7f8349fe7f5292427f2619507ef9981a7ede64a67eb814087e6c32297e425b5d7e1ad5ed7dc7732a7db2e4427d5e01fc7d4c10f97d3d964e7c5b2fd97bbedc267bac4d1a7b8055d4
  | 7, 12 => 0x9231eb739228b90e91ffdd0791aeb7349180cfe5917016bd9121918a90f420099069bdfe900fc1608ff3586c8fdfe3ad8fb464b68facd3798f75b67d8f6f7fe28f577a9f8f006ca28ef1c3928ed0cc8d8ecc8e8d8ec18bb78e9288ef8e5f8db58e26e5f78de9d42e8dd613028dc02d048cec58a78cdd34a38ccad26d8c7cbb378c6c2dc88c4f1d258c488a708c13567c8c0b0fa78be93fc38be58ad68bd8ba188bc6b8af8bbf8e4a8ba2ee7b8b9894b38b69ff958b55b5f88b37c86b8aeb1c628addff2e8a22a43e89dcda8889d7460b899d86de89634f318931b31788f50c2b88c7d117888b0dc6887b09918849f24788320b9e881c9deb87fabead87c248c3
  | 7, 13 => 0x9daa7bcd9d78660b9d4e037f9d216f409c9628549c8fa1819c635fcf9c029e899bef10e69ba4cf5f9b6f9ad19b6c59759af07c7b9abae1599a43ff869a030f4099f9246799ad2ed599a4bb029994f886996dd3cc9937be1a990ffb6b98ce462898c97fb998c30bb0989e750f9889b7f1985b7a719830983f9819682497d2aaca97a6b3849781008d9747c874971329b996ccafb896ae3f2d966c0182965fcdcc964c72dd96444fef963f592f958785a4955ef743950538a994f0f1fb94e19c7794d534a99476260f94726a86946f1f6a945db657941f7fc493e8e80893e29c4493d7cc4393d56e6b93d1892993a98caf937ec4bf92eed3149279fe0e924e0271
  | 7, 14 => 0xa8dbc174a8928b78a85ec4d6a85b9c23a8515f69a84315e6a82ed5cca8180a35a7ff01ada75add60a70aed3fa6ea9da8a6964205a63f4fafa6102fd1a5948afea574db23a5669223a56665aea5564be4a54da927a54b1580a52cb950a509b0dda4f374cfa4d35194a4cc6d29a4c25faea4ac9056a479348ba3a86329a39c9fa5a38e18eda375a935a3285326a307e057a2d4e431a2acc598a28e19baa26b9c69a24ca910a22d73c5a219d787a18ed7a9a1697d75a14a8c27a1197445a0dc82a6a0c6aa12a0b0d0eba006866a9fbed9729f67cab99efdaaf79eab00239ea6c2f29e7937709e7167139e5944149e58602e9e2dbe589dd97e959dd249f19dc1a8b8
  | 7, 15 => 0xb22db7b1b20837f8b1a60c98b165918ab1591675b1269c6fb1200722b0e3b6cab0af902bb098c836b08e6291b0606a72b0380c7aaffa437cafec201eafe9653dafbef88aaf8ebb25af81c9c5af552038aee9412baedd696eae867ecfae448bcfae0c6870ade70d20adb48d43adb23f2dad9e6328ad8b93ffad7136f2ad65b2bcad5d0bc8ad433354ad3be70cad208070ad1a7db9acfdeca1acf6fa26acebc603acac7871aca8b8e4ac86f3eeac8550d0ac2a5629abfb2cebabf9e0bdabf783c4abb40d68ab7b52adab65e7feab49c28aab48556bab42051eab29ab5dab04c9ddaadb85f3aa4d43a7aa25f412aa00588ba9c2e99ca9851227a930a090a905a2ed
  | 7, 16 => 0xc06337abc0178e5dbfd051d1bfc2fd55bfb3622ebfb0bb14bf851e63bf785d50bf653cc4bf12365abf04cf38bed1f422bebdab32beb90e1abeb770adbeab9042be4fa5eabe38e2a8bd3696c7bcdb163abca58debbc885194bc7ca571bbf0a1d1bbf07120bbccaad0bb886e84bb806acdbb6edc1fbae78f97bae2b179ba606b29b987cb9bb985498cb9720104b96455b7b8cd7b10b881a6f5b7db5b4bb7c5596ab7aa7e56b7a8f6efb77e2effb748f89bb71846b9b66a5d36b60af9f1b5ff4747b5fd182cb5a0a8acb558942eb5449823b4d3a14db4c8bb29b47e588cb320141eb3156a73b309b317b2d6c33fb2a8bfa1b299699db272d08db26aad9fb23f27e3
  | 7, 17 => 0xcb83eae4cb7d8f0bcb7c3922cb3f2c4dcb29ba50cafc3a61caea07e8cae7dc61cae24f8acab23d11caac0d7dca546425ca33ecfcc9c45eccc9c03996c98c106cc928a34fc8f8c30ec8f886a1c8ce8f1ec8abae80c8357b33c82cab41c7e9abeec7e56deec7da6b18c7d84b29c78c45aec77fa827c76227bbc746e14dc71e4066c6d90c65c68d83fac66f5291c6303997c62abf24c6016372c58dfe2bc5825014c580cba4c57fd30dc532c1fdc5021f24c4ed28f3c4e571b1c4b85152c492aefdc46e9559c413c02bc405f0aac3e00f3fc3cc2dc0c3a85e1ec368bb42c33b839fc31f26f6c2613d87c24af241c22b236ac1a3a769c172c3d7c0bc61dfc0a7fd53
  | 7, 18 => 0xd7c3a15ed7899138d6fafcddd6e7a459d6a4388cd698d3ddd68c982fd635c895d61a4d78d606e541d5fede1cd5e404bfd5cae496d5a576d8d57fac65d57f7a4cd558a97bd55880b5d51f7162d51552b6d4e4af09d4887a32d430d163d42939e3d3b44c3bd37f1829d36f564bd35f2e92d342b7c3d2f274dfd2e4209ed2d4b27bd2cfffd5d2add7e7d2746b7bd21a4e1cd20a21c3d1e29601d1a93217d195e9f8d1793065d1783f14d1566dadd1256833d10ba971d0eb3043d0b89139d024a187cfd785f5cfb6afd6cf65523ecf586f77cf3bc823cef4bfddce978d00cdf21d30cdd100f8ccffafb3ccee4dcccc5b0663cc4e89a5cc0fc2edcbdef616cbcbe528
  | 7, 19 => 0xe150abc4e1360107e112bdb2e0f74a87e0e2a67ce0c150d1e0addcd6e065c2a8e02abc3be00cfdeddfd5d81cdfce52b2df869c6ddf604d6adf4942a5df4584a6defad26fdeeaa3e3deb1fadbde53bb01de51811addff65f2dde904ddddde2f58ddc1ad65dd777d4edd34b1f9dd27b2bddd0a9b62dd076004dd06e3d7dca985b1dc990143dbe62a3adbd1db6bdbab7c13db94eee6db7c4f3edb27b5cbdb1fa2d7dae3d806daa7b70ada803c01da716ee3da61dd2cda2eb777da211020d9a4f755d96bf2c9d95bb36bd94804e8d936ca72d9365cc8d8f8d007d8e1be85d8d386a4d8abfabdd8a30321d857c640d854acfdd852b343d8192466d7fb9027d7c3df84
  | 7, 20 => 0xeb8bafeeeb7e1f2aeb711ad1eb584f55eb575deceb2cdabeeb1daaa6eaf82623eae06abcea7e70ebea5edef2ea38e683ea3795b5ea2746e5ea187ae0ea043008e9a37503e984f115e950ebdbe93d90ece8e8f2a9e8ce8d80e8b32ee1e818f2fae7e7ce24e7e611f0e7deeac6e7baf5ffe77177a8e6ed781be6e489dbe6711f6ae64fbc0de6334511e62b425de5fd94e7e5bab4fce502a835e4c24696e4844c2be46134cce458c67ce414a759e3fb0dd6e3e383f7e3cc3cd6e3b9474ee398d376e37f5dabe37a1297e3764d97e364a704e33981e4e2cbffe1e2b8785ae29df188e287ab1be2874929e27d93ede1f6e7a4e1f35de0e19d3319e16004fee1591fad
  | 7, 21 => 0xf914bcf6f8dd87a8f8c26876f82e5cddf7d16a05f7c46fa3f7c43d1bf7bb4c96f7b4cb9cf6f4ac3ff6f4507cf6e2da10f6a2564ef6883adcf670f085f5d4c644f55cba78f5314c65f52540dbf524d273f4d2a7daf4c930adf41c0488f3e6b4a2f3afeee8f3a1c7bcf378519af2c6d5c1f258e8c8f25261f5f23004eef20a626ff2091ed0f1de31ecf1d06b38f1338859f0ba83bff09b91cef071128bf04f03a7f04df3e5eff24528efa703a7ef8bcdfbef7f27d4ef7db586ef57b8faef30bf63eec2d7cbeebd3a1bee9d8395ee95ed6eee945366ee091011ee0296c1edf00c4cede19a8aedc3c90ced35b18eed2d3eceec6e369fec4aff37ec41d777ebb11d6b
  | 7, 22 => 0xffd17f63ff945926ff7f6c7fff2d9414fee319e4fea37156fe98b26efe554becfe3ae099fe30dc64fe2aad26fdf3c631fdb57673fd93ab53fd3ce5b2fd2ce99afd274992fcaa14ddfc90b708fc457a4bfc27dba3fbec75b6fbcb2562fb9c1d90fb88fb78fb62f215fb575a30fb32252bfb31eed1fb10699bfb0e3fb5fac3d065faa3a2ccfa4e962dfa3ddd05fa25c3a2f9c84abff9c44b15f9985f69f91c22e6
  | 8, 0 => 0x37a8b67b36fa74a834bd92e33354954530c2219f304644a530452eee2df05a092c9d909e2bb595f62ad2a9b42a5066c5293216bf26c74c0626c5dee72595651925029ba3250036df249231972232fccd1d291e511d0c61251c1a73291b9b06e31ae554351a51558f1a28899f186b8f5c1813b1d0180f157b1780280516ed244d167506e115128202147be17a14755aa7140ddc32131d3b5412d88d1712b53745122bc8a911c9fc590feca8e60f52f7e70e43a0310d2e3d660d2c2e290c5bdf350bedd9ed0b5d6d290a6f4d0e0a4a18090a3f1533093db6800907828d0766c93f06d33f7405a02dba0474ad5602c7e1c601dd076b01737d880122554d009cec3f
  | 8, 1 => 0x6dad8e6a6d42739e6d16df326cd46e566bee9c076be3cd786afb3f026ad542766aae48df6a75398c6986998d69415288690b81846640f86d64bb1a686430b85d63716914630363cc61fe340661b0ce8d603fd0126001d5a75bf8a09c5be34c24595bb8d458bcfd23572b3dcc55fdc57d552f3dc753ad13b65325690852652dd551a2f1b55123e01950d632f7509cfade4edcb80e4d26bb934cfebf194cd3f7294b550f714a93910d4937a4af45d1eda145c571634541e8484514c0b444aae86244333198438a01154307780a41e4c45340fd5c89409f8ab43fc0243e3f521ef63ce83b323ce7d84a3c8ae61d3c79d3023b9517d93a2919be387f886f37c16493
  | 8, 2 => 0xa6ea9da8a6bea662a5c5513da38e18eda1232981a0c6aa12a08ce91fa0643912a039bc459ddb52d89dd97e959d717a869cf9c3bc9cee05e09b0132a199661cd89629213695feb81b95b97c5094ea215093a06ffc92e1305c91ffdd0790dec3a290c13cd38f95124e8f75b67d8ed4acb68e6a85208d8425078c27a7848a7a9a9d881c49d687abe5728726336286ac8c4885a3bc0f84fccbd184d2c17584013fe783b31a7d831991368128f3f380e17818807372d0804dee4d7dc3c7c37c3a52057b9abeb87af98ef17ac297f579b86a1578ba6f2e780e408476b73a47768bc9317545d43b73a4843a735a86ea733d13567260638c6fef2b266ef5db166dd67244
  | 8, 3 => 0xde53bb01de139a83dbe0235adb27b5cbd8a4034ad7c3a15ed7a6873cd6f25df6d6dad02ad6a4388cd6494dafd6363344d5be2d13d41a1202d3f12e28d358ca24d20f18d0d118e234d09be3c2cedaf033cddc3d11ca965058ca86cefdc87c4895c6457565c5825014c54d108ec52293c1c33bcbb0c2d474bfc18ac36bc182a07dbfb0bb14bd880469bc41653bbc327097bbc46b4fbb32f41dbae78f97bab4727aba11faf3b9a45e1db96ac126b9653685b93140c9b9046fc8b7aa7e56b5f481dbb57d0e0db4659c05b1f1f8aeb1838f47b1107f00b0316723ae9fb3e9ae5dd3faad7136f2ad052152acd99b96abae1b32aba7945fab858806a8fc3611a8aceb64
  | 8, 4 => 0xfffdfc59ff0a3806fbed5420fb62f215fb32252bfaa3a2ccfa359d84f9306dbef8437cc5f7a272fef6a010b9f5b49804f3c7c4c5f32ada54f2c5148df071128bef7f27d4ee5d7784ee18b783eda087bded6973f8eccf062feb5bd121eb406b8feac36ef1e9f6ba3be7baf5ffe7311744e6918e0be62388c3e5563db7e3412cc1e2874929e286305de27df1c3e2182b15e1c5cac5defad26f
  | 9, 0 => 0xfe971ab2ee12c54de5f2c308d43a869fc02871debc1d1430b03b1c5f8ff96af68f8b65ae5a785beb46d957713e51fe3b3d084ce7358f846f272ba4ae242a74e019570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccff00fffcff00f0f00000f0f00000ff00ff00ff00ff00cccc0000cccc00000f0ffffff0f00000ffccff00ffccff00f0f000000f0fffffaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffff0000ffff0000ffff0000cccccccccccccccc0f0f0f0ff0f0f0f0f0f00f0ff0f00f0fcccccfcfcccccfcf00000000ffffffffffffffff00000000
  | 0, 2 => 0xf0f0f0f5a5a5a5affffffffaaaaaaaa0f0ff0f00f0ff0f0fafafafaaaaaaaaaf0f0f0f00f0f0f0fcccc0000fcfc0000f0f0f0f0f0f0f0f05555555555555555
  | 0, 3 => 0xffff0000aaaaaaaa00000000ffff0000f0f0f0f0aaaaaaaa00000000f0f0f0f00000ffff0000fffff0f0f0f0f0f00000ffff00000000fffff0f0f0f0f0f0ffff
  | 0, 4 => 0xf0f0f0f0a0a0a0a000000000ffffaaaaffffaaaaaaaaaaaaffffffff00005555ffff0000aaaa0000ccccf0f0ccccf0f00000aaaaaaaaaaaa0a0a0a0aaaaaaaaa
  | 0, 5 => 0xfcfc0000fcfc0000c0c0f0f0c0c0f0f0ccccccccccccffffffff0000aaaa55550000ffff5555aaaaf0f0f0f0a5a5a5a50f0f0f0f0f0f0f0fffffffff05050505
  | 0, 6 => 0xf0f0f0f0f0f0000ccccccccdcdcdcdc0505555555555555ccccffffcccceeeef0f0f0f000000000ccccccccfcfcfcfc00000000aaaaaaaa00000000fafafafa
  | 0, 7 => 0xffff000000000000f0f0ffff00000000ffffaaaa00000000f0f0fffff0f0ffffffffffffffffaaaaaaaaffffaaaaaaaafffffffff0f0f0f00f0f0f0fffffffff
  | 0, 8 => 0xf0f0000000000000ffffffff0000ffff0000ffff00000000000000000f0ffffffffffffff0f00000ccccffffccccffff0f0f00000f0f0000ffffffffffff0000
  | 0, 9 => 0xfafafafa00000000ffffffffafafafaf0f0f0f0f0a0a0a0affff0f0fffff0f0f0000fffffffffffffffff0f0f0f0f0f0f0f00000f0f0f0f0fffff0f0ffff0000
  | 0, 10 => 0xccccffffccccccccf0f0f0f0f0f0a0a0000000000000ffffa0a0a0a0aaaaaaaafffffafaffffaaaafafa0000aaaa0000ffffaaaaf0f0a0a0aaaa0000aaaaaaaa
  | 0, 11 => 0xcccccdcdcccccdcd00005555ffffffff0f0fffff0f0fffff0000000055555555f0f00000ffffffff00000000f0f000000505050555555555ffffffff50505050
  | 0, 12 => 0xffffafafaaaaaaaaf0f05555f0f055550000000005050505fafaaaaa00000000ccccfcfcccccfcfcccccddddccccdddd0000555555555555fffffafaaaaaaaaa
  | 0, 13 => 0xf0f00000f0f0f0f5f5f0f0f5f5ffafaaaaaaaaaaaaafffff0f0fffff0f0ffffffff0f0f00000f0f000000000000f0f0fffff0f0f0f0eeeeffffaaaaaaaa
  | 0, 14 => 0xffff0000f0f00000f0f0a0a0f0f0a0a0f0f0fffff0f0fafaf0f0fffff0f00000fffffafaffff0000fafa000000000000ccccccccfcfcccccffff00000f0f0000
  | 0, 15 => 0xafafffffaaaaaaaaafaf0000afaf0000ffff0000fffff0f0afafafafaaaaaaaafffffffff0f0a0a0f0f0a0a0000000000f0f00000f0f0f0fffff0000ffffffff
  | 1, 0 => 0xf0f0f0f0fffffffffafaaaaafafaaaaaffff0000ffff5555000000005555000005055555fffffffff0f00000f0f05050fffffffffffff0f00000050555555555
  | 1, 1 => 0x5555fafaffff00000000fcfcfffffcfcfffffffffffffafafafafffffffffafaaaaaf0f00000a0a00000afafafaf00000000ffffffff0f0f0f0f
  | 1, 2 => 0x555500005555555505050505ffffffffffff0f0fffff0000ff00ff00fff0ff00fffffafaf0f0f0f000000f0f0000fffffafaffffaaaaaaaaccccffffccccfcfc
  | 1, 3 => 0xaaaafafaaaaaaaaa0000f0f00000f0f0ccccffffcccc0000ffffffff00005050000000000f0f0f0ff0f0f0f055555555a0a00000aaaaaaaafffffafa00000000
  | 1, 4 => 0xf0f0f0f0f0fffff3333000033333333aaaaffff000000000f0f0f0f00000000ccccfcfcccccccccffffafaf000000000000ffff5555ffffffffffff05055555
  | 1, 5 => 0xffffffffaaaafffff0f0f5f5f0f0f5f53333333303030303aaaaa0a0aaaaaaaaccccfefeccccfefeccccdcdcccccdcdcccccfcfcfcfcfcfc0000ffff0000f0f0
  | 1, 6 => 0xf0f0a0a0f0f0a0aafafafafafafafaf0f0f0f0f5f5f5f5f3333030333330303aaaaffffaaaaffff0000ffff0000aaaaf0f0a0a0f0f0f0f00000ffffaaaaaaaa
  | 1, 7 => 0xffffaaaaffffaaaacccccfcfccccccccffffffff555500005050505055555555afafaaaaaaaaaaaa0f0ffffffffffffff0f00000f0f0ffff00000000fffff0f0
  | 1, 8 => 0xfffff0f000000000fafa0000fafa000000000505fffffffffffffffff0f0ffffffffffffccccffffccccffff000000000f0f0f0faaaaaaaa0a0aaaaaaaaaaaaa
  | 1, 9 => 0xf0f0aaaaf0f0aaaaf0f0ffff0000ffffcccccccccccccfcfffff0000555555550f0f0f0f0f0f0a0accccccccfefefefe0f0fffff0f0f0f0f0f0fffff0f0f0000
  | 1, 10 => 0xfffff0f0ffffa0a0ffff0000cccc0000ccccddddcccccccc0f0f0000ffff0000fafafafafafafafa00000000fffffafa00000000fafaaaaaf0f0f0f0f0f0f5f5
  | 1, 11 => 0xffffffff0f0fffff0f0fffff00000000f0f0a0a0a0a0a0a0ccccccccccccdddd0f0faaaa0f0faaaaf0f0f0f0f5f5f5f50000000050505050ffffffff00000505
  | 1, 12 => 0xfffffafafafafafaffffffff05050000ccccccccccccfcfcf0f0f5f5f0f0f0f000005555000055550000fafa0000fafa0f0f0f0f0f0f5f5faaaaafafaaaaaaaa
  | 1, 13 => 0xfffffafafffffafaaaaaaaaafffffffffafafffffafafffffffff0f0aaaaa0a0afafafafffffffffaaaaaaaaffffaaaacccccfcfccccffff0505050505050505
  | 1, 14 => 0xf0f0f0f00000f0f0ffff0000ffff0f0fa0a0f0f0a0a0f0f0f0f00000ffff0000fffff0f0fafaf0f0ffffaaaafafaaaaaffff0f0f00000000000000000f0f0000
  | 1, 15 => 0xfffff0f0ffffffffffff0505ffff0505afafaaaaafafaaaa0000505000005050ffff0f0fffffffff000000000000f0f0eeeeffffeeeeffff00000f0f00000000
  | 2, 0 => 0xffff0f0fffffaaaafffffffffffff0f0f0f0fffff0f0ffffafafffffafafaaaa0000ffff0000a0a0a0a0f0f0f0f0fafafafafffffffffffffffffafa0000
  | 2, 1 => 0xaaaaaaaafafafafafafafafafafa0000ffffffffffff0f0fffffaaaaffffffffaaaaaaaaaaaaffffffffffff0000f0f00000f0f000000000afafffffafafffff
  | 2, 2 => 0xf0f0f0f0f0f0ffff0f0f0f0f0f0fffff0000fafa0000aaaafafaaaaafafafffffffffffffafaf0f0ffffffffffff0505ffff0505ffff00000f0f0f0f0f0f
  | 2, 3 => 0xaaaaafafaaaaafaf000005050000050500005555000000000505555505055555fafafafafafaaaaa0000000000000f0f050500000505000000000f0fffffffff
  | 2, 4 => 0xffffffff00000f0f0505050500000000aaaaaaaaafafafaf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x40001980802003
  | 4, 0, 0 => 0x38180009402804080040401c0c0040281000034
  | 5, 0, 0 => 0x28681a0007a8581c050983540a11068001ea16040141a1550c814300d0028201c050685d40a0b0680012a16028441a0f5040380e110028380a130684141005068402aa0e02850260d5040140c12002814220d0803d41c050680018a080282c14005
  | 5, 0, 1 => 0x11814220d1328940a110683d42c19028441aa2411814220d5040140c220028200a0b0684140a110683c42a19028441a105070141a0c10287c0a110687941c050e83438a19028181a00502834000c0da8380a010680141c050983400a080283400155
  | 5, 0, 2 => 0x7014280d0628200a2f1700143205088b400a05068002a095040b00a1106a8200a11068ad4100e028a81aa080282c1a0050701c220004a8141a001483d4500e0289c1aa19028681a0050b0200a0b06a8140c1200025432050883400a0509834001b5
  | 5, 0, 3 => 0xc8141a0014a8380a33190c541c051383460a16070141a0c5028181a0007a8380a0d0000d44a19028441aa0e02834200c5
  | 6, 0, 0 => 0x7014660d001118860e028cc1a0060401484002086d880251f814340d61c8380a3e0680187a0e028f01a0061d8204605030358100e0283474296000380a0d000314720506800701b6040380a0d000dd82c080701422366040380a06068d581025028441a1b607014660d0e0c582c080701422346
  | 6, 0, 1 => 0x7014220d2a0718105302948220d6288380a33068018100e029241a506070149e3c068018860e0283400386270201c05069358104c0283400416028441a4b0d8c58100e028601a006201280a47068018720e028cc1a206040380a49068c5872480291c1a006040140c420806d88c050303400456
  | 6, 0, 2 => 0x4014220b068018722507014660d6040380a060696581048028181a10614014220d0006d82c5807014220d6120380a0d000a58100e02844ae106040380a2d000a58100e0282c1a0062301422420011582c08029581a1b6029241a000d82587e0506800525561c8380a0d1c081880161f8141a296
  | 6, 0, 3 => 0x40380a111b001810050883436616040380a270699581c05198c800096040380a111a00181c0532034005d604014220a0006d82c0e028441a306040380a63001758480e02844c4006200fc0a110698581060070140c0d6040380a112f80182c0e028441a5e6040380a0d2e97181c052d834005a6
  | 6, 0, 4 => 0x40141a003706d8803f029581a00607014da06068258100e0283452216041b00a0d081758100e028443a0d6358380a0d001a982c0807014d20d607014284f030358100e029241a106230142257001158100e02844d0426040380a3c068e981067070141a296040380a66068018100e02908005d6
  | 6, 0, 5 => 0x4014ec420006d82c0807014ea0d604014ac0d0006d810053a034001b639814e411068018100506840821b6040380a06388018100e02834ba316041c00a060680180a0606800de096218380a470684181c05068a4125c6070141a00148998803f029b4220d6040380a140697588c050883436316
  | 6, 0, 6 => 0x23014220d0811580a110686c38316041f40a06068018100e02834f82963d8380a7a0680182c0e02990220d607014220d001798100e02834007960701484001482582c0807014226363c0141a001487980a1106800960f60b0200a3c0686d80a0d001743609604014da110686d88077028cc1a006
  | 6, 0, 7 => 0x70141a50148258100e029a41a0061c8380a6d198358100e028181a5460b0f41c053b0358100e028441a8060b0200a062106d8100e0284444006040380a0d1488181c05278340041607014280d1482581c050883474096040380a06190018100e02834fe5d61e8380a0d001058100503034fc006
  | 6, 0, 8 => 0x28f00c0d0002582c08240140c0d6040380a86138358100e0284464316200fc0a3c0680182c0508834360960b0201c050895d81025070141a296042140a1106a11880050883496216070140c0d0020d8100e02834205d60b0201c054103581c05088b400096128f40a110686d90277028cc1a006
  | 6, 0, 9 => 0x7014220d10825810050318c001b60408c0a1106a3d8100e028681a5c6070151c110680181005468b8001b604014d2420006d8100503034365c6070146606068c5918080289c1a1b6458201c054503582c0e02835122960284464000d82581c051e10800096440380a87068018100e029d41a006
  | 6, 0, 10 => 0x218581c05238358866c0291c1a006042540a0d001058100e0286884006072500c0d000259260e029e81a006040140c0d0024982c08360141a5d6040140c420006d8100508908365c6028441a540d82581005488f01a1b60b0201c052483580a6403034001b607014780d048c58100e0284520006
  | 6, 0, 11 => 0x4014220d4b86d88025028441a4b6040380a140d03581048028181a006040140c0d0d8c581c0508834f8096040380a0d14985810050a0181a1b604014d2570006d8102507014780d6040380a111904182c0802834821b6040380a0a000a58000508834000f5028441a004b06d8100e02a081a006
  | 6, 0, 12 => 0x7014283306a6d87e050c0340055607014220d1002580a1a06800360960401422420d8c5810050a044841b6040380a114d03582c3d070140c0d6040140c570006d8d83d028181a0060701422120002581c0503035320960b1180a11069158100e028441a7f6040380a1a068c59300508834001b6
  | 6, 0, 13 => 0xc8fc0a11068018100e028441a9f6200fc0a0d0010580a3c068013c09604014d20d0806d8100e029241a006041c00a0d001758100508a74001b6040380a6d068a58000802834001550b0380a4f030358d805278181a0061e8141a001486d81c051e034200964e0380a11068018100e028605a006
  | 6, 0, 14 => 0x510380a11068018100e02834f8416040141a002086d81c0523834004461d8200a1106a859400e028441a006218380a47068018100e028f0140064c0941c050883580a0606800820960b0201c050697580a4f06800521b6070141a290e0c584a0e028441a096200fc0a06068418106c02834005d6
  | 6, 0, 15 => 0x380a130680141c052d834001c6120380a76068018803f0283400376270a01c050883582c0e028441aa560401422630806d9100e02834f8a46070140c0d0f0c59100506801481b6040380a11068d581005069f8005d6040380a1a068418100e0298800296040380a11518018100503034201b6
  | 6, 1, 0 => 0xb0380a0d148258803f028601a00607014660d0826d81005068006e1b61e8380a110697182c08029d81a1b6070141a41048c582c0802844681b623014220d0011582c0e029581a096128f41c05068a5810051e03400a86040380a0d0829d8100e0284400a661d82046050883581c3f028181a316
  | 6, 1, 1 => 0x293c780d0006d81c050883558096040380a11069658100e028455600604014300d0006d81025070141a41607014220a0002587a0e0284484006040380a115500181c05278441a5c621814660d0006d872051f034001b607014660d000c187a051e034001b6040141a3a1486d8100e0284552006
  | 6, 1, 2 => 0x200fc0a760680181c0506800dc09607014ec0d000998100e029a41a3a60b0201c055703587a0e02850220d607014da640303581c05278448400607014221d19835810050895c201b60b0201c05088c98106007014220d6040380a11002b58800506800524b607014220d3082581c051900052096
  | 6, 1, 3 => 0x4014220d59ac981005089a0841b604014780d1d06d82c0e028f01a0960401484002e86d81c05368441a096040380ab1068019100e028441a316070141a0014a5981005088d0001b6040380a06068e981c052b03400096070141a102082581c050695052096040380a1106ac195e2407014220d6
  | 6, 1, 4 => 0x1c8380a7a068018104802834005d6070142262000258480e028181a006040380a061680187e050303400556040380a0d00031880161f8140c0d6040380a11210e98100e028356c4d6460201c0506ad59300e02834002960b0200a690686d8100e02844e2006070140c0d2d0c58100e0284400b46
  | 6, 1, 5 => 0x40141a7c1486d8100e028441abb6028441a000d9798100506800f21b60290800290d8258102507014ec0d6218380a0d002e98100e02ae41a0060b0200a113186d81c050883570316040380aae0680182c08070141ab760b0201c050d0358100e0f814220d60b0200a750686d82c08028181a1b6
  | 6, 1, 6 => 0x2834005d208258100e028181a2160401422220006d81c051e0340009602834521b048c581c050883400836040140c0d081bd82c0e028cc1a9b60401478062100180a110680036306028441a3a0d8258100e02844ae3a6360140c0d048c58100503034001560b0201c0506a9d8100e028441abc6
  | 6, 1, 7 => 0x40380a42080a58803f028181a006040141a102e86d8803f028441a5c6040380a0606b0180a111680036096042fc4605068a58100534834001b6070140c0d0497181c050303400266200947e05068a58100e028457c006041b04a05030359180e0289c1a096070140c47068c597a0e028441a5c6
  | 6, 1, 8 => 0x40380a91088358803f0284484006070150e0d0e0c58100e028181a7c604014ea0d0006d81c050310800096618380a11610018100508834365c6070142233068c58f00503034001e6128380a110697982c0802844ae1b6040940a0d1486d81077028f01a006040380a1106b0581c0508834000c6
  | 6, 1, 9 => 0x4014160d001bd8803f02850220d607250220d000258100e028445a1061f814220d0815581c050a0181a09602a38220d0006d81c05278441a596040380a0d0029d80a6408834001b60b0380a0d208258d8050303420096620380a3e0680180a3c21000360961e8380a0d0017581c050883470316
  | 6, 1, 10 => 0x41b00a06050018100e0283400c862031c0a060680188c050883474456070140c0d2802580a3c0686c123160401422900006d80a110686c42096040158c3c068018803f028441a31607014660d0026d81c050883400c560283420290d82581c0527834005d607014220d4b8258100e028181a206
  | 6, 1, 11 => 0x3c014220d28079810051e18c009e6040380a6d3b03582c08070141acb60701422ca0002581025070140c0d60401434420006d81c0508908123161e814ec0d0006d810051e0181a1060401428110686d8f005088343c316070141a001c26d8720e028cc1a5c63d8380a33068018100e0283400c96
  | 6, 1, 12 => 0x70141a0020825902c7028181a0061c8380a0d000318100e029d8c4006040941c050890981c05438c80009607014260d0026d81c0506801481c6070150e0d08071810051e108009e61c8380a332100181025028f01a1b607014220d4c8258100508834a01b60401414001486d8100e028f084106
  | 6, 1, 13 => 0x701422420802581077028340041604014920d0006d8f00508834201e63c014920d0007997e23028441a0961c8380a14068e180a3c06840360960b0200a06069bd84a3d07014ec0d60403998050883587a0e02ab81a006140380a06068018d60e0283400a461c8380a33068c58106c029b40c0d6
  | 6, 1, 14 => 0x70fc0a11068c58100e0283400cb6218148e0d0006d8100e028181a6160b0201c05210a581c05088343c316200fc0a1a0684181c05068006e0960b0200a0d2e86d84a050883436096070141a00149798100e028181400604014220d4f86d8800508834000f60b0380a760682591608070144e0d6
  | 6, 1, 15 => 0xb1b00a060682581005088014c1b607014920d280259260e028cc1a0060b014220d5286d8100508834000f6260141a00208258100e028cc64006040141a002e85581c050c0340009604014340d0806d81c3f028441a50607014920d048c58100508a8c001b607014220d2807981c050680052306
  | 6, 2, 0 => 0x40145e11210018720e02834203860b0141a290d8258100503034204161e8380a0d002dd8100e029b40c0d60b0901c050883587a0e028681a0060b0201c05088b580019028441a0050b0fc0a110695587a0503034001b6040380a5606971810051e034209e6040380a32000e1810056303400416
  | 6, 2, 1 => 0x40141a002e86d81c053203400296040380a63000a581c05278681a006638380a11068c58100508834b21b60b0200a3c030358106c02834001560401422ab0006d87a0508908001b607014da640883580a4f03034001b6070140c0d0e0c58803f02834005d6040140c0d001bd8100e02834525c6
  | 6, 2, 2 => 0x128f41c05030358500e028441ab6607014220d0003d8100e028441a3a607014221d068258100e02850ac0d604014d20d1d06d82c0e02a1c1a1c607014660d0003180a4f08908001b607014920d0802581060028441a1b6040380a06310019300e029d81a006120380aae0680182c080701478426
  | 6, 2, 3 => 0x40380a11050418100503034741b61c8380a330696582c0e028181a096040159c060680181c05438c8001c60b0380a110689980a14278441a1b6040380a116680181c0508834b43160b2f41c050883581c05031c4000963c014220d000998100e028501a296070141a5d048c581c0506800700c6
  | 6, 2, 4 => 0x3e8140c0d0002581c05069f052096040380a3c069718100508801681b6070141a003c8258100e0295c002960b0201c05680358100e02b3c1a006120380a11068018100e028445a0060b014780d0d8258100e0284c1a0061f814220d001558100e02834a0296200587e05088359306c028181a006
  | 6, 2, 5 => 0x70151c3c068018100e028685a0061f814340d001558100e0283400156200587e050d035800080282c1a005040147806068018100e028f0c6006200140c0d0012d81c0543834a81c60401422421d06d82c0e0284484096070140c320002581c05088cc1a5460b1e00a110687981025070141a5d6
  | 6, 2, 6 => 0x128380a0d148258100e028f01a316070140c0d002598100e02850780d60701422ca000c181c0506840ba096070150e0d0007181c0534834000960419c1c050883582c08028681a1b6070140c0d2a0258100508834001560401422320006d810bf11814ec0d6070141a29100258100e028f084006
  | 6, 2, 7 => 0x40380a3c2b8018760811814ac0d6510380a0d000a59300e028181a0061c8581c05068e18100e4a0181a0060b0200a060690581c050883400d2604014220d2a06d81c05088c812316070140c0d00345810050895c741b60b0200a3c06a798721607014660d6070142247068c58860e029b48e0d6
  | 6, 2, 8 => 0x6181422c20006d80a111983436316040380a11090018100e028181a9960b0380a490682581c050a0441a9660401484101486d88c050680052456040380a11069f187608118141a29604015a6270686d8f00508834001e6040380ad00680181c050884c1a0060701422630002580a3c0680036096
  | 6, 2, 9 => 0x40380a6d069758100e0283452596070150e0d000c18100e028f01a106620147c0d0006d81c1f1f814220d64c0380a140883581005488441a1b6040380a116a80181005068016e1b604014340d0006d810050303400d46070142811068258803f0283400a760b0a01c050883580a062100036096
  | 6, 2, 10 => 0x28cc1a000da6d81c050d03412316043580a1121001890050303400096041801c05068a580a060686c1231604014780d002798100506800ba6f60701422570002582c0807014220a620014220d0812d8100e02834825c60701422320802581005068014e1b6040141a102e90581c0508834a0096
  | 6, 2, 11 => 0x23014780d0011581c050a13c1a2960b0380a1106a2582c08070141a6e607014220d258c59b00e028441a006040940a060686d80a112106c123160b021ae05030358100e0281884106040380a42001058100506801921b6042fc4605030358720e0283400386200947e05030359023f028681a006
  | 6, 2, 12 => 0x120380a1106acd8102502844841b6360141a002e8258500e028441a006040380a0d208c582c0807014ac0d607014920d000258720519908001b6040380a140690582c3d028441a1b61c8380a13068018100e02b681ad9607014ec0d001799100e0283452316040941c050d035810051e108201b6
  | 6, 2, 13 => 0x1d88c0a11068258100e028441a616040380a32000a581005058181a0060b0201c05089898e63f028441a00607014340d080258100e0284414006040380ad36e83580a0606840360961c81428330686d80a0d00104360960b0149e110686d82c080701422dc6040380a0d0036d82c0e02834ba096
  | 6, 2, 14 => 0x230380a11068c587e050883436316040380a0d001b98100e028446c5c60b0200a421486d80a110686c3c3160435c0a06068018100e029d81a5c6040380a0d5e0a58100e0283576296040380a864503580a1121040360966f8380a0d003798860e02850660d604014780d0017581c05088c838316
  | 6, 2, 15 => 0xb0201c051e03581c0506800ba0961f814222d00155832050883400556040380a6d088359100e0283420a46040141a0020a798100e029d884006040380a560680181c0508834b2096028601a000d8258100e029d01a0061f814220d0f0c58100e0283420416040380aae310018100e02834a8296
  | 6, 3, 0 => 0x40380a0d080dd81005368181a1b6040380a143b0358b00e028441a5c6040380a1106b8180a110680096556302601c050883588016028441a4b607014220d0e0c58720519834201b6041b00a060697182c0e02844640960b0200a0d2e9058c00e028441a096040380a116e00181c05088015a096
  | 6, 3, 1 => 0x29d81a000d8258100e028601a10604014c6001486d81c05098cc1a006070141a38148c582c08070140c4260408c0a1106b8d8106c028188400604014780d003898860e028cc1a1060b0380a640303581c0503034005e636014c8060680181005068a4365c607014660d148c582c08070141ae16
  | 6, 3, 2 => 0x40141a290d8c58803f028445a006200640a1106801810050a034521b60b2601c05088358100e02b4c1ab56128380a4f088358100508834741b6041b00a06068c58106c028500c0d60701422710002582c0e028441a9660b0200a3c2106d81c050303400306041300a0d0810581c055883400096
  | 6, 3, 3 => 0x4014ae001486d8100e0283400e16040159e0d0006d81005088b4001b6070155c0d000258100e02a345c006040380a69210018100e028181a5c60b0380a1a068258800508834004b6460201c051383581c1f028441a096040380ae40680182c050303436096040141a002e90587e0508834000f6
  | 6, 3, 4 => 0xb0380a4f068a58100e02845ca006042fc0a5208835880050d034004b6040380a1121171810051e18c001b607014220d2a0258483f028441a006040380a911e03595e08028441ab26040640a110680182c050890836096040380a063180181c05088357809604014780d0d97182c3d070141a296
  | 6, 3, 5 => 0x40380a1403035810e707015ba0d6041300a3c0680181c056989c1a09602a1c1a000d87180a690680036096040380a692b8018803f028441a21607014220d0034582c08070141a416200fc0a0d080a581c0508834009660401478420006d80a8e1e034001b61e8380a11069859cc0e028441a006
  | 6, 3, 6 => 0x70141a290f0c587216028cc1a1b6040380a06069418100e0289c1ae8604014780d0d8c5810050883436216040140c0a001bd810050a0f01a1b6140380a33068019300e028441a006128fc0a110695587a0e02834006e6040380a82069718100e028441a9760403928110680182c88070141aa46
  | 6, 3, 7 => 0x2844c6000d825810051e15c001b6040380a11650018100e0283576416070141a005b82581c050d034000961e8380a6d088358100e02844843160b0201c05068dd81c3f0283452316040380a140890987a0e029581a006028181a000d8258100e02818ae006028441a1b0497180a110680036266
  | 6, 3, 8 => 0x42fc0a1106a858106c0282c1a0061e8380a11310018100e02a1c640060b0209805069058100508834f81b6231e00a110680181c05279b4220d6040380a690684182c0807014300d6040380a114e80181c05068014e096070640a11068018861607014660d61f814220d000998100e028181a7f6
  | 6, 3, 9 => 0xa112b8003609623014d20d0011580a11068008a1e6500380a060680180a110694036096040380a1131841810051e034201b6440380a0d0029181060360140c0d6040380a117480184a0e028181a09604014220d1006d81048028500c0d602850220d0d82581c050680192096
  | 7, 0, 0 => 0x5f8f41c050303400e0802b4c660d0006dc100e02850224706b9b01c050303400097040380a1106ba800e00040380a0d000dd8f00e028181a0004b8001025028441a1b61c8200a110684036e0807014220d000e1c0016040380a7606b0580a110680036097040941c050680052e00040380a112104182c0807014220d22b800720519834001b6
  | 7, 0, 1 => 0x3601422060680012e0807014220d75801c100e028441a2918b8387e050883400557040380ada0883400e00218380a33068018100e028441a092e38201c0508834002671c8380a870680012e400b0387e0508835c100e02868660d0038201c050a0441a297201b07e050883400e390b0201c0519835c1005198181a000db900100508834001b7
  | 7, 0, 2 => 0xb0201c0508835d0e0e02834002904879c1005088cc84000db8e47a0e028441a007041b00a110680036e00041300a0d00105810e7128380a1106b8200a3c0680036097041e00a110680036e00040380a180680181c0506800521b04b8212a0e028441a007218201c050883420e1607014220606825c2c08760380a1106b8581c05698441a097
  | 7, 0, 3 => 0x70141ab6000a412e16040380a1106879c104a07014220d0038201c050890800097040380a3c0303400e08298380a1408835d02401f814220d0038387e050680052097040380ad31e03400e000b020d805030358100e02bb4780d0038200a3c1f034001b7041e00a11068003ce050883400290d825c8008028681a000db9001c050883412317
  | 7, 0, 4 => 0x701422270680012e7807014220d048c5c10051e0440c0d0038201c0506800529b71ca201c050883400e16040380a1106ad9c80081f814340d003820c0c707014220d71c8380a4f0883400e0e028181aee00025c100e02844b60d003858100e1f814220d70708c0a110680012e08028181a002e905c000508834201b04b0217e0e02834005d7
  | 7, 0, 5 => 0x4014220d7700036e0807014220d081bdc100534834001b22b8201c0503034004b70b021de0e028441ae7807014220d28025c100e02850220d04b8380a86320441a007040380a3c0890800e40040941c0508835c100508834001b713a04100508834001b7360380a110682462e080285022330686dc803907014660d0038002c0802834521b6
  | 7, 0, 6 => 0x200380a11068003cec404014780d0006dc10f1070141a0014b8ec2c0811814220d707015a611068012ce46040141a001486dc106c128380a1106b8201c0506800529e71d8201c053b03400e085f814ec0d0006dc100e028441a5004b8201c050891c1a1071c9b01c051983400e0e02a1c220d00071c100e028441a00783b0c100508908001b7
  | 7, 0, 7 => 0x3c0380a11068003ce0807014220d08291d300e02b4c220d0038200a0d000a4821b7200380a110684012e811c8380a3306801c7208070141a001c3821d80e028441a007042fc7e053b03400e085f9e00a1106801c1c051e034001b04ba20100e028cc1a007040140c0d0006c8ae08790380a1106801d7e0e02834002904b8e42c0e02844660d7
  | 7, 0, 8 => 0x1d858100e028181ae6c07014220d08025c100e028181a005d39e01c050883420097200387e050d03400e7807014920d00025c100508908001b22b8201c05068005255720058100e0283452e00200fc0a0d000a581c051983400090e38201c77028181a0073c0387e050883400e051e0441a000d825c8608070141a002eb85810c707014220d7
  | 7, 0, 9 => 0x58100e0284484c28040380a1106801c0a1106800961b04b8201c050d034001b70b020d80e0283452e00040380a0d3e0a58000e028441a002f30201c052483400097200fc0a110d03400e085f8380aae06801c2c08070141a002eb8200a0d59800521b7041301c050684052e2507014220d00025c001604014780d0db0200a1119834201b7
  | 7, 0, 10 => 0x1e8380a1106801c6e4604014780d0006dc100e028f01a004f38f41c05088cc1a00707015a64f0680052e08360380a1105001c80c707014220d0038201c3f028681a00704014221a0680036e0007014220d000c188c08070140c0d0038201c0508bd01a0070b021e60e028441ae081f8140c0d0006dc721604014220d0db858100e02845140d7
  | 7, 0, 11 => 0x201c053483400c46040380a1121001c100e02834005d14b8200a3c08834009e7040fc0a112100036e0826014220d0006dc100e028181a0020b9382c08070141a29721858100e028441ae0807015a60d00105c10050895c001b22b8201c0523834005d71d82046050883400e00070141a29048c58100e028f0220d083b7c100e028181a007
  | 7, 0, 12 => 0x580a110686c12c0807014220d0812dc0008128380a0d14b0e4100e028342029707014220d0002536e08638380a1106801c1048028441a000db8e41c0508834003870b0380a0d000a412e08028440c0d00105c800807014ac0d0038201c050883566e37040380a060680038e08028f01a002086dc0008070141a102eb0200a1106801ea1b7
  | 7, 0, 13 => 0x42fc0a060680036e08128387e0503035c760807014220d2e3a058e0e028441a0071c8380a060680012e0807014220d2e365c100e028441a002cb820903f028441a0070b0201c0508834cae0807014220d44801d1816040380a3306b8201c0508bdc1a007440201c050684052e08070140c0d59801c000807014220d2e3021ec0e028441a007
  | 7, 0, 14 => 0x41e01c050680052e0007014c811068018103d028441a000db8217e0e0283400b77042fc1c050d03400e08070150e0606801c100e380141a0014b800100e02844c6006200e47e050883400e0004014780d0006d810051e03566000db8201c0569a1c1a007040380a1106801f4e0802845f2420006dc7608070140c0d0038201c050883400f87
  | 7, 0, 15 => 0x40380a1106801f8e0807014228a06801c2c0807014224706b8201c0506800ba097040380a11212cc00e087d8380a1106801c8c0508834001b04b8217e3f028181a00707014220d0027812e16040380a112b035c1c05089241a0004b858100e028441a6f7041b01c050680052e08028441a100d915c860e028cc0c0d003820c00e028441a007
  | 7, 1, 0 => 0x201c050a0441ac81040380a0d000a5c1c050680052a404b800100503108001b6040380a141983452e08070141a7e000a5d180e0293c220d003a20100508834001b71c9201c051983400e08071dc0a1106841c1005278441a000db8201c050883438317000380a0d080a412c085f81422420006dc100e028441a002d3821e60e028441a007
  | 7, 1, 1 => 0x40380a1106bf400e0807014220d002a1c100e02a1c220d18b8201c0506bb800297040380a8606800bae0e028441a0004955c2c0807014220d5238e41c050883412317200581c050883412e0508834001b04871c100e028441a00223938100e0283400297000f41c053b03400c43040380a1106801d5e1604014220d0db900f0050883400097
  | 7, 1, 2 => 0xb1b01c050883412e08250380a3306801c2c0807015a62706b858f00e028441a097200201c051e03400e43040140c0d0006dc10ff07014220d003918100e028441a107040fc0a110684036e050883566000d825c00080701422570030204a3d07014220d7120380a1106801c6e08288380a1106801c2c080708c0a0606b821fc0e028441a007
  | 7, 1, 3 => 0x40380a1106800dce08128380a116e835c100e02850a41106b8e4102507014220d702a1c220d0006c12e0807014220d00195c2c08260380a0d14ba30100e028cc1a0070b0200a111983436e43040380a1a06801c106c260141a0014b8597e3d07014220d7040380a11210b800e00041200a060680182c08070144e0606bc00100e028441a007
  | 7, 1, 4 => 0x7014220d0017412e0e0293c220d003a1c100e028448e0d0038380a4f08834001b7040380a110684038e16040380a1a06801c100e02a1c1a004db8201c05089581a007040380a1106800dee16040140c0d0006dc2c08028441a1b2e3820d80e028f01a007040380a110684082e0807016021106801c2c0807014220d04b8f41c0508834001b7
  | 7, 1, 5 => 0x1c8380a110684012e00041b00a0d001758100e028441a3a22b858100508908001b7070fc0a4f0883400e08070141a00149a9c2c0807015a60606b8201c051983420297778f41c050883400e1607014220d77025c000807014920d003058100e02a18220d7041b00ad30303400e4004014220d0012dc100e02844640004b858100e028f0220d7
  | 7, 1, 6 => 0xb0201c050883496e0807014220d2a025c7216040380a0d14b8200a0606800521b70010c1c052383400c0802b4c1a001486dc1c05198181a0004b8201c05438441a107040380a640303400e4007014220d00025c1c05698cc1a0004b8200a0623834001b7578200a110680036e000b0201c05069758002507014220d04b0380a110680204097
  | 7, 1, 7 => 0x201c050d03420c0e028441a0081825c100e0290800290db8591008070141a2970403846050303400e0807014660d003a1c100e11814220d2e3858100e028441a8f7040380a0d000a56ee00040140c0d0806d8100e028681a0014b820a60e028441a007000200a0d0010436cef070149e1106801c803f02844660d003a302c08028441a1b7
  | 7, 1, 8 => 0x4c1b01c050883400e4007014340d00025c110407014220d0038200a1121000521b7041301c050680052e001d820460508835880083b814220d0038201c0508834741b7041300a1106800dee43070fc0a0606801c100e02b38220d0038201c05138181a007040380a11068012ce0807014222706971cf00e028441a0004b8380ad30883400307
  | 7, 1, 9 => 0x3d8201c053b03400e085f8380a1106acdc1048070141a0014b8201c051f0441a0071cb1c1c050883400e7d07014220d00025c103f028441a0071b8200a1106800365c7042601c050883400e001e8380a0606801810050883400380dbb7c100e02834005d7000200a112104036c0023014220d0011582c08028441a1b22b8201c05198356c007
  | 7, 1, 10 => 0x40380a3c0883400e08028181a000d825c100e02844660d1039001c0508834004b70701422330682462e1604038ee0508835c1048028448e0d0038201c0503034205d7408380a110680012e0807014ec7a06801c100e028601a002ab8380a14088cc1a097041b0ee050883400e000b0380a0d1482582c08070141a2926b8201c0506800ba417
  | 7, 1, 11 => 0x200201c050303420e0e02c14220d00025c8008070141a0020b8207a0e0283400297040380a140889c1ae0807014220d1c081c100e028440c0d2e3800100e028441a596460201c050889c1ae0807015a61106971c804a1f814220d0038380a5b0303400097040380a1a0680012e08028441a002e905c000e0293c0c0d0031181c050883400557
  | 7, 1, 12 => 0x460200a110680036e16040fc0a110686dc100e028441a0025b8380a64088181a0071c8201c050680052e08128380a1119835c104a028441a000db8200a1121000360970401478060680036e00041801c050883581005698f01a000db8e4100e0291c1a00704015da3c0680036e81041dc0a1106801d7e0e029d81a0004b800100e02834005d6
  | 7, 1, 13 => 0x620201c050883400e08360380a0606841d1008070141a0014b8201c0508818840070401428110680036e0807014220d83001c106c02b18220d003820d80e0283400417040380a4f0680052e0807014220d0023dc100e02b4c22420038201c051e108001b7040380a0606801bce16230201c0508835c1005430181a000db8e41c051983400387
  | 7, 1, 14 => 0x40380a14088181ae0004014ec0d0006d91008070141a005238201c0569850220d7040380a0d080a436e0e02834002904871c000e028509e1106b058100e028441a417041b00a110303420e08028441a1b048c5c8008070141a001bb8e4100e0283400a470401478112100036e08128380a0606801c1c0506800524104b858100e02b18220d7
  | 7, 1, 15 => 0x40387e050883442e245f8380a1106801c100e3b814220d0038e4100519834001b7040387e050684052e08070141a0014935c800807014300d0038380a06068003609704014220d080a436e080283400290da79c1c05088cc1a1004b8201c05088181a317040380a0606c2000e16040380a1106871c8008128fc0a1106b8201c050883401077
  | 7, 2, 0 => 0x70fc0a060680012f0a040380a1106801c721607014220d04b8e41c050a0cc1a007028440c0d0006c12e0e02a1c1a0014825c0ad308834001b04b8201c050883401097041284a0e028441ae0e028181a0004879c2c0807014220d59b858100e028cc1a297460e41c051983400e40230380a1106801d1616040380a0606b9007e0508834001b7
  | 7, 2, 1 => 0xb0217e3f028441ae08070140c0d0026dc7a0e028441a0014b8201c050883400d4704014220d003a036e16040380a0d14971c1c0508908001b04b90c100e028cc1a0070b0201c05438441ae0e02844340d00025c7616040380a1106b858100e028441ad970b0217e050883436e0807014220d85801c100e0284464000e38201c050883400ba7
  | 7, 2, 2 => 0x6f8201c050883400e0e028441a1b048c5c100508834201b04b8201c05368188e0d7040fc0a11068003ce0e0293c220d000a5c1005088356c000db800100e02ab81a006230201c050883400e081f814220d0006dc0016040380a1a06b1301c05088340009704014220d0006c3ce00040380a11190018720807014780d0038002c08028181a1b6
  | 7, 2, 3 => 0x41b00a0606800bae08070141a00209a9c1c3f028441a0918b8217e0e11814220d7040380ad3088356ce46040140c0d0006dc8025070fc0a1106b8201c0503034009e707014220d0487862e0807014780d0806dc10ef028441a000db8217e0508834004570005810050890836c4807014220d00025c80160408c0a1106b900100e029d81a007
  | 7, 2, 4 => 0x202fc7e050883400e0807014e41106801c000e028f01a0004b05810d707014220d70401478110684036e08070150e1106951c106c07014ec0d0038201c050898c009e7440380a110680148e08028f01a000da79c720e028cc1a000db8387e0508834004575f8380a060680012e16040380a0606975d1816040380a0d14bafc1c050883400267
  | 7, 2, 5 => 0xb0201c05089d81ae0e0293c220d00259c100e028cc1a0014b800100e02b4c4e0d61c8387e051983400e8b040380a0606801c0008029a41a000db118100508908001b7040141a002e8a436e0807014224200279c7205088cc1a000dbc301c050883400097040941c050883436e3d07014220d00025c860e028188e0d0038201c0536844660d7
  | 7, 2, 6 => 0x40380a0d000a4b8e8807014220d00025c100e02a1c220d0038201c050680070297070149e110680012e0863814220d0006dcd60807014220d0038201c05368181a007040380a0606800aae0807014220d00365c100e028441a001bb9002c08070140c0d71c8380a110680012e00200fc0a060680188008360140c0d0038201c050680052e37
  | 7, 2, 7 => 0x41300a110680082e00040380a0d002dd81c050303400092d3800100e028681a006040380a180883400f0d040380a1106801c2c08360380a0606b8200a117b834001b7000200a060680036c080701422620038dc10050303566000db900100506800521b7000200a110686cb8c00070142233068c58860e02844660d003820980e0283400417
  | 7, 2, 8 => 0xb0201c05068a436e0e02b4c9e0606801c800811814220d003814220d0006d3c097040380b0e0883400e0e028441a1004879c106c0283400290db800100e0283400a760b020d805088181ae2807014220d003a1c100e02948220d0038ec100e028681a007042541c050680052e40040fc0a0d000a5c000802844c6000db0380a110684036097
  | 7, 2, 9 => 0xb0201c3f0283452e0807015a60d00175c2c08028441a290db8001c0519834009b60b0380a111983412e395f8380a3306801c100e028441a002f3820940e0283400297040380a11068e800e81041b00a0606801c000e028181a0918b10c1c050303400097070fc0a110684012e08250380a4706801c10050890966000db858100e028441aa17
  | 7, 2, 10 => 0x1c8201c050680082e16070140c0d00025c0008028441a1b18b0201c051e0cc1a007218200a110680036e1607014220d04971c000802850220d0db0201c05088340030707014220d0002570e0807014280d000a5c10d707014220d0038e5100e02834002970b0201c0506ad852e0807014220d0826dc10bf128380a1106ba30100e0283400297
  | 7, 2, 11 => 0x587a0e028441ac000401422570006d81c05698509e1106b8200a110680036a87040380a0d000a48ae08070fc0a1106985c8008070140c0d003a20100e0283400417200201c0508834b8e08070141a002eb79c100e02a18660d0038201c05068a412317200587e050883400e0508834001b04955c0008128380a0606b0e4100e028181a107
  | 7, 2, 12 => 0x70140c0d000a412e08070141b0800175c803f028448e0d0038380ad306800520970b0200a110686c12e40040380a1121001c1c05088361e0004b9001c3f0283400297070140c470680012e08360380a1106971c1078070140c0d0038380a111983400a470401422421700036e4004014780d0006dc8c08028441a100db8201c0508834209e7
  | 7, 2, 13 => 0x40380a1106840aae00200fc0a11068418100e028441a0050b8200a1106800366f7000380a060684012c08070141a1014a91c2c0807014780d0db9007e050883400297000e41c050a0cc1ac00070141a00208258106c028f01a000db8380a110680070a470b0217e0e0283452e8c0b0380a1106825c7208070150e0d0038002c0e0293c220d6
  | 7, 2, 14 => 0x4014220d1d06c8ae0e02a1c1a0004871c100e028441a7c14b8380a1106801c6097200201c050883462e81040380a0606801c1c05088cc1a0004b8201c0506800521e7040380a640883400e0807014283303035c2c08028f0220d0db900100e02850220d7040380ad30a0cc1ae08360380a1121001c10050891c1a000db8201c3f029b4220d7
  | 7, 2, 15 => 0x43bc1c050680052e08028441a005206dc106c07014220d18b9000a110680036097041e01c050883462e0007014220d0f0c582c08128380a1106b820d80e02850220d707014220d7500012e0e0293d8c1106801c100e02834202904b8201c0503035dc007040380a1106bb8b8e0e028441a001c025c100e3b814660d0038e42c0e028cc1a007
  | 7, 3, 0 => 0x3c014220d0006c12e401f814220d00025c720e028441a000e38201c05890441a007040f41c053b03400e083c0380a1106941c10bf070141a003738380a11068a412317040380a0d5b00148e0e028441a0004899c100e028441a0088b8201c051e03400457040380a110680220e0807014220d3e291c000e1f814220d18b10c1c3f028441a007
  | 7, 3, 1 => 0x40380a1106840bae39040380a7606801c1c05279c8220d0038217e0e029581a007040380a0d001753ce1607014220d0d825c763d07014220d0038200ace08834001b7040380a11069f000ebf1e814220d0006dc7216040380a2706b8947a0e1f814220d71c8380a332383400e6c028441a000d825c100e029a4220d003858100e028441ab27
  | 7, 3, 2 => 0x40147c110680036e08028181a0014905c1c05430181a0004b8380a112d83400097460380a110680012e16070fc0a1106825e2616040380a1106b8204a0e028441a297000e41c051983420c08070158c3306801c2c0e028441a090f39281c050883400097040941c050891c1ae3907014660d000a5cf0050883400090f3820980506800521b7
  | 7, 3, 3 => 0x40380a0d4480052e0807014220d8a001c10051e0441a000db858100e028441a9b7000200a0606800dec00040380a0d149718100e028441a4b10b8201c05198181a107040380a330680082e00040380a6d0303581c050680052094db8380a140883400097042fc0a1106acc36e08638380a0d000a5c100e028f01a000db8201c05768441a007
  | 7, 3, 4 => 0x44581c050883400e390b0201c0503035c107807014220d0838001c053b034000960b0201d15028441ae401f814220d0012dc107807014920d0038e4106c028181a007040380a1106801bce0e028441a0022825c1005698181a000db814220d7700036097040150c110680036e085f8380a1131001c100e028cc1a000e38201c3f028f01a007
  | 7, 3, 5 => 0xb0201c05088353ce08028441a002586dc72080283400290db820d80508834009e7040380a112130800e3907014660d00025d7e251e8380a1106b800100e029080029607014220d080a412e40040380a1a06841c100e0281884000db800100506800ba1b6040380a1a0303400e08070141a001c071c100e02b4c340d0038f41c0508834005e7
  | 7, 3, 6 => 0x218201c052383400e0807014220d84001c7a0e02844ec0d0038597e0e028441a09704014220d0012c3cec404014220d0006dd10080283400290db8201c0508828006f70401422062100036e08260380a0606801c000807014220d1d32fcf005088340009704015a6112100036e08128380a1106825c100e028441a5c4238588c08028441a1b7
  | 7, 3, 7 => 0x898201c050883400e16040380a5606801c1078028441a002ab8217e0e028f01a007000581c050303412c16040380a0d14a91d1616040380a1106b800d8050303400096041201c050303400e00040380a0d148c581c050883400e804b90c100e0283400297000201c050a03452c39040380a2706801d020807014220d0838201c050883400b27
  | 7, 3, 8 => 0x40380a110680136e4023014220d0006dc1077028441a000db91810050883400457000141a001486c12c00120380a110680181c05088356c0004b800100e028445a006041200a110303400e0807014220d0045dc2c0807014220d2ab8201c0506bf400297000fc0a1106800aac0e1f814220d00025c1c0508834004b22b80080161f814220d6
  | 7, 3, 9 => 0x1c8201c050303400e08074540a1106801c720807014220d2e3bbd300e028441a0073d8201c050883400e00040147806068018761604014220d0db858100e02834520970701422f40680012e08128380a110692de1408028441a000dbbbc1c050883400097200201c0506800bae08028441a000dc25c2c08028441ab30db8207a0e028181a007
  | 7, 3, 10 => 0x41b01c0506800bae0807014ec0d0038dc7616040fc0a1106ba20100e028181a0070b0380ad3278441ae0807014220d00185c10bf028441a0025b820900e02850220d7040380a333b03400e08070141a00149bdc100e0293c0c0d0038201c050883401187000201c051e10800c0807014da1123835c100e02844f40d0038201c050684052417
  | 7, 3, 11 => 0x40380a060684036e16040380a1106975c1c050303400090e38200ac608834001b7040380a0d0010436e0807014220d00465c1c0543844660d0038e4100e0284484007041b00a1106800bae08788380a1106801c000e02a1c1a000e3118100508834001b7040380a112483400e08070148e0d000a5c1060360380a1106b8e410051e034001b7
  | 7, 3, 12 => 0x40387e050303420e8b040380a1106801c1005088181a100db9001c050680052097000380a1106824b8c0007014220d000998100e1f8141a0020b8200a0606800369e704014220d0010436e001c8581c0519835930bf07014220d00390c1c050891c1a007230207e050883400ec707014220d00025c720e3b814660d0038200a1106acc00457
  | 7, 3, 13 => 0x1c8201c050883462e0807016361106801c8c0e028441a0022b8200a1131800369e70b0201c05198181ae3f028441a000d915c100e028441aa50038200a1106800361c70b0201c05698cc1ae39040380a1408835c106c028cc0c0d0038201c05088681a107040380a110680234e08070141ab600105c80083c014220d0038ec100e11814220d7
  | 7, 3, 14 => 0x5f8f41c050680052e080284484000da79c0078028441a000f31b01c050680052097043bc0ac60883400e78070141a0014825c2c0807014780d0038ec803f028441a007070150e060680012e0807014284f08835c00051e034001b04b0217e77028441a00707015a6870680012e0807014da1106801c100e028441a002ab8201c0508908201b7
  | 7, 3, 15 => 0x7014220d0487062e08428380a1106971c7608028441a000db8380a1106800125a7040947e050883436e08070151a1121001c720508834001b04b8f41c05088181a007000201c0508834f8c16041e01c0508835c1104070141a0014b858100e028181a5c7000380a112100012c8c0b0201c0513835c10051983400290db820980e028441a107
  | 7, 4, 0 => 0x42fc1c050680082e0004014340d0006d810e707014220d00390c1c050883400097070149e110303400e0007014281106825876081f814220d0038201c051e034006f7041201c050883420e081f814220d59801c100e028681a002ab8201c058d8681a007040150e110680036e1607014220d14825c8016040380a1a06b800803f028681a006
  | 7, 4, 1 => 0x40380a060680238eff07014220d00025c0008028f01a004f3058100e028441aee746058100e028181ae08498380a1106801c1c05438441a0918b8001c0508834a0096040380a1106800bae0e02835dc0014825c100e02a181a0014b800100e028f01a10627058100e028441ae810b0201c0508835c100e02a188e0d0038201c051e03400297
  | 7, 4, 2 => 0x40380ad30680070e08028f0660d0006dc2c0811814220d0db8201c053b034001b7040380a0606801c6e0e02c04220d00025d100807014220d0838200a0606800ba1b7000e41c050680070c0807014223306971c0008028181a0020b0201c0506800524b70b0217e0e029d81ae00040941c05088358100e028441a008138200a11068e8001b7
  | 7, 4, 3 => 0x200200a060680036e0e028448e0d00025c100e028f01a0004b858100e0283452417040387e053b03400e083c0380a1106801c1c050883420090e38201c0503034005c70401422760680036e8c040380a2706801c10bf128fc0a1106b8201c050883401037040380a060680070e160401422270686dc100e38014220d0038380a1106800de097
  | 7, 4, 4 => 0x41b00a060680036e083e8380a1106801c100e3b8141a0014b900100e0283400a771d858100e029581ae00140380a1106801810ef07014ec0d003900103f028181a007218201c050303420e000b0201c052b0358000e029241a0004b0200a1106840369e7040380a3c1f03400e0807015b41106971c100e0284466420038200a0d000a436457
  | 7, 4, 5 => 0x41281c050303400e3b0b0201c05068a5c100e028441a00713938100e028441a007440380a110680136e08070142233068c5c106c07014340d003a04100e028441a007040380a0d7e80082e0e028441a0052025c1c05438441a1004b858100e028181a1b7200200a112100036e0807014220d00475c100e028441a7e0038f41c05089e81a007
  | 7, 4, 6 => 0x40380aae0883400e0807014280606801c106c0284484000dbb0c100e02844840070b0201c05088681ae00040380a11050018100e029a41a0022b8201c052d8181a007460201c050303400e16040387e0503035c100e02850220d1c38581005088181a1b7460201c0508834b8e16040380a0d00105c106c1f8140c0d0038581005698441a1b7
  | 7, 4, 7 => 0x620201c051e03400e08028356c001486dc106c26014220d0038e4100e02834005d7070150c640303400e08779b00a0606801c8c08070141a0014ba04100e028681a0070b0217e23028441ae0824014660606801c103f0283400290db9301c050680052097000201c0508834c2c05088cc1a000d825c100e02c14220d003858100e02844841b7
  | 7, 4, 8 => 0x701478110680012e0807015a60d5b0a5c100e028181a1014b8201c0534834001b70b020900e028441ae08028f01a000d915c0008070141a003730201c050311c1a1070401422270680036e0807014660d0026dc100e028181a0022b8201c0563034002970408c0a110680036e16041301c0508835c100e028181a0918b858100e028441a847
  | 7, 4, 9 => 0x40380a0d0029082e16042fc1c0503035c000807014da1106b020d8bf028181a007040380ad30889c1ae08029a4220d0006dc1c05698181a0004b85810050883436b27000201c052b03400c0807014224200115c1c05430441a0004b8007a0508834001b6440380a0d000a548e08070141a0014871c800e1f8140c0d003800100e0283420416
  | 7, 4, 10 => 0x7014220d0012c12e08128387e05068a5c720e02834002904b8000a4f08834001b6000380a110687062c08070140c0d003a1c100e02835660014b858103d07014220d7040380a110686cb8e0807014220d001a9c0016040380a3c06b0001c0506800ba096200fc0a110303400e083631c0a0606801c760807014ac0d0039007e05698441a007
  | 7, 4, 11 => 0x40380a110d03400e4004014220d0806dc10250708c0a1106ba201c0506800520970401422060680036e08070150e0d000a5c100e1f814220d2e38201c050898c001b704015da110680036e08070140c0d00079cd608070141a0014b8201c0508834203875f8380a1106800bce3b040380a0d000a5c100e0283400291bb8217e0506800521b7
  | 7, 4, 12 => 0x498f41c050883400f0d040380a0d000a5c80251f814220d003918100e028f01a007040380a060684012e081f814780d0006dc720807014283306b8200a1106c50001b7040380a0d0010412e16440201c0508835c10bf1f8141a0014b800100e02844c4006041cc1c050883400e16040380a4f08835c100e028441a005bb8201c05030356c007
  | 7, 4, 13 => 0x40380a1106801eae0e028440c0d048c5c00251e8380a1106b0581c0508834121c7041b00a110684036e08070fc0a1121001c104c07014220d003858100e02819140d7040380a110680108e08778380a0606801c0a1106800364504b8201c050895c00457200207e050883420e08260141a0014905c100e028441a0053b8201c050883400927
  | 7, 4, 14 => 0x581c050883412c16040380a1106935c8608360140c0d003820900e028441a0070b0200a110686d3ce08250380a1106841c100e028441a1b18b838ee050883400097040380a7606800dce080284484c20006dc100e02850220d0db8201c051e03400417000200a42000a436c401e8380a1106801c1c05088cc1a004db8204a0508834001b7
  | 7, 4, 15 => 0x40941c05088181ae16040384605068a5cd83d07014220d0039001c05278441a007040941c05698441ae08070fc0a11068c5c100508834001b5938ec2c0e028441a0970701422320002438e08070fc0a1408835c100e028441a1e18b8e41c05198181a007040380a1a068014ee3907015a63306801c0008028441a3a0db10c2c08070140c0d7
  | 7, 5, 0 => 0xb020d8050303400e00070142232000258110c07014220d0038201c053b03400297000200a0d0017482c0807014220d00479c2c08070144e0d14b8218e0e028181a007040380a1116800aae00040380a3c068018100e028f01ab30038201c05088cc1a597040380a117c90800e080701422570006dc10bf07014220d2e38581c05438441a097
  | 7, 5, 1 => 0x42fc1c050890800e0e02b18220d00025c100e028441b1f0038201c0508b741a0070b0210a0e028441ae6c070149e1106801c8c0e028441a0004b8fc0a110680036097000201c0503034b8c0020014220d0012d8100e028441a1022b8011808070144e0d6040380a3306800bae085f814780d0006dc104807014340d003814220d0006c121e7
  | 7, 5, 2 => 0x140380ad30883400e08360140c4706801c0008070140c420030380a1103034200971c8380a14088cc1ae0007014220d2a02581c0508834004104b820d80503034006f707014660d000a548e0007014c806068018800e1f814220d083a20100e028441a00704014220d0006d36e39040380a3306841c2c080283400290db8fc0a1106800121e7
  | 7, 5, 3 => 0xb0201c050303452e080283400290d9bdd7e3d07014ec0d0038e4100e028681a007000200a3c2100036c0e02a1c220d2a025c2c0807015a60d14b820d8050303400297042fc1c050a0441ae08070140c0d00169c100e028441b200038e4100503034001b7040380a064503400e0e028509e1119835c2c08070140c4706babc2c0807014220d7
  | 7, 5, 4 => 0x1c8200a112100036e0807014281106965c2c0807014220d5ab800100e028181a316040380a060680088e0e028441ab300025c100e028441a0026b8201c050883401217000201c050a0181ac0e028cc1a0014825c100e029d81a0004b8201c0508834201e7040380a1106ad9d0e000b0201c050690580008360140c0d0830001c050883400966
  | 7, 5, 5 => 0x40380a110680170f22040380a1106801c100e0289c1a0014b900100e028445a007200fc0a1106800aae3907014660d0026dc1c05438441a0004b8380a0d000e0520970403846050680052e16040380a1106b8dc00080283420290db001300e028441a0060b0201c05088cc1ae3b07014220d00025d7e0508834001b04b8941c3f028441a097
  | 7, 5, 6 => 0xb0201c050303412e1604014780d0006dc2c0807015b41106b8007a0e0283400296042141c050883400e08360140c0d00025c100508834001b2ab9180a1106800364572005810050883436e08028441aa50006dc000e028681a0004b0201c05069f052a47000140c0d0006c12c080283400295206dd7e3f028441a0004b858100e028441a387
  | 7, 5, 7 => 0x380a4f0680052c0807014da1103035c100e02b4c8e0d0038200a0d000a436097040151a112100036e08070140c0d001bdc480807014220d003858106c028441a1b70b0201c050890800e3907014223306841c103f028441a002ab8000a112100036096040941c0508834c2e400b0207e0508835c100e02834f80014b8201c055703400e37
  | 7, 5, 8 => 0x200201c050684052e00040380a0d0010582c08070150c0606ba302c0807014220d707014220d0002460e056993c220d0006dc2c0e11814220d04b820d805430181a007040380a060680052e08028440c0d001bdc100e028441a292e3858104a07014220d7070140c0d0017412e08638380a1106841c100e028441b0f003abc100e028441a007
  | 7, 5, 9 => 0x200380a060680012e00200947e05088358100e02b4c1a0052380010051e034201b6040380a11068016ae00440380a0d0029181c05089d81a0004b9cc1c05278441a007358201c050680082e08028f01a001486dc2c0e028444e0d04b858100e02850220d700014220d0d82462c0807014220d00471c100e02834005d0db90010050883400457
  | 7, 5, 10 => 0x40380a870680038e08360380a0d080a5c1116070141a0014b8201c050890800297000217e23028441ac08070fc0a0d00175c100e028181a005238200a1106800ba1b7
  | 8, 0, 0 => 0x1c8201c05698441a008000201c050a0441a007000201c05430181a00700230100e028441a00700058100e1f814220d700020940e028441a0070b0201c05088340029800058100e028441a1b700020d80508834001b700100103f028441a007000201c05030340009700100100508834001b7000201c0508834005c7042fc1c050883400098000201c050883400387040387e0508834004b8
  | 8, 0, 1 => 0x40380a1106acc001b80005810bf07014220d7000380a110303400097040380a110680052a48000380ad30883400097001001c3f028441a0070b0201c05088340009820020d80e028441a008000e4100e028cc1a007000201c05088342029700000100e029d81a006000201c050883400457000201c050883412317230201c0508834001b8040380ad3278441a0081c8201c05088181a008
  | 8, 0, 2 => 0x218e0e028441a007040380a11198181a008040380ad3088cc1a008000e41c05088cc1a0071c8201c0508834009b800021de0e028441a00740820d80e028441a008000201c05088342009700000100506800521b6040380a110680052098000201c05088356c007000201c0508834001e7000002c08070140c0d640900100e028441a00800000106c028181a006000201c050883400e87
  | 8, 0, 3 => 0x40380a1106800524181d858100e028441a008000000a110680036096042fc1c05089d81a0080010c100e028441a00700000100e02850220d6460201c05698441a00800058100e028441a297000e4100508834001b700000100e028448400600020d80e0283400297200201c05088681a0080000010051e034001b600100100e028340029700000100e028441a5c61d8217e0e028441a008
  | 8, 0, 4 => 0x1e01c050883400097040380a1106800121c8043bc1c05698441a008408e4100e028441a008000201c050883400a47001001c050883400097040387e05088181a008040387e05698441a008040380ad30883400e88040380a1103034001b81c820d80e028441a008040380ad308834001b8000201c050891c1a007000201c0508834006f7200e4100e028441a00800058100e028441a097
  | 8, 0, 5 => 0xb0201c23028441a008200201c05088cc1a008000201c0508834004b7000e4100e028340029700000100e02834005d6000201c05698181a007000380a1106bb800097000201c05430441a007000201c051e0441a007042fc1c05088181a008040380a87088340009800020980e0283400297040941c3f028441a008000200a1119834001b7002fc7a0e028441a007001b01c050883400097
  | 8, 0, 6 => 0x40380a110303400298040380ad30883400298040380a110311c1a008000201c05630441a00700118100e028441a007000207e0508834001b70b0201c05088181a008000ec2c0807014220d7000201c77028441a007000001c050680052096218201c05088181a008000200a110680036457041b01c05088cc1a008040380a1106800369e80b0201c050889c1a00800220100e0283400297
  | 8, 0, 7 => 0x217e3f028441a007040380a110303400098041b01c0508834001b8040380ad30883400098000201c05438441a007200201c3f028441a008000ec100e028441a007000217e0508834001b7000204a0e1f814220d7000e41c050883400097000201c050883566007000201c051983400297200201c0508834001b8000201c0508834001c7000201c05088181a107000201c050883400417
  | 8, 0, 8 => 0x41b18e0e028441a0081c8201c05088cc1a008041b17e0e028441a00800100100e028181a007000201c05089d81a00700058100e028444e0d7200217e0e028441a00800058100e11814220d7000201c0503034005d7043bcd80e028441a008041201c05088cc1a008040380a86088181a00800000100508908001b6041b01c3f028441a00800000100e028681a00600000100503034001b6
  | 8, 0, 9 => 0x20058100e028441a008040380ad3630441a008000201c050889c1a007460e4100e028441a008000201c23028441a00700000100508834201b6000201c0506ad800297000201c3f0283400297000200a1106800521b7000380a111983400097000201c0506800521b700058100e028440c0d700058100e02b4c220d700020d805088181a00700020d80e028181a00700058100508834001b7
  | 8, 0, 10 => 0x40380a111983400388000204a0e028441a0071c8201c3f028441a00800020d80e028441a107041b01c0508834002981c8201c0508834001b8000200a3c08834001b700100100e028441a107041b01c0508834006f8200201c050883400298000201c051e034001b7000217e0e0283400297000001c05278441a006000200a1106800360970b020d80e028441a008000007a0e028441a006
  | 8, 0, 11 => 0x118100508834001b7000201c0508834009e7040380a1106bb800098000e4100e028181a007000002c08028441a1b6000201c0508834009b71c8217e0e028441a008040380a14088cc1a00800058100e0283400297042fc7a0e028441a008000387e050883400097041b01c050883400098041e01c050883400098000380a1106800121e7000380a110680036097200201c050883400098
  | 8, 0, 12 => 0x1c050883412316000380ad3278441a0071c858100e028441a008000201c05068005209700058106c07014220d7000200a1106acc001b7041301c050883400298040387e05088cc1a008000201c050883400557001002c0807014220d700000803f028441a006000001c050303400096000201c050680052a47040380a1119834001b800000100e0283420296002fc1c050883400097
  | 8, 0, 13 => 0x20f00e028441a0071d900100e028441a008040380a110680036458000201c05198181a007000201c05698cc1a007440201c05088340029800000102507014220d6000e4100e028441a107000581c050883400097042fc1c050883400e381c8201c05088340029800000720e028cc1a006042fc1c05088cc1a008041281c3f028441a008000201c0508834005d7040380ad3088181a008
  | 8, 0, 14 => 0x40380a111983400298042fc1c0508834001b8040380a111991c1a008000201c0506800524170b0201c0508834005c80b0201c05088cc1a008000217e0e029d81a007000201c0508835dc007040387e0508834001b800204100e028441a007000201c050a044660d7000002c08070141a2961c8201c050883400098000001c050883420096000380a11068005209700100100e028681a007
  | 8, 0, 15 => 0x20900e028441a007040380a1103034005d8040380a11198340009800020980e028441a007000201c0508908001b7000201c05088681a007043bd7e0e028441a008000201c3f028181a007000e42c0807014220d7000200a1103034001b746058100e028441a008000200ad308834001b71c8201c77028441a008000201c0503034001b7042fc1c3f028441a008000201c05088cc1a107
  | 8, 1, 0 => 0x40387e050891c1a008000201c0508834201b7000380a1106800121c7040380a1106800521b800220100e028441a007000201c05278441a007041b01c05088181a008041b01c05698441a0080b0201c3f028441a008000207a0e028441a00700000100e028f01a006200201c05088181a0080b0201c0508834001b8200201c05698441a008000217e0e028181a007000002c0e028441a096
  | 8, 1, 1 => 0x201c056983400297000201c050311c1a007040380a3c08834001b8042fc1c050883400298040387e050883400098040380a1106800121e8040380a11068003609800058100e028181a00700058100e028441a5c7000380a87088340009700058100e02844660d70010c100e028181a007000201c3f028441a107040380a1106ad800298000200a1106800369e7040387e050883400298
  | 8, 1, 2 => 0x200201c050883400558000201c050883400e3700000100e028181a10600000100e0283400416002302c0807014220d7000201c050303400297
  | 9, 0, 0 => 0x1c8201c050883400e00040380a0d000a58106c07014220d003900100e028441a007000200a110680036c0807014220606801c100e02b4c220d0038002c0807014220d6040380a110680012e00040380a11068418100e028441a0014b858100e028441a007000201c050303400c085f8380a1106801c100e1f814220d0038201c0508834001b7
  | 9, 0, 1 => 0x100e02844660d0038001c050883400096
  | 10, 0, 0 => 0x100e028441a006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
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
  | 0, 0 => 0xffc0f000fffc7f80ffc0f000f0f00000fa00f000ff007f80c5c0c000cccc0000003f0fff50700000ffc0f000ffcc7f80ffc0f000af8fffffacb8ab325f7c7f80
  | 0, 1 => 0xfff5f7f8000fffff000ffff8000c5c0cc3ccccc6666003f003f50707878ffc0f03ff0f00787c5c0cc3fcccc67e7000000005f7fffffffffffffa0800000
  | 0, 2 => 0x3f003f0f0c07f8fffffffffffc7f80003f0fc00f0ff878fff8fff2fffc7f80ffc0ffc0af8f8787c5c0c000dcfc0000ffc0ffc0f0f07878534754cda083807f
  | 0, 3 => 0xfffff000fffc7f80000000005f7f8000ffc0ffc0fffc7f80000000005070787800000fff00007fffffc0ffc0f0f00000fffff000a0807fffffc0ffc0f0f07fff
  | 0, 4 => 0xffc0ffc0f0f07800000000005f7fff80fffffb32fffc7f80ffffffffa080007ffffff000fffc0000c5c0cfc0cccc787800000b325f7c7f80003800325f7c7f80
  | 0, 5 => 0xffc0f000fcfc0000c5c0cfc0c0c07878c5c0cc3ccccc7ffffffff000fffc007f00000fff0003ff80ffc0ffc0f0f3f807003f003f0f0f8787ffffffffa0838007
  | 0, 6 => 0x3f003f0f0f8000c5c0cc3ccccc667e000704cd0003807fc5c0cfffcccc7fe6ffc0ffc0a0800000c5c0cc3cdcfc7e7e000000005f7c7f80000000005f7c7ff8
  | 0, 7 => 0xfffff000a0800000ffc0ffffa0800000fffffb32a0800000ffc0fffff0f07fffffffffffffffff80acb8afff5f7c7f80fffffffff0f07878003f003f5f7fffff
  | 0, 8 => 0xffc0f000a0800000ffffffffa0807fff00000fff00000000000000000f0ffffffffffffff0f00000c5c0cfffcccc7fff003f00000f0f8000ffffffffffff8000
  | 0, 9 => 0xfff8fff2a0800000ffffffffffffff87003f003f0f0c0780fffff03fffff878700000fff5f7fffffffffffc0f0f07878ffc0f000f0f07878ffffffc0ffff8000
  | 0, 10 => 0xc5c0cfffcccc6666ffc0ffc0f0f078000000000000007fffac80ab005f7c7f80fffffff2ffffff80fff8f000fffc0000fffffb32f0f07800acb8a0005f7c7f80
  | 0, 11 => 0xc5c0cc3dcccc6667000004cd5f7fffff003f0fff0f0fffff000000000003807fffc0f000ffffffff00000000507000000007000d0003807fffffffffa0800078
  | 0, 12 => 0xfffffb3ffffc7f80ffc0f4cdf0f0007f0000000000038007fff8fb32a0800000c5c0cffccccc7e7ec5c0ccfdcccc667f000004cd0003807ffffffff2fffc7f80
  | 0, 13 => 0x3f00000787003f04ff0f0f87fffff8fb32fffc7f80ffffffc0fffff878ffffffffaf8f8000003f000000000000ffc0fffff0f07878edf8efffdffc7f80
  | 0, 14 => 0xfffff000f0f00000ffc0fb00f0f07800ffc0fffff0f07ff8ffc0fffff0f00000fffffff2ffff8000fff8f000a0800000c5c0cc3cdcfc6666fffff000af8f8000
  | 0, 15 => 0xacbfafff5f7c7f80acbfa0005f7f8000fffff000fffff878acbfab3f5f7c7f80fffffffff0f07800ffc0fb00a0800000003f00000f0f8787fffff000ffffffff
  | 1, 0 => 0xffc0ffc0fffffffffff8fb32fffc7f80fffff000ffff807f0000000000038000000704cd5f7fffffffc0f000f0f00078fffffffffffff8780000000d0003807f
  | 1, 1 => 0x7ffff8ffffa0800000ffc0fffffcfc7ffffffffffffffc7ff8fffffffffffc7f80ffc0f000f0f00000acbfab3f00000000ffffffffaf8f8787
  | 1, 2 => 0x53475000a083807f0007000d5f7ffffffffff03fffff8000fa00f000ff707f80fffffff2f0f078780000003f00007ffffff8fffffffc7f80c5c0cfffcccc7e7e
  | 1, 3 => 0xacb8aff25f7c7f8000000fc000007878c5c0cfffcccc0000ffffffffa0800078000000000f0f8787ffc0ffc0a083807fac80a0005f7c7f80fffffff2a0800000
  | 1, 4 => 0x3f003f0f0fffff3a3f300033339999acb8afff00000000003f003f00000000c5c0cffccccc6666fffffb3fa080000000000fff0003ffffffffffffa083807f
  | 1, 5 => 0xfffffffffffc7fffffc0ffcdf0f0787f3a3f33c323038181acb8ab005f7c7f80c5c0cffecccc7ffec5c0ccfccccc667ec5c0cffcdcfc7e7e00000fff00007878
  | 1, 6 => 0x3f00320f0f8780acbfab3f5f7fff87003f003f0f0f87ff3a3f300333338181acb8afff5f7c7fff00000fff00007f80ffc0fb00f0f0787800000fff5f7c7f80
  | 1, 7 => 0xfffffb32ffffff80c5c0cc3fcccc6666ffffffffa0838000534054c0a083807facbfab325f7c7f80003f0fff5f7fffffffc0f000f0f07fff000000005f7ff878
  | 1, 8 => 0xffffffc0a0800000fff8f000fffc00000000000d5f7ffffffffffffff0f07fffffffffffeccc7fffc5c0cfff80800000003f003f5f7c7f8000380b325f7c7f80
  | 1, 9 => 0xffc0fb32f0f07f80ffc0ffffa0807fffc5c0cc3ccccc67e7fffff000a083807f003f003f0f0f8780c5c0cc3cdffc7ffe003f0fff0f0f8787003f0fff0f0f8000
  | 1, 10 => 0xffffffc0fffff800fffff000eccc0000c5c0ccfdcccc6666003f00005f7f8000fff8fff2fffc7ff8000000005f7ffff8000000005f7c7f80ffc0ffc0f0f0787f
  | 1, 11 => 0xffffffffaf8fffff003f0fff00000000ffc0fb00f0f07800c5c0cc3ccccc667f003f0b320f0fff80ffc0ffc0f0f3f87f0000000000000078ffffffffa0800007
  | 1, 12 => 0xfffffff2fffc7ff8ffffffffa0838000c5c0cc3ccccc7e7effc0ffcdf0f07878000004cd0000007f00000ff200007ff8003f003f0f0f87ffacb8ab3f5f7c7f80
  | 1, 13 => 0xfffffff2fffffff8acb8ab325f7ffffffff8fffffffc7fffffffffc0fffc7800acbfab3f5f7fffffacb8ab325f7fff80c5c0cc3fcccc7fff0007000d00038007
  | 1, 14 => 0xffc0ffc0a0807878fffff000ffff8787ac80afc050707878ffc0f000ffff8000ffffffc0fffc7878fffffb32fffc7f80fffff03fa0800000000000000f0f8000
  | 1, 15 => 0xffffffc0fffffffffffff00dffff8007acbfab325f7fff80000004c000000078fffff03fffffffff0000000000007878edf8efffdffc7fff0000003f00000000
  | 2, 0 => 0xfff0f0fffffacb8afff5f7fffffffc0ffc0fffff878fffffb3fffffff87acb8a0005f7f8000ac80ab0050707878fff8fff2fffffffffffffffffffc0000
  | 2, 1 => 0xacb8ab325f7c7ff8fff8fff2fffc0000ffffffffffff8787fffffb32ffffffffacb8ab325f7c7fffffffffffa080787800000fc000000000acbfafff5f7fffff
  | 2, 2 => 0xfc050707878fffff03faf8f8787fffff000fffc0000acb8aff25f7c7ff8fffffffffffffff8ffc0ffffffffffff00070fff0003ffff0000003f0f0f8787
  | 2, 3 => 0xacb8ab3f5f7c7f870000000d00000007000004cd00000000000704cd0003807ffff8fff2fffc7f80000000000000078700070000000380000000003f5f7fffff
  | 2, 4 => 0xffffffffa08007870007000d00000000acb8ab325f7fff87
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0edfd7fffdfffff0f120280f0f10050f024fd57ff027fabc0c90028cccc8044f0edfd7ffad95550f0edfd7fffceffef0f1202800526aaafacb8ab320a285500
  | 0, 1 => 0xfd57f5d7d554ffff02a8ffff8054c0c9cc3ccccce666f0ed003ffad92d780f120297f0f107d3c0c9cc3fcccce7e700000000f5d7aaffffffffff0a285500
  | 0, 2 => 0xf0ed003ffad92d78ffffffff0a285500f0edfd680f0ef82cafbafff20a2855000f12ffc00526d287c0c90028fcdd80540f12ffc0f0f17878534754cdf5d7aaff
  | 0, 3 => 0xffff02a80a28000000000000f5d780540f12ffc00020500000000000f0d128780000fd5700007fab0f12ffc0f0f15050ffff02a80a282aab0f12ffc0f0f17afb
  | 0, 4 => 0xf12ffc00020500000000000f5d78054ffffabba0a285500ffffffff0a287fabffff02a80a280000c0c9fd68ccccf86c0000a91200005500a0a800320a080500
  | 0, 5 => 0xcfdb02a8fcfd80540000fd40c0c07868c0c9cc3ccccceeefffff02a80a282aab0000fd57f5d7d5540f12ffc00526d287f0ed003f0f0e8787ffffffff0f2ed787
  | 0, 6 => 0xf0ed003f0f0e8504c0c9cc3cfcddee7e5045544df5d7aaffc0c9fd7fccccf7660f12ffc000205000c0c9cc3cfcddee7e000000000000000000000000f0d12878
  | 0, 7 => 0xffff02a80a2800000f12ffd700205500ffffabba0a2855000f12ffd7f0f17ffbffffffffffffd554acb8ff770a285500fffffffffaf97d78f0ed003fffdfafff
  | 0, 8 => 0xf12028000200000ffffffff0a287fab0000fd5700005500000000000506aaaffffffffffaf95550c0c9fd7fccccffeff0ed00280f0e8004ffffffffffffd554
  | 0, 9 => 0xafbafff20a285500ffffffff0f2ed787f0ed003f0a080500ffff02bfffff87d70000fd57f5d7ffffffffffe8faf978780f120280f0f12878ffffffe8ffffd054
  | 0, 10 => 0xc0c9fd7fccccf7660f12ffc0f0f150500000000000002aab0c10ab0000205000fffffffaffffd554afba02a00a280000ffffabbafaf95550acb802200a280000
  | 0, 11 => 0xc0c9cc3dcccce6e700005445f5d7aafff0edfd7f0f0effaf00000000f5d7aaff0f120280f5f7aaff00000000f0d100505045000df5d7aafffffffffffaf97d78
  | 0, 12 => 0xffffabbf0a2855000f1256c5f0f12afb0000000005068287afbaabb20a285500c0c9fd7cccccfe6ec0c9dc7dcccceeef00005445f5d7aafffffffffa0a285500
  | 0, 13 => 0x1700000783f0ed547f0f0eafafafbaabb20a285500ffffffe8fffff87cffffffff0f2ed504f0ed00280a0800000f12ffd7f0f17d78ecf9ff7f0a285500
  | 0, 14 => 0xffff02a8faf900500f12ab80f0f150500f12ffd7f0f17d780f12ffd7f0f15550fffffffaffffd554afba02a00a280000c0c9cc3cfcdde676ffff02a80f2e8004
  | 0, 15 => 0xfcfdff7f0a285500fcfd02280f2e8004ffff02a8ffffa87cfcfdab3f0a285500fffffffffaf955500f12ab8000205000f0ed00280f0e8287ffff02a8ffffaaff
  | 1, 0 => 0xf12ffc0f5f7faffafbaabb2faf95550ffff02a8ffffaaff00000000f5d780545045544df5d7aaff0f120280f0f12878fffffffffffffd7c00000005f5d7aaff
  | 1, 1 => 0x2aabafbafff70a285500cfdbfffffcfdfffffffffffffaf97d78fffffffffaf955500f12028000200000fcfdab3f0a285500ffffffff0f2ed787
  | 1, 2 => 0x53470088f5d7aaff5045000df5d7aaffffff02bfffff8554f024fd57ffd37ffbfffffffafaf97d780000001700002fabafbafff70a285500c0c9fd7fccccff6e
  | 1, 3 => 0xacb8ff720a2855000000fd4000007828c0c9fd7fccccd544ffffffff0a287d2800000000050682870f12ffc0f5f7faff0c10020000200000fffffffa0a285500
  | 1, 4 => 0xf0ed003f0f0eafaf3f36028033330899acb8ff770a285500f0ed003f0a080500c0c9fd7cccccf666ffffabbf0a2855000000fd57f5d7ffffffffffff0f2effaf
  | 1, 5 => 0xffffffff0a287fab0f12ffc5f0f17afb3f3633c303221181acb8ab200a285000c0c9fd7eccccff6ec0c9dc7cccccee6ec0c9fd7cfcddfe7e0000fd5700007d28
  | 1, 6 => 0xf0ed003a0f0e8504fcfdab3f0f2ed787f0ed003fffdfafff3f36028333330191acb8ff770a287fab0000fd57000055000f12ab80f0f178780000fd5700005500
  | 1, 7 => 0xffffabbaffffd554c0c9cc3fcccce766ffffffffffffd554030254c0f5d7aafffcfdab3a0a285500f0edfd7fffdfffff0f120280f0f12afb00000000f5d7a87c
  | 1, 8 => 0xffffffe80a285000afba02a0faf9005000000005f5d7aafffffffffffaf97ffbffffffffceecffefc0c9fd7f08085500f0ed003f0a080500a0a8a9320a085500
  | 1, 9 => 0xf12ab92f0f155500f12ffd700207fabc0c9cc3ccccce6e7ffff02a8ffffaafff0ed003f0f0e8504c0c9cc3cfcddee7ef0edfd7f0f0ed787f0edfd7f0f0ed504
  | 1, 10 => 0xffffffe8ffffd054ffff02a8ceec8044c0c9dc7dcccce666f0ed0028ffdf8054afbafff2faf97d7800000000f5d7a87c00000000f0d100500f12ffc0f0f17afb
  | 1, 11 => 0xffffffff0f2effaff0edfd7f0a0855000f12ab8000205000c0c9cc3ccccceeeff0eda93a0f0ed5040f12ffc0f5f7faff00000000f0d12878ffffffff0a285783
  | 1, 12 => 0xfffffffafaf97d78ffffffff0f2ed504c0c9cc3cccccee6e0f12ffc5f0f178780000544500002aab0000fd5200007d28f0ed003f0f0eafafacb8ab370a285500
  | 1, 13 => 0xfffffffafffffd7cacb8ab32ffffffffafbafff7faf97ffbffffffe80a285000fcfdab3fffffffffacb8ab32ffffd554c0c9cc3fccccefef5045000d05068287
  | 1, 14 => 0xf12ffc000207828ffff02a8ffff82d70c10ff40002078280f120280f5f78054ffffffe8faf97878ffffabbafaf95550ffff02bf0a2805000000000005068004
  | 1, 15 => 0xffffffe8fffffaffffff02adffff82d7fcfdab3a0f2ed5040000544000002828ffff02bfffffafff0000000000002828ecf9ff7fceecffef0000001700000500
  | 2, 0 => 0xfd570506ffafacb8ff77ffffffff0f12ffc0f5f7f87cffffabbfffffd7d7acb80220ffff80540c10ab00f0f17878afbafff2fffffffffffffffffaf95550
  | 2, 1 => 0xacb8ab32faf97d78afbafff2faf95550ffffffffffffd7d7ffffabbaffffffffacb8ab320a287fabffffffff0a287d280000fd4000005000fcfdff7f0f2effaf
  | 2, 2 => 0xfd40f0d17878ffff02bf0f2e8787ffff02a8faf90050acb8ff720a287d28fffffffffffffd7c0f12ffd7f5f7ffff5045fd5f0506ffaf0000001705068787
  | 2, 3 => 0xacb8ab370a285783000000050000028300005445000000005045544d0506aaafafbafff2faf955500000000000000283504500080506800400000017f5d7afff
  | 2, 4 => 0xffffffff0a2857835045000d00000000acb8ab320f2ed787
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 291 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 291 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 291 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 291 then wireAt i else 0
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
  | 5 => 138
  | 6 => 1633
  | 7 => 2994
  | 8 => 682
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8a2f57d789e1b8d588adff9d876544fe8437190b809847747fb556d77cf816917b27e9fd7a0fe21d78c43dc173a7a47172bfdfdd7222b2796f00c6c86e95754b6c04288767b0df5a65069d346283c2c959a6ca0b580a706c56f0ad0f56eea2615439c4cc5181bc8f50c19ca7509cdaf64a1d87614947f48a4269c9b1398cfb3938d8a85535e362bd32dd1fbb31bfcdc92f85125b2f5842972e4f13bf2b49b1dd2ab880d829e0b0ce29d0a92f28e15ec928393cf2276f014d2765b5e726436c01248c7162215bcd621f3720e11e5686d91e563c5d1bc771ce1b3fa9911ab8b65118ec054f178fbf4d1744eeee12bac62510a292eb0e324f5d08a3e7b105f1d0de
  | 5, 1 => 0xee304d30ede991dfec6d740de7fb9f9fe78d361fe7498270e706394de6ffe900e5f6b257e599913edf4c3960dcfafcf7db06cf2bdabb8ed9d8a87b33d744b584d47651f9d45c58f1d2007e2bceecbc9fccff460bcc3f2623cb66d86fc97b9abfc66a9863c41394ddc3b8a28fc379f347c2cd29dabf8bfc22bf64bc4bbf552040be0f71bdbde7532dbb107624b7208ba1b642444db192cc35b03d2d62af3af75ca8f8b530a8c4e2e5a54e32aba25a5937a1c0f57da009fade9a70f33d99d3c5d996fce8d096363fcd94698ecb9416cfb293b53be793340954930cfe4d92b4c5e190de5ede8f694fcd8db9b34d8c29a00e8b35f09e8abbd2fb8aaf25e88a34d629
  | 5, 2 => 0xffb4a287ff664200f81e31abf6a57379f3833d4cf1d97c62f1d03e6bf0b89d84f09cafa9f0869f0b
  | 6, 0 => 0xb2c0ca20a8ebbc50a2d9da40a0bcdc009f7f52809f7aaac09cf589909a9f7610941f4c508ce8a4e08a115d80804953b07e8a2d707df8e7307a5779a072b874507297e6206d02fde069d978e069c1b3806712378064b4e8c060b6b2305ecc2ee05e4d6c005c3e84a05c22f870598a42c057edfab057af2fb055fc7bb0508e09405027edc04d61aa304c1c42b04ad92e104a26eb7048d739e045d08ad043a2c77042b603703b74c72037aeb6803770d53035a2eed0343d31302cb356c02a18c210282416a024f13e4020c886701eb3e5c01900c300175ecdc014033f6010af47000d4b60800bf18a700b2ba4500a4937b00774568003927cd00176597000fe289
  | 6, 1 => 0x15b2028b1589ebae1581e9ec15474153153d2275153a1ce2152f2c9914f661e314ac72601480b9c51475493214141cd913ccf09613954110138da23b138185401337fc6d1307243612f6d8ba12d244c512b7be2112b4ecaf12a88dbf1298b40c12804454121fcca81217d36611e4da5011bbe65411676ada1161e45f11066f1f104e9b02101ac3c8100478820feca8e60f7d2c910f6efff60f5cb52f0f256f9e0f16ae060edd72e10ecd27fc0eb0e9c60e698a880e324f5d0e2146200e1bf8f30e027c940de28db60d98447a0d14518f0cf5c5bc0ca469240ca127790c81371f0c6b63b10c1bdfc30c0c622b0bd88d5a0bba31370b91d2690b7097a60b40af2b
  | 6, 2 => 0x202745e31fcd65b81f8c0b721f6a30c31f6421e41f32b6a61f111fcd1eff7a931eff10a31edeee741ec280761e91f40f1e569be71e06cafd1dfc4fb01df611d51de8e6291dde27c81ddb17001d532a161d4a39ee1cd79ff41cbd6dcc1c9da3181c95bc781c9245831c65482b1c5f16311c5113411c00bff31be9e4911bc018b41b790a841b034aa51ae554351acafc521ab8b6511ab07c731aace10f1a755d051a119ee3197cb10619705f18192ae4a31923c09e191197e91888156b185d4834185ae160181bb264181746581813b1d017ed733d17d2e62917b9fb31178028051762f3741759675016f7b8c116e599ad161ca02116087d7b15e6266715c94181
  | 6, 3 => 0x293216bf291c236c288899a1284a6fc1282aca772822e688281db84327ea373d27c0bc9727bd21a22776779327532e8d272ba4ae26fe4f7126ca9fac26c5dee726b51975268152d32673ed662639657f261ec396259ec4d52598bffe253d333a252470272520705924e1345f24d752a124a1de8c246e0548242af2eb23d033d6239769202378d9e1232c0fb722f43aa022eefb2622e5c8e422e4e37422ced8f722c7877f22c20bbc22b82bf622b54239229e354a228932ab226708b8224886be222ea978220d80bc21e96bc121cb018321b0a6ea21983732217967992128dc8c2118b4d320f51a8220d921aa20c78a77206f370d205532ae2030889f202df1bc
  | 6, 4 => 0x3302fa8b32f62f4a328a02ae321abb0d32124cbd31b4941731678e56315aa6ed3156497631328b6e30fa978930f3082530bf7247306e101b306c08c0304644a53040cf6a3035103c3024775d2f32c0b02f0644c72ef8f6f92edf174f2e8ce0e52e82f86f2e5295f42e4d87e02e4241a52e0bf33a2e0b38002d94ff532d75aabe2d42f9ae2d02c8e62cdf62e42cbcd8902cb458b02ca7cc942c7c1e3d2c5c9cfa2c2ef66d2bedc5d12bb595f62b83a60f2b5e75092b5925ee2b4fd7bb2b3d0bb62b2cbe0a2ae5a17a2ad64e362ab3b9702aa5d5152a6ce7c02a6821eb2a4abc0b2a47a3d02a2eed552a1a11c129f89e5229d69b65298b61ac2986681529475b41
  | 6, 5 => 0x3dca78083d9aeb4d3d7b1e3a3d6089e83d45543c3d358b433ce0392f3cd207a03ccee62b3cbe07923cb0124c3c4f73af3c07c4dd3bb548263b9b20cb3b2567c83afda4373af0e5d03ac81be83a73d1d73a3a885b3a2c08f63a04857839fb5db83986a8b7396aa3ac395d93a33954854f39452d34387284e237ce508337c8003637c3ae9437aa5998378758c3371fff3137022e0b36f0090d36d9cc6e36d33ebf36b456ef368813c1365a4e3d3637795a3620038535cd0c5335a30eb6359f98313537f599351c8c7935067b7634bd92e334aec5c53483a5e43445ac78342d87ee33de3a773390e857337ec188337c96d1336e6a3633489dc63342e5c93342e2e6
  | 6, 6 => 0x486d6f884815f082480e699c47a70187476d8aaf4767bb9b472212fe471b510b4718705646e461eb46ce4337466769b3461efc02460c39eb4607fbeb45fcf91545f7fc1c459ab097453290c644fb9a6244f2f05d44c10ac244bec70d44bb019444b1e9d44491e08e4459c9ea444fe877444b5482444415f344277b8943ef795143cef3b3439b98c24335d2fb4324ad214318995042fff7cc42e0aa8742de58b442bb7d6e42287ea74226a3c441be2506417a81cf414eb6414141b4f34131d7db40bf32db405e8071403a17f940126f093fa532a93f0181f93ede89a63ed9f6373ec522fb3e8d66683e74c7453e42ae0f3e326b5e3e21e81f3dd8fe073dd5f02b
  | 6, 7 => 0x5181bc8f515fcfc251534b105127ce3d50d240ff50d065e450b62e2a502e59364fd0d3bd4fcbc0144fc134884fb7725c4faaf3484f6bbb214f4be36e4ee7389f4edcb80e4edb1f364ed0ed594ea93fc84e8e3c494e79fc8c4e480bfa4e3b60b84e2e57954df67c844dc98a5c4dc83d8e4da559464da289364d87e03b4d7afd744d6a8b9d4d3d4c124d1fc06a4ce5cff74cd23d254cd183b94cb638b94c9ca0254c55f1934c52462c4c25c0914c14ab2d4c05db054bea62a54bad4c724b6fed684b4d31944b10dbc94acaf4324a7d94604a3250ea4a1f4e804a01841349fe440d49e161e44969575e4961ba4a494c484d491c785648dd8a704876f22248766c38
  | 6, 8 => 0x5bd9682a5b97fd0e5b573ff65b2016c85b1d88185a785beb5a36e39a5a08b83759c60ea15986e798594a43c8594230d4590dc33c58eb60b458ca450758bcfd2358b50659589f4b4a58814a3c5866b3ea584d05f357c70ba957b13cb5577e91ad576071865758eac5574403bc5738c89656b9e8145697767c566c09775634f1225621bb68560e102d55e66d8155e052df55d4cde055b9779355aa8f1755665ad955207afc5517b8c054c40c2c54bf224d54bb764b547043fa54703f9a5429733e53d84dea5393f79a535c08d1534f36ba5303421052d773b552c8b42b52ab082f525dd70a524bc155523c9fff51ee1b5d51e4e35d51e268c751d6da3851a0ff09
  | 6, 9 => 0x65f8424565d4e7de65d224f065ccb5b065a76f75656c212e653d59ad651862cc64daa81564d5f85f64815a1c645f1909645a30026455d30e644c16fc644b9654641d25ff63ec0c7563d54b8163b8bffd634870ae630abf9b6283c2c9627668846245ae36620611f461ce90f0619b4dce6188d2646175c9e8616aaa2160c07f85602bcfc9601b2cae5ff551635fe529aa5fc8d57a5f7339c15f72ef455f49797c5f1cb7325efa66935ef79c135e4e8eac5e177c725e14491f5e0434e65dff2b7d5df0e0af5de6d6895dbfe52b5dab634b5d980fdd5d6812a35d4207865ce913375ce8c8bb5cd46c765cba7abb5caa9c9f5c4a16565c0b92da5c00bd555bfdc2d5
  | 6, 10 => 0x6f782d2e6f2dc9df6f12e23c6f0d44416ef5db166e721f056e6b8a2d6e67ef386e639b8d6de0cc246dd672446d9761146d7884786d19c2486cb87b6b6cb6e1636cb6c03d6cabe85f6c643efc6c617d276c60ec686c223d206c0428876bd26d996bcf3dbd6ba26c6a6b80cd876b7573b36b4cac226ab3eb2d6a9fe40e6a66d3f36a3445e869ae3deb6990967a69904ec9698fb10a696cd9526962f98c69461e1a693c5b7b6930cedc69134e4268ea44c068a0fee8688268cf685a23b26859eedb6857d683683c1605683b08dd682b3af167d3aa2267a812d0677ea6c86766674167601ee96745f66367353d3b6708df0e66b7bb966613ae2466089fed660178c3
  | 6, 11 => 0x77efbb2077ead8bc77dd590477a5651f7795a4537714822c770015a576eb9d007662f4dd765d414a764d3db575e6fda075e60b9275d6e6f375d6447875ca25c6758733ef75548898753420ec752cf13774f8557674e76ffc74c2d1757484140c747f652874780ebf7475ef1b746c0d08740f224873f2e4d673bf5a697386cf36737f4875735f2646734b4dae733fab26731863f272e87a6872d6a9c272ac4dde728d13b27260638c725b4ed271d061e071c7c5077197496c7169f5dd7157edc17117b55670e72fe470e57ffd70dec19470bde77a70b5a2f9708108ee7080be07703b57fd7023886470000daf6ff228d76fd531076fbf7cfc6fa458616f805279
  | 6, 12 => 0x814171c6810d7be981072b9c80fc560f80d2a4968068cc44801b2c6180126a25800afd1a800861398003b4907ffe4cb27ff1157a7f98eaa37f56aa367f5292427f2cd48f7f1d52787edee3e07eadcddc7e96dbc97e907afb7e8cc0ce7dffcae67dcaccc77d942cca7d8a11e37d1e9bd27d04a2ca7ce133757cd013bd7cc5ff537cbb406b7c661e2a7c5d6e967c2cfebf7c11c9137bb0a6f57b62a7bf7b59935b7b3832d67b1be8867af8d2d87a6795a27a409cc67a26e98c7a0123c579f36b5c79edb35f79e9aa4579bbbdbb79a4c7f07979e82d78d54d2578d0fa4f78c7d28f78c630c97889a8af7871ec16786fae3a785e10f878371883782522687804424c
  | 6, 13 => 0x8d5ab1208d5005f68d238c5c8d11408e8d0e1f198cfd40808ceac1a68c95ff338c9416d98c83f89b8b8201fe8b7e11088b711afa8b6914fc8b65cf2a8afab60d8ab6d77c8a8de1a78a7a9a9d8a79c1498a4163738a277be48a19a66b89e23e3f89a574fe88bcbace88bca2fb88add6bb88044e6187fec09b87e8ed2d87996c228799693f871f3f948712f3538674b6a9866db4e0865f8845859ab80e8589573c857534288546f04384fccbd18484be03844c13ca841f91cf83cdf87483c9222d83aed6358387d6b483867c998379b3c18368d5288364f7698363d8b283230116830519368293ec13828992c2823172d8822df5ab8227d67381ba68ab81aacd8b
  | 6, 14 => 0x969a49ea965fcdcc963e5cd896053d6d95cf76c395ab193295540d5e95199cb69515bde694ee303f94cad5a894bb6e7094b1cd8f94b0065f94a14a1a946f1f6a945026dc94425858943118e1940a8dd694050b5b93e7f78093d3912f93c1f6b2939cb0e1936d6a47934f9e80933cb47192a9604392a4c2c19284f318926af46d921abafe920a199591e984e891b5979e917110c99165e554914d950290ca1c1690c8fb6c90ba903490acb6159070b4e69051a7f7903ca7bb90357ff88fc745ec8fae83268fa832d98f8b6c358f3727828eec18848eb371628e8da95f8e7462368e6a85208e1858458e1691d28d8f1b4a8d8a7fe88d7e4b718d720bdc8d6c805e
  | 6, 15 => 0xa11f75a4a0c67b84a0774429a0569edb9ff9137a9fee9c3f9fae34649f4dbd529f470fa29f2c17d29f18498f9f040f1b9e7b9a469e626cf09e302ffc9e3025619e28f95e9dd82ebf9d940e6d9d7c85009d343a849d3192fd9d0a8bef9cdf225b9cdd57e49cd5799c9c99bcdc9c963e4f9c2b87259bfdb3f49becc0899bca97099baf26569ba4cf5f9b5e8d979acb03cc9ab31e7e9aa9a1fc9a16e3b39a06d66799d3c5d999bf614699bc9366996d849c9944f982992ee8e498fe7bb198d0b39298b62b10986a0d9098541a2998535c6f98266405981dc95e981018bf97dc9fad97a7848897a130069768a174975e9086974a14db96cbb50696a5559e96a2432c
  | 6, 16 => 0xa9a2e6dda963aae3a9379e3ea9347cc9a932c3a9a92ce3d2a9245510a9239e30a8fc3611a8c03f46a877c649a85cec60a85631f8a83991f9a831f93ba80e8bd9a7dfc319a7b6b997a7ae863ba7ac7fe9a7468086a73e56e3a705aa9da6ea8eb1a6c76b42a6b922e4a6b11ffca6a01ef9a66c2cc1a63adfd7a6331d6ea62567ffa5fbde1da5f44712a5e9c805a5e75ea4a5e717a5a580dc5fa564b6c5a563ffd6a5564fb6a54e32aba5447d6fa5363430a510efb4a4db129fa49246d5a45cb37ea452c69fa450fcbda4333b0ba4200ac3a409ce84a3ed7c7fa3593c72a2da013da2a8906ba2825c71a2043e66a203f3eaa1fedc4fa1ca3707a1c0f57da1232981
  | 6, 17 => 0xb57d0e0db50e6923b4dc88c0b4c345eeb4bff8edb48acf42b421d081b3cc2466b391206cb34bd9ffb31b662bb30c4abdb2fdbabbb2a00218b249ad13b23f27e3b22b9b1db21b44f6b217c285b1e80dadb1bcdb6ab19701e9b16bea9eb1089a81b06e2521b042ee6bb03b1c5fb0380c7ab0246298afb22833aefa204daeeffd3bae9a1ab7ae6eb40dae146348ae1134d7adc278adadb3aca4ad976e79ad2801a9ad165c6facd99b96acad40fbaca7dc58ac9d9f9eac7cf286ac7805a7ac43331bac3ff643ac3f7c6eac3dbbbdabfd272aabae1b32ab48556bab42051eab136d74aada7934aaa9d587aa6ee141aa484eb3aa10baaea9f1238ea9dbad5ca9d70228
  | 6, 18 => 0xbdf97603bde7532dbdab386ebda04384bd5cefd2bd57f202bcf5f92bbce75020bccc3fbdbcaf6157bca7c162bc90d928bc81b489bc74f35cbc462518bc356999bc3156b2bc09cf47bbdc09edbb8ff885bb886e84bb2a32bebaf4578fbae78f97baced287ba815170ba552b1eba4f82d7ba265b4aba1decfaba04a7adb9cee9f8b9c03454b9ba6c1db9a2e2b0b9968a82b9911a4ab97b8071b9653685b94adcc4b8fea862b8b08c75b8a0b45ab84f911cb84c6fa7b83d6dbbb82e77bcb81845b4b8086eaab7d58406b7c55c4db78c38dcb6f5e1bcb6da9936b6d0b723b6ce55fab672189ab66d692fb6125a89b5df5e20b5cd5659b5b811d7b5928bc9b58b95ee
  | 6, 19 => 0xc8bef437c8b5adafc86653f3c8613b91c83d07f3c82a11aac81e0f46c7df6abac79faf9fc764b291c730334fc6ed76e4c63c6bbdc6387e7fc617813ec5e138c1c56c2a25c55eeb60c55164d4c550f479c5378e64c52293c1c4c73bebc4b29c91c4af77e0c4aa987cc45b13ecc44d7d6dc434df79c3f47b9ec3af7060c3a6c108c3802ca5c3769d6cc361002ac35d856cc33ca347c32b8212c3248b03c2e54517c2e41744c2d474bfc2316c40c230f233c21025b5c206fdf5c1f2a3d0c1afaff3c17643e9c1619ff1c134c0ddc127566fc0d1ea33c072ccddc03ce206c0380926bfe126b6bf552040bf4cb8c4bf0cd019bed77518becf3211beb73b7dbe93b3fe
  | 6, 20 => 0xd293c6dfd278f308d247c845d239df1ed227cfcad22793d5d1ed0221d1bc9bfdd18e0737d1281893d1256833d0bb69acd0b12cf2d0a80532d0a71628d0654d0ad03d85a0d0174b26cfcd4568cf95b025cf573c39cf54d149cf4dc186cf1e1cceced9e374ced66635cea1c504ce93bac3ce479dadce2de940ce2950e5ce14b3c4cdd66c68cdd4b2a2cdb88d5bcd9eeedacd34bb3bcd0c1883ccff460bcc9ca784cc4c3fabcc4ac048cc2001becc0a1f19cbf00133cbd885e3cbb7367dcb9ee861cb60cc49cb518911cb4f6cfbcae9f8f1ca8eb06fca4e76d5ca32a44aca286902c9e681e5c94e5f59c93d7818c91c2e00c90fa1e4c8d25efbc8c76287c8c43260
  | 6, 21 => 0xdc848df4dc7bdfd7dc58e057dc514506dc496d0adc1a005fdc07d8eadbfe07d4dbe3ee27dbe06c38dbd1db6bdb62b326db522fedda6cc448da085788d9f9bb9ad9e25243d9b96564d9976277d98b002ed97616d3d91c56dbd8ca3eecd8abe9c2d88bd61dd82143b1d8008c70d7de7f55d7ccd4c5d77e46d1d75783abd756f1a6d6f75d98d6bf1683d699dc86d67ca56fd62b055dd5f63745d5f547a8d5d52a99d5b444eed58a84d7d58641b3d56b12b7d538a4aed51552b6d4f9cd1cd4d1eecfd4c8cc39d4a84062d49beb9ad43a869fd4328fd5d40d3162d3f602e2d3f1fbb6d3b8ecafd3a80e16d37e4266d358d1d1d32ec631d2ffdc7fd2fc1b29d2e29738
  | 6, 22 => 0xe66ddc02e65901fae657fb50e6527f1ce5f88ae8e5f8406ce5be3c6de5a8788de55c127ce5532ee9e53e0a85e53ae3c3e50d3a86e47631d6e46acf46e4506f5ae412ca1de3a5b8cee3841fbfe37a1297e349479fe3410be5e3259c4ce31d7194e2ae4dbde29b073fe298a70ae2970a1fe2874929e27c8a44e259f3ece2354512e228a5abe2091489e1f9d90ee1d241a2e1c47e0ae1a8b5d0e1a67614e19287d5e180f22ee15dec14e08e095ee0803959e037186ddfc91fd0df7b8128df77fc92df4468d3df3a5626df299cfedefad26fde6f2f17de2d5ba5de096950ddce5438ddccba4cddc947a1dd7aeab1dd0a9b62dd03c0c0dcba9e37dcb9649cdcaa29bc
  | 6, 23 => 0xf1ada913f13af1eff1214e0bf11eee7ff1027c05f0f5e4fdf06be8eef0664bd9f0338f12f0237fe7eff26df1efdf4a5fefce6bc6efb9adbeef2fb351ef2293dfef1b8df0ef07b9f6ee95ed6eee8526b8ee735a03ee3754acee12c54dede57010ed4b12c7ed48f9eaed23756ced2150faece0d81fecdb2a90ecce62e2ecb73138ecadb175ec63e350ebe74499ebb80b69eb7d972beb7b2ef9eb447a7eeb1ce714eade08a1ea98a297ea84f564ea72c6d3ea68e89cea4fae95ea4f2c34e9bc24cae95e55a0e950ebdbe94977e1e92f1ad4e8c30534e8aa02bce89ac2d7e83f7c1ae83449b9e7e611f0e7da4d8de7772d12e745b786e739368fe711460ae6d01ed1
  | 6, 24 => 0xfbd5723ffbb3c4f7fb7bd62efb6e9ef6fb6e1384fb6ac683fb62f215fb56edebfa93aa98fa5c6d5cf9f6a795f9f4b1e8f9e21fcbf9c0cc66f9a2e3d1f969e680f9638dfef94acfaef927e8fcf91e9a0cf914bcf6f901dbacf8fb8b5ff8a4c5c6f86e0c57f831d41cf82f28a1f827f0b7f806c9e8f7edbf29f7daf812f7a692e6f797e079f746c385f72e3071f6faec93f6e2da10f6a57379f6a528fdf672565cf601e9e7f5ec6c61f5cfded5f5c9e9fef5c25693f59acad1f524d273f51be997f4c47380f4bb5516f4b4db43f4503c72f44772abf3f999fff3ae0ca7f38fbac5f36d449cf2fa5cf0f2aa959bf278a5a6f2432cd8f240b6ddf2345bedf1b5b42d
  | 6, 25 => 0xffff6df9fff8ae24ffbff5bcffb4a287ffa06567ff9e5f0aff96ec3aff4b81f0ff0c6b7dfefa5eb2fef73d3dfee319e4fead8386fe9258a1fe80519cfe6c20c9fe69166cfe3233b5fe30dc64fe071c3efdd944f0fdaefc54fd48a74dfd3b5006fd1c2617fcf76e6ffce0877cfc8b0565fc7823effc48bce7fc27dba3fbed5420fbea0127
  | 7, 0 => 0x687481d0674bcee06598cce063e652d0620bd3c060b6b2305f6b71805ce736f05a8bf0c056404970560aa72055e89bc055b94ea05406a460533fba6052deb9e05079cff04fa6d9d04a90eb504943b9c049176ec048f47bb0474ad56042d203803f53a5403f28e3f03e863b503e0152903df157e03ddc97903ddb4b703dc30aa03d42f3f03b5808703afd08103702a86035dd96e0336944e0311c44902e65fec02e42d5302c70ddb02afeddd0265ec620262b71c025a493c02255c3402253f14021f224601cbcf5301c0e86001b60d1501b3c5c50174cbc401728ee00167dd25012d94cb00ef50060097d0320073b6e00048bc1c00161144001528ba0001349e
  | 7, 1 => 0xb5d6d290b54099e0b4723af0b414e1e0b2d79c10b2c0ca20af1588d0ae68dfb0a9cd3050a82b9610a6f4d0e0a5667000a5222730a4a18090a49c2db0a28d6d90a200d4a0a1c88f40a0f27a80a0eaa390a01adfb09ebf6d809d41c9d09baeccb09a425d009a19942099e74ce099a7b44097df190097b206e09691cef0968c95e09390eb80931d2630926a20f090ca4c60904fa1408e66cda08d21a8508c04d1d08a89c3908a584ed08a115d80895d519088ec9d5087d4564086df8bb081475360812e9d207cb813407c6446507a1618d07850d320766c93f075c8dc2074e33b2073f35800735b008073325e0071ebcc606d1977a06d133fa06a947f106992a88
  | 7, 2 => 0x101cf3100fee403c0feca8e60fe46f820fdb63180fb89c5c0f9f8c4e0f998de60f8e768b0f66eb650f5e8c8c0f52f7e70f511aab0f4449ac0f3c26be0f38d76f0f2e5edc0f0dc3320efcde790ef109ec0eacf7b40ea73b9b0e68f5ce0e61175a0e5b61820e5a0b6a0e5684bd0e43a0310dde4b6f0dd2cc140dc576640daeef0b0d98447a0d868b110d6a41550d6773300d4b6ee40d47c3920d2e0ffc0d20e65f0d16ec7b0cf96de80ceaf2070cd494d50cd3e9650cc6ddd90cbb9b490cb7cb8a0c9600b60c95bf850c9328990c7ef5830c7d955a0c3ee54d0c11c00d0befff770be15d200bb309740ba5a4d20b9ee2060b9e8c080b8a99d20b84e2580b66943c
  | 7, 3 => 0x164c0b3b1635ced615d9e63015c20c2115930133158342ca15598cad15303b8815284f5a14e6f9fa14e168cb14d5572214c1c47914ac7260149a4ea1146907d91425b19a1410a821140c94de13fda56313d58c1c13ac2e7a139e8f961345c7c5134446bd133bd6551326d68d130696cf1300569312f5bc5712f594ea12dc1a0212b6212112778f14125687c4123727b51229b72712238fbb121f887d1200824011eba8b811e2234011c9fc5911bbe6541182c6e9117ddf40115c5878115a3e571158bc8d113fcc38112c02fe112b6c9011066f1f1103be5910f31c5810c7913810987933108dfb0010873aff107e292e106dd3f910564b4b104d8af910391595
  | 7, 4 => 0x1bfbb1951bec3f701beaa91b1bb5a1481ba767941b9b06e31b97141f1b5aa7ce1b50f3c41b23c71b1b070ec61af080381ad9e7321ac4e12f1ac426e21a8db47d1a76b50e1a700ee01a528cec1a3f93451a370f6f1a28899f1a21454a1a181d6d1a0a201f1a09085a19f8581619ed676819d881f519d6e25419d6702619b45c24198dc9d6195e4838195708111923c09e191c880718b2b60518b26e2218828941186b8f5c18601674185ae160184a336e1840553e182c609a17e2fc4e17e2109e17ded06e17bee38a179785341769b970174f2376174bd3bc1740cf13170706f5170095b516ddbd6216c2830716a0d74d167ebc1d1664b132165fb78c164ee45c
  | 7, 5 => 0x21677a51213b8299211d5764211a35ef21125065210940e42102b3f420fb4f1320f9197320f0bca520d3d93220b14afe209a1c9e207d817220749a632051b98a204cfb9c1ffb45941ff874121fde30151fd17d591fcef5c61fce16b31fce055d1facd7a31f7674491f4c24721ef2cb461ed593121eceb30c1ea89fbe1e9cfbad1e8f47791e85d81f1e82e74f1e2f7dc81e282b9f1e25b6101e1146c01e0807f01e0058df1ddc6ac51dbff0491daf4a3a1da47ef71d817d661d7bfcf51d64beba1d2058981d1d84151d1a40901d0c61251d0a11ed1cbc6c011cac333e1ca347471c9476741c8783091c54452b1c4a395c1c3dc4361c3b866a1c27924e1bff47e4
  | 7, 6 => 0x2609b8e825fb5ca025c5d19325bbaabe25b9cf3c25a22300259918d025897d4e257d279f256ead0a25638a442543845225271dcb25258aa0252070592505b86f24e1345f24d0b13d24abe43724a1de8c2494566b245dbecd243f327524394782242a74e02424fbb623efb98523b7752d23aa133923949ba32389cf182372b9f223715109233bab09232c0fb722ebe21122e4e37422c3e59722b1c6a822b0f35f22a39c5a229b1a9e22991da7228611c72284b33322670883224a67ed22471aec223ec96b22393b82222383cc221d14c821ea349621e86b0521d8db4c21d3984321c06e8b21b0a6ea2198f11f2195a69b218ac484217bcd7d2176133c21701c68
  | 7, 7 => 0x2cfd4cb22cedeee82cd20c9d2cc241e62cbfb75d2cb458b02c93efd32c13df762c0d41422bf7c72b2bf2514b2bd7f9582bc2ebfb2bb595f62b85f8632b84ea3c2b55b7142b3e9fc02b351a482b3290202afbe5a92ada82fe2ad101ba2a701a772a62b2842a5f79ad2a4fa76f2a3c183b2a381b5c2a335b0a2a20277c29fa197129d7c18729d0a92f29c9501129b4905c29a81603297aee6f297400f82971cc94295f0df3295e95d32920d6ee2911161d28e8dcd028e13c0c28c3a7c328995f5328874da72841347c282ec36b282a545327f211d527f1371a27c0bc9727872db9272ba4ae26c330b526b85e48269b59752662215c264f3489263c20872613f6fd
  | 7, 8 => 0x338c9ad23385f826337d6d63337098c0336938d93344a17a3342e5c93342e2e6333fecef333e9b98333e8cec331102a832c4c0d932b42ae132ac8e81328aacd03274ee6931eb022d31a872a2318ce94e31889bd6318616dd3164ecd4313a811e313a24e4311656bb3107d3ae30fab30230fa978930f28d1230e8222930d3ff1530c0ac513092718e308a8d7e308719c2304cf6a4304178073040cf6a3037a380301c9a44301414052fbb3d2c2fb224de2f7f51062f20df522f125b902efe754c2ea42fd12ea15e5e2e8223a12e7adabf2e1f778a2dfd8d012df606402df05a092dd5e4112dba570b2dab107d2da979d22da924992d4ca52a2cfe434e2cfe05ad
  | 7, 9 => 0x38df448338c4dd7b38c12eb93899b8e13893beba388ed174387cf532387aa2db3872f2083834164a382d8f7737f131a537dbfef837c08b403799ffed37975ddb3775f50b376d9978371fff3136cb5b9036a0ff7836804b87367a385236727dff3655c513364e29083620a030361a875c3613c518360686e43604f6903600263635f5e97c35e7bfcb35cd0c5335c6fc2535ac22d8358f846f3582312935747c40353f3678353c60b23532e67c3509393735032899350161a034ea9d8534d1c21a34aeaf2434a5df69348ee9a3347e20e73465f32b3457b942341c5d5034170fd833f0a5f833e033d933c1281c33b8069c33addc96339bda723395cf3033901720
  | 7, 10 => 0x3dbe71853da1d6dd3d967a183d964f053d63b8493d5db2783d38ae153d32bac53d232ade3d1bf2473d084ce73ceaa2313cc8afe23cb7623b3c9e943e3c7ebbf73c7bdb083c771e663c73594c3c4b2c0a3c4ab1e33c214f233c1ed1c23c16fdc53c0b81023c061eeb3bfbc27a3bf553763bed95723bd23dc43b7bc3343b7313da3b6f5c593b4b9e023b22fa393aefec363aa944ff3aa0418d3a9deb413a936fb93a8927f03a8040e63a724be13a63f3383a6372fa3a54fe943a5372933a4153e539f7320a39f5dedb39f118af39c2e4c239a6440b39a03bd2398b1c6a397c9292397265ef395f96ae3928b26a3917e595390a721138f9f1d038f9c63438e99df9
  | 7, 11 => 0x42f9159c42ba78a342a47bcc429bb670429786a6426f3ddc424de896424b72b2423f8f0e4226eed84203092541be98b941b3c28541950aba4134187f412aaad74109dfad40fd5c8940fbfef940eb971d40e4609540d7b07740c6133740c06580409a68f4407e9ace40736f5d4058957e404979df403a600a403843f440111f5840026967400214f63fffd0063ff162513fea76db3fbcee743faa646c3f96f1e83f81ca303f73c4e33f67eff73f633f803f5076ed3f4bc00b3f0679063efda0883ee60e733ed7510f3e964f9a3e81c75e3e51fe3b3e4cdb073e4848ff3e435d163e2a98cc3e24e9a83e134cfe3e1092463e098a5f3e066e433dfd3a643dc1e68f
  | 7, 12 => 0x480c93c847f5093c47ef597b47ef23c547c09368479e8e80479405e3478d5981476d8aaf47594c1b473de1b2473a6d92473088694722435946e9f3ff46d9577146c1b2c846bfb4924697f60b46644e45465ec4094646e00c4646852c4624ced94616fc4845f94b6d45eb319d45d9ec3a45b5059c459ded534591ff1b458c1b084566e49145661be6454206b54527fb03451a90dd4516de6e4514c0b4450d58f64508ab2444bb019444b0b53e44a5fdcd44746823446803624458557d445383ff444fe8774430796e43f9671443f8662a43bdd24743b5b266439b98c2439a4236437f917b43734da54372b4e84338ecab43327a6c432b505b431a8d5c42fd4340
  | 7, 13 => 0x4da559464d7c1ea04d5415874d26bb934d121f5c4cfebf194cefaf374cd3f7294cc3be474cba35bc4ca9aba14ca53e9f4c7354544c50efaf4c36b62c4c2e2dab4c1a44844bff6d424bf1bf454b9db8d34b9779ef4b50da444b0afab94b0721694afcfe734aee95694adb20da4aacdde34aac883f4aac3dc34aa726284a8512674a7fa04d4a553b434a1f4e804a1b18154a058ddf4a00efde49f0e48f49c53bd349b8a9b249a6da6149952be449493c134935d271492a2f2d4926880b49214823491c78564904ab374902b95548ebab6c48d17bbd48b86baf48a98b8848976cda4896e618487fcac64869a69c4860daab485e935b485d290d4851f9d2484a6667
  | 7, 14 => 0x527be4be527727995271f78f524b30b6523c9fff52368d01522e339752212dd75213bc2552131f6c52084b2c51ff788351d54e5151d30ba651a88ed9519a6abd516ea89f516ca5ba512733bf510b37415102100150fcb6f250fc017750d50cd450b9f53e508168075073a02550628ac05054c9c250429db55013ea85500b5b434fd43a464f968dac4f7d90934f64ea9c4f616cbd4f5a6fd74f3b70314f3760584f26c42a4f1775264f14769a4f09552f4ee851ed4ee201a54edbdb8e4edb67474ed160d14ebdb7684eafe4014e7f95ac4e31041e4e2ff7f04e2f8c764e2926384e10be834e089b954e07c1be4df67c844decc7484dd367024dd1aac44da78043
  | 7, 15 => 0x5828d34f58039e4a57f89b7457b5072c579b25b85785626657378c3857106ce8570cca15570118e156f73cc156f5ae6e56ee1a7156b97eb056abf8c156a69e965679d04356713ef9565c5cc9565c13a256590b955638994e561314cb560e63b155fdc57d55e7a0d655d54b62558827b055784b9c5539a68b5536eee05530cfc155204f805514ebf355073dee550243ad54f0103654e78c6954cd266354c01691548cc5b55478803b54566bc6542a9fec53e0bb1053dc75bd53d8dd9253bbb74d5396906b5396465d5388ee415371f1ea5371ab6f535c08d15359b3fb532862f0530f7a3a530646c952efc1b552d27e1452bc8da352b1d9c252a6a93752996d67
  | 7, 16 => 0x5e1717b35e0044cb5df9f10c5dee6b6b5da62f275d2b433d5d209ce95d183ac75d0c7e285d068fe35ceb59e05cb2738c5c8e9f345c8b99535c8048ac5c746e3f5c3628805c2f34475bfdc2d55bfd26725be7e2d45bb494965b996a2d5b96d7675b86f3285b7fe7e45b68e28d5b60eb4b5b212d615af1f6ec5aedd26d5aed0b785aca5d735ac1f24f5a97e7f35a785beb5a69bac65a656b815a63a30b5a5f463859feeb5d59f313b859d9b65859cbb0bb59c6666559c2520959b0e45a59ac01f6599470e7597840fb5965dafd594a43c85916f36a59166efa58fc930758e7d52758deb7b458db78f258a549a958832e4158814a3c58612ef1585d731c58509790
  | 7, 17 => 0x62f506f262e22b8d62cc812762cc084362bc2e5c62b4f35b62adb27b6293f6f5628aabf562670b9e6264d461624b2c896241b5f7623567bb6229f57e62266e7c6205d88361f7222a61c7627361b0ce8d61778f296175c9e8616c4491615a13dd6158d64e6147a2cc60fd5a8260e5b79460d6c19560c8f9b360a8be5a60a3fb5560a07fc060a00d1a60834f8b607e89b76061a65e605c2bfe603fc11b603482b5601ec3da6013f4555ffbf6b95fe858c25fe54eea5fdec53c5fdd15045fdc10165fd16aad5fa624535f83829a5f66e6445f6459b65f48864b5f3c4a0f5f0fe0325f0d19ab5efbcf2c5ee0e9d25ee0352e5ed1d7c75e88f3ec5e656a0e5e1e97d0
  | 7, 18 => 0x67adb0e3679b211f67977d71677fbef1677efbbb67796d5c675290e667059b8f66f87fdc66eec37266c0728d66a3ea20668c0888667cc29c6678e449664adcf266488d5d6640f86d6625159d662141df65e93dc065d9faca65cd3811658f21ae6575a416655c4e5a6547a5d3653adcfb6539ae466529fe626510a68c64f1c4cb64d9a08b64b41c0864b3ca6064a6aa8e6499d3346487385b6472a5f8644c16fc64499c766430b85d642fab9e640d61ef63e43a6763e20f5463ccff8763c50e2663ae5c0963ab3a94639d7a816397fc7263965c28639144e46378590e637397806360cb42634e7c6463494b85632c3492632afeaa632a33a46311e73162fec6b9
  | 7, 19 => 0x6cee292f6ce729ed6cd4c4926cc879026cb455396ca57a336c8005816c649cd26c2278c76c11a4d06c0ecbaf6bf616126bc3de996ba38c316b9ca6a46b8c611d6b80cd876b3dc66a6afb3f026af2f3f26ae415186ad9b6196ad93c0c6ac5e7666ac0678d6ac0491a6abaccff6aaf47ce6aae48df6a981a826a6c21046a61a2966a5e2e496a55e1356a161b426a09e9ca69d0757469cd014369c9e54d6991695b69904ec96986998d69658e996962f98c69548d24693e0e7b693d9ecf6938ef306930df5d68fbc66e68cb043f68a3fc9b689eda76689777d868676da2684f1d1b68377a7468194838680e2c4467f84fa267e20fe067cd191167c5038567bd3c87
  | 7, 20 => 0x733ada7173372e187336ca98732cf77773241c62730b3a7572d0b2db72bf236c72bc21e472b32c5e72a6417172a62222727d88577260638c725f8323724c41d1722f6230722b99a17228d63e7224cbf97222b27971fe46de71ea52c271da6b0e719992447160043b715da11471541dde714d6851713cd90c7114f9d670fa750570e8ab9670e551cc70d9558c70c6591f7084376f701734246fec830e6fc727d96fc2e55f6f603d986f53468b6f508a4a6f2ca4796f1b4ff26f0d44416ee0c8586edf7c9c6ebfcb176eac48236e991aae6e98553f6e8e3d2d6e6dbd796e4bc5dd6e07b1dc6dd70a656dbdca856dad8e6a6d7ed28c6d652fc36d57c1b96d10cd44
  | 7, 21 => 0x78ba6f2e789d0a56788c2ff5786dfc59785e10f8785ddb12781ee0f3780ea2eb780e408477dfd53c77dd709677dbdffd77c666a7777d31567752fbbb77496a09773a9c7c76fe0e0e76eb9d0076e84fff76e2cb0276bcfd9d76bbf7e376a8147d76997283768bd090768bc93176883f0f7685a3e8767020b6766a83c476660ac2763e9c90762c901b75fee2c375a2edc77594ba697590c5d1758c38ad7571a8db7545d43b7544f15d753c1a057514a1db750e32d774fb6bb774f8aee274df0af47480d247747f6528747aa90c74730a657440f117743129e87419a07b73dbe43873b7125c73a910e4739ea513739c80e87395193073944620737df43c73609e99
  | 7, 22 => 0x7ec9c7b37ec15c8f7e9f37be7e9e811e7e7ba7e07e7211e27e5eb0787e2fbdcf7e2638577e23ae2f7e151cff7dffcae67debcb257de629e77de5e2f37dded1907dc21fc97da917f67d8a11e37d6e9ad67d315dcf7d11458b7cf70da37cafc4267c86e3807c85f1297c83cce07c8289ae7c2e85b57c1ebfe47c1e32fa7c11f4fd7c0522ec7bde17317bd8a2127bcc82037bab75987ba9e04a7b7c8fb07b594b057b557b467b36f6787b2ee3df7b1858667b0dfe0b7ae3729c7ac3e1087abd3eca7a9eb29b7a6bf5b27a64e5d67a5ac6337a5716df7a0fe21d79ef6f1079e9692e79c53e6079abc87179837ee179618ac579533f6b79504f0b78c6869578c630c9
  | 7, 23 => 0x843e65c484366cf7841ff6a4841e33b984135e95840774ca83facee083f6625883dd885b83c51d2483c05fee83b377ea83b31a7d8392ebcb8369a809836650848363c3f6833c7e9483365d70830ea44383079e2782dd11be82ca47d082b0af5c829ec21482973b5382771924825513cd824705c4823fac50823c15fd820ee78981e1f67981dbb5a881975c2381957b35817c43b3817341b081715083816cbadd81573a698154339b8147aab08128f3f3811313888110959980fd971480de33ee80ab751a809be645806c43f7804b096880231ba07ffd72db7ff196777fb0d56c7f67605c7f4b0fa57f4a638f7f348d087f295a5c7f1dbf9e7f04fd857eeda02d
  | 7, 24 => 0x88b334a088b016fd8891db0b888486d188734f388869664f886840238838fbc3883054878820d24187f446a887f2a10a87e8ed2d87e29fff87d8edb487d4a50f87c44cd387b820438782d64e875f374e875065c1874f8de98748d7518748b5c58746a1cb87299de48726336287156b28870d7b5f870c485c86d5a57e86bb989c86aa9d9c86a924ab86610792865fd91e865f7def86519f6a864f43ae86412037863c78f2862df0da862c97c685f68da185dd836685cf5b4385c3ded685b668d685b2a22d85a3bc0f8589573c857aead4857534288574e55285748fba852cd7cd851f22be850a90ef84f3169584f2d5e084d2c175849fea00845b963e844c13ca
  | 7, 25 => 0x8e6302838e5910f58e4b49138e3d634f8e3c73528dfdaa738dee36a18dbecb828db72a9c8da850658d9ebf6c8d915f9c8d8425078d6fa4d48d6a82288d6263cc8d40c5ac8d13191f8d0f09468d0a84aa8cffb33c8cfc787e8cfb942e8cbb13f68c83f89b8c6c29718c3afb688bfbe3e68bf9d5ff8bd6858c8bd2c8998bb24cc88ba351498b90331e8b8ad6f08b793b1c8b6410178b50cb638b42348b8b3227778b27eabd8b24d41d8b0074e58af1b6418adf88748aa2abe88a7e6d328a7a9a9d8a7a67f58a304b448a2ac2838a03962689dea0d689dd48028983c006896faf758952d794894e9e1a893198eb892e1cd38928487389274b778922029f88c3bb4f
  | 7, 26 => 0x9324648c92fb6e8992ddd80692dc81ee92ce46f592be588f929e6f7792646ea39260211f923619c0922628d291f7971591ecb7d991e1923691d764ad91b813ea91b41eab918991cd917a50eb916b4f0d913fc9519129830d91109a5190faa86e90dc6e3a90acb615909b80009094369190861ac19081c840907998f8906c05739063d3a4904ed087904a09fe9033b524901448ed900e35ef900dc21a900d10569007e3a18ff96af68fee015f8fe691558fd721718faa2cc78f8b65ae8f69047f8f4ddcde8f4a7a128f46575b8f46518d8f42b40b8f2a5d038ed8dd848ed3aa658ed298248ecc9f218ec7b0ec8ec351418eb6e2ca8e97da3e8e6a85208e64b586
  | 7, 27 => 0x980f33cf980954bf97f9c93397e859e297e3684197d1cea797a1d34d979e95799773f4429754ba51974fe9e99747c6fb9737905a97369858972d709196f5482696d0132196c5104b96b628d996a51654969c89219646efc496363fcd96305e109619386495feb81b95e9bd0295e2991095decefc95d69c0595c7433b95c3b1989599280d9576acbb9575e1929556175c9555fb4e9553881e954d6df6954a07bc951f6917950f352694ece44594c496b294afb6c894a14a1a949a1183949794de94945a0994603ffe9437159c9413414f940012bd93ecc45793d352ba93cfe379939314a6938b73e2935cf7b593593a8c934ff48a9340ec7093384e8a933784ad
  | 7, 28 => 0x9da9139b9d3e8f329d3df8079d1c0c8f9d14bd429d072a5f9cf729b79cee05e09ce503cd9cd3781a9cb659e29ca61f269ca607d99ca1e3d89c963e4f9c72a3fe9c6d66999c6395789c354e9e9c31e4e49c10ac119c0945a09bea9eb89bd8f2ff9b9703f59b4776929b2a611f9b27740c9b19b0749b12370c9b0132a19aeb76b19ae7ba3f9ae041d49ac99b499ab8455a9a8d7d6a9a8523f29a850e289a7054c29a3b7aaf9a05b94e99e33bc899dc033199c997e499ba47d0999ca1e9995d02aa9953b233995097ba9937a33b990e95b298f5fe4c98d0b39298cbc9c098b61d5698a4197098a2066198999b3d987d3917985d5dc9985802a09836ef26981d3ae3
  | 7, 29 => 0xa3569a00a34a1e4ca339c2ffa333f748a322c4dca28a69a4a28636cea26fa34ca26ac316a241a4fda23614c8a226f57ba214873fa1c22db6a1987d1aa1607947a13bd84ba116a24ca114692aa101dc92a0cb89c9a0989e52a093d74aa0855b69a081f3eea05bb1f0a0573ceca04bf57ba04acc1ea02a990aa01eb416a01d9d3aa0195ee59ff231709fdbb51f9fcd5d299fb1a18e9fa3366c9f940a7d9f8a2bb69f8844ec9f7bf9f09f56ae149f4dbd529f4d72d69f487e6f9f1f4bba9f1aa0359eddfd0c9ec72d259eb1c3c19e8fb9389e7828ae9e56811f9e4ff7719e45f34e9e416f139e3bb3879e33d4ec9e0d47ce9e05ebda9dfb72369deb9d439dcb6440
  | 7, 30 => 0xa8ee3e95a8e171a6a8866956a86969aba8615918a85cec60a8255610a82101fba7f85bfda7e9d052a7e1d616a7dcea2da7d8aa78a7b134a0a794af6da76b4f4da74520ada73aa27aa7352dc1a73369e3a721479da71daad5a7153f15a7070867a6c90998a6bea662a6b0199ca6ae84b7a697cd48a69011bea6768364a64713e2a5f5aab7a5f1ecc4a5f0f126a5eb5803a5e8ce38a5c7071fa596fabaa54714f0a5438ba2a530e5c9a527ab10a4f8a110a4f18a74a4ef6b11a4d4300ea4c66c60a4b7b929a4b3720da4a016b1a499ace8a445b28da4333b0ba416e8cfa414243fa406231da403f25ca3edd501a3ecffaaa3dc3944a3c7f93da3b74bbea3731f65
  | 7, 31 => 0xaea31d38ae955f3bae8a883cae7c8ff5ae58c01fae40f7faae3592bcae0bcf42adf95653adf5efeaadc8bc7aadbb5be8ad88c7dcacf35af3ace27650acd6670dacbf819aacb78474ac9ff6a8ac695f0aac553eebac4834c0ac203c81ac0816faabfb59c2abd73915abd61055aba7945fab9c9261ab9667b8ab41b59fab3bca0bab0e0fa3aaf7e2b6aab955c8aaaa4cddaa82d705aa768075aa62d102aa61b361aa56082aaa240823aa229dbaaa018af7a9faaec3a9e94dbea9e87dcfa9df3880a9dbad5ca9cb115ca9c34916a9b33e49a99d16d0a99cd265a9925c3da9907e58a988d27da988c17ca98829aaa9801ee4a97728eca9744f92a9375109a91df0a2
  | 7, 32 => 0xb4bff8edb4b27f72b49b4dc0b4734b87b46b6fb3b4659c05b45d4cd6b448d8a7b418e17fb4122ae2b3ffe0c5b3fa7eaeb3f82c57b387e063b3686ebfb3562109b34d471eb34bd9ffb3411deeb33dffa7b313de72b2ed14c8b2de1dc1b2a00218b27d87b3b274a0a9b23ccd8fb23a39a9b20383f1b1f1e989b1ea3e9eb18896bbb186cf62b1838f47b17c750cb176d427b172ef94b170656cb16a3610b10ed706b0ecdc49b0dcbed4b086c2b3b075b182b03b1c5fb0316723b00c731faffbd78dafd5efccafd1c83baf7e5c2daf770d74af6a54ceaf5eac3aaf470c66af2bc6ccaf2022c0af196d51aeecfcb8aedbeef0aec62742aec114e0aeb8f7e5aeacd1bb
  | 7, 33 => 0xb9dd9279b9ca7d3ab9c6ad7bb9a82248b96cd53bb954389eb93a9098b9244151b9238bb6b9114bf3b906533fb8f70f67b8cf998fb8b4c543b8997bc3b893c449b88ec8b7b8803fbdb867cf20b84f911cb84d6c69b84c6fa7b83b910eb82ebfcdb80f380bb80decfdb802dc33b7e9c390b7d3b0e4b7d2bcfab7bef7dfb7901f62b78af143b75c209ab758a4ccb7542c07b7401fceb737b8cab72bfc32b711d461b6fad8c9b6e903efb6be395cb6969556b68ad78fb6877a37b66db2f5b66361b7b65f87ecb645a547b6358400b615226eb6125a89b60754e6b5e1844eb5ba85f3b5b811d7b5b77e2ab59ed08ab593394eb57d0e0db523cd87b5216170b4f6f692
  | 7, 34 => 0xc00b3d4dbfe3c775bfc70d9dbfc580dcbfad2d85bf8fc338bf8de386bf52f044bf1f539ebf1361a9beeea0dbbeb0c754be8dc4b3be8aa5ebbe3ae4efbe196fedbe00dfbdbde6a956bde2b23bbd8252a2bd801c7dbd5c6ceabd4f4c58bd481cb7bd1ab141bd16353ebcfe4169bcf80b4bbcf63dc2bcd75db1bccc3fbdbcc78880bcaf6157bc82876abc4e049dbc3b9256bc29cf19bc2067d6bc1d1430bc1ca523bbf2c6b6bbecc5edbbe6e79bbbc46b4fbb8ff885bb7d0bc4bb7a8e9ebb6714abbb588bb1bb40fde5bb151e4fbb0a6647baf14e5fbaae5a96ba9c60ffba958e8eba765521ba7019caba5a329cba4894cfba2fc850ba28c1d2b9f5dbe8b9e99deb
  | 7, 35 => 0xc627e8a7c60ecdbfc5f87b2fc5d82793c5d66989c5c7c6c5c5c197f6c5bbbdecc5b0e1c9c5945edcc55fe387c54d108ec5444e52c53b428bc520803fc50d9204c4f17c22c4ef64edc4cb891dc4c249fac4a909ccc4828b8bc45d83d5c45b15b3c4475fabc4454f72c43bc065c4229e02c3fef898c3f47b9ec3e5b604c3ddde01c3c8b97ac3c143e6c3b890c6c39b87c4c361002ac359c793c32e9a76c3248b03c2ff5a7cc2b9e8bcc2accf2dc2680f2cc1fd94bec1d9b175c1cbd369c19d6632c18d7171c18ac36bc182a07dc180557dc1522c87c1438dfbc11b76cfc10c1b3bc10adb92c105920dc0e46e0dc0df4715c0de16d9c088956fc05328aec02871de
  | 7, 36 => 0xcb9744ffcb957383cb7d4e04cb76685acb4ef921cb4bff35cb494990cb468070cb349801cb17a18fcad0f34bcaccfe0ccabe2c2bca91b59aca86cefdca809efaca6a6ab8ca243338ca04774ec9f3d846c9ad15f2c9a14cb2c99664fac9932e8cc98b555cc9231250c8fd7c87c8f98b0cc8f000d2c8e5df4ac8da031cc8d25efbc8c43260c8bad58ec8b61f0ac88cbe2fc88a3b0bc881e3e0c87c4895c85f9c7bc81b12f1c7fc6e05c7ec89c6c7b969a6c7a75a7cc7a0b93ec77a31fdc771f056c76f3b0ac76aca4fc7642874c75c52b8c758fffbc740ca57c72a8082c727fe7ec722c4afc6ed76e4c6af14d6c673f56fc64c00a3c6363909c6357f08c62bf880
  | 7, 37 => 0xd19abbccd1967357d18f4277d17225bbd16ca0bed14fce87d130e37ad1281893d1231a39d11c0b79d11415f4d10ff778d0f74ba9d0d31777d0c56c7cd0b92cb0d068c94ad062548ed03fff4cd03cabc9d000a979cffac402cfd8ea69cfb93b24cfa6994acf73c5f6cf645d57cf5ae493cf299caccef74cf6cef5943ccef2fa75cee27a34cedaf033ce9afe59ce846d20ce52f9a1ce470eaece43ae61ce2cf911ce281487ce07748ecdefb0f9cd8357a1cd7fc567cd76f6accd2585cccd0f71d7cd0bd528ccff460bcce560caccc52a17cc7a28d9cc6e61f3cc684041cc32a41fcc2a050dcc2123bacc1f5d50cc0a1f19cbf05c1dcbd0007ccbc9f054cba4b9dd
  | 7, 38 => 0xd6e77bcbd6c25242d6a4d1c7d6a04de8d69eb6ddd698cef5d65dfb8ed6576e93d654e205d63d492cd632e366d62d9ca3d5f879b1d5f4e3d1d5e6dcbdd5e58953d5b4489bd5890ea7d5652269d54dcbc9d52f741cd52b8dc9d4f194c2d4f171c4d4e3be7bd4dfb9a3d4da15bed4d74046d4cf5e84d4a6262ed475a5e5d459f4a4d43a869fd41a1202d40806fed3e5558fd3e45aa5d3cbe778d3ca8f6fd3c51035d39eec29d35e167ad35d4250d32ec631d2f50777d2d79b92d2c3a53fd2b65212d2b37aa2d28c47b6d281ea23d27ee53ed26c02f7d257e8b9d242f8e3d20eddadd1cfa1b3d1c7e360d1c1077fd1bae5c2d1bac628d1b27a9ed1aafba8d1a0f434
  | 7, 39 => 0xdc15be7adc0d573ddc018a2adbff3966dbebde8cdbb620e8dba452afdb9f9a57db8e6decdb7824f2db6dff49db655438db62b326db5a845edb3dab48db31ed0cdb24685edaf3b57ddaf078c1dad3c4a1dab95c9dda7ab10fda6a175ada50817dda4f6143da39d3d4da2fc246da1b2e99d9fa4268d9e0ee8ed9c9cccdd9acb6abd984ba31d959f241d9323e46d90aeeb5d8e17f45d8c69522d8c624d8d8c404ffd8c3bfbfd8bf1d00d8a4034ad88d0844d874624dd8665237d83420ded813239dd7f17e9ad7db0a89d7bbce97d7a22de9d799948dd791080fd7806269d77e46d1d74cb44dd7464d96d742b47ed73f0427d734ab98d72b4248d7154d41d7047ca4
  | 7, 40 => 0xe1d73f79e1c5cac5e1abb9bde193f711e1938d46e12ddecce12bd740e12293a7e102d44ae0ed0e61e09ea1a6e05ce993e05381dbe04d6edde034738ce020c203e01f1c9be00f3e87e00dbdb6e00d90b2e0043bb1e003a76adfd35c8adfc91fd0dfb96348df99d6a4df9852e6df954e93df8942cadf858a7bdf382235df30fc80df21d78fdf138139df10be02df0bc77bdf09d087df02dcfedeeb28eddee4c313debea4b7dea1b0b6de9bcb3fde9849e3de94f8cede8e6cdcde7a3adede5a7b7cde49630fde3f5106ddc337b2dd969b79dd6aec7fdd5c2e0fdd2f3cbedd2befbddd22f5f6dd0967ecdcf66048dcb05628dc9865f2dc8e32f7dc8da6cedc240b61
  | 7, 41 => 0xe7311744e72e0f81e6feac3ce6d3c175e6ca31f8e66b18fae6433526e6411299e62ad4fee626c786e5f2c308e5e1b3ece5b3c981e5b1cf64e59b1104e58e566ae58b88eee5888308e58377c9e54f234de54e6e14e542f83be529538ce5260c39e5181e65e50d3a86e50cd6afe504fe09e4ae5858e4a63fcce4966ad9e48f5f95e46f7636e437c9cfe42ad462e40bfd58e408c6afe405ac2be3d77857e3b83e5ce3b25197e3a24f90e396b285e38f2d78e3841fbfe37065c1e36ea3a8e3412cc1e31c1bb0e2ff53fee2dda865e2d452cfe2d1c9bae2c273b0e2a3a791e283c095e27552aee2435519e2405f3ae200ad7de1f74cd8e1f35799e1e80fc0e1e4d452
  | 7, 42 => 0xec88b23eec87d0bfec630979ec3903c7ec1ccd16ec19f343ebe30bfdebdbf8d8ebccf6faebaed3bfeb9a23a6eb9651bfeb94bda0eb9304d6eb650627eb65019beb63c747eb5bbcf8eb4c0913eb406b8feb396d2feb222eefeae7b25fead7a880eac36ef1eaafa4b9eaa78c21ea8fb388ea8f881aea698b8eea4107f8ea27b667ea181b8bea065b75e9dc4c2ce9d791d3e9d302b0e9942c9ce97494e8e94bd022e935373ae915f6bce8eb87c7e8e261d2e8dadb11e8cf8ba4e8cb3923e8bab8e2e881f5cbe869473ce85a7ff3e844a62de843e245e843adcfe83449b9e7f3217ae7f0ef27e7bd6f55e7b8a9d0e78f22d7e7751ba4e76c92fde7566ab9e75621b1
  | 7, 43 => 0xf100029ef0f86a31f0f73096f0ec9045f0c49457f0c2cbe2f0b6b375f0b66f51f0aa7ab3f0a4ef4bf09c0395f075def2f05897d3f047ce9cf0296f4df019cc81f0100574efedb01defcf3ea7efc95a94efc39ae4efaeb364ef8cabc4ef5e84a8ef2178e5ef015542eefa63afeeea3911eedcafc2eed57ac9eed4229deeb045c4eea542eeee8ca3acee803053ee5d7784ee461ac9ee42fa70ee36c9a5ee30b5daee201e3dee1ced85ee12c54dedf34286ede9b39eede84c89edd8d84eedbcd107eda3e43bed762c37ed6973f8ed454e83ed41d782ed365528ed26731fed19da12ecf958ccece2a26cecd30ed8ecce46d9ecc5cb2aecb91f5fecb24acbec962599
  | 7, 44 => 0xf6886c10f66671a5f6603360f654bea4f644b462f6302a14f6251557f60c94a5f5e595ebf5e05daef5c74da0f5b4f1e4f58eacb7f57a86fef576818df570f4d8f56533d5f51b75b9f505a54ef4fa9005f4ea1d6ff4e4b923f4b303e2f4a423e9f4a1f9dcf48d5e3bf47b4343f4782ca3f4738a10f452d6a1f3f82decf3ee0630f3eb797df3e04298f3b925a2f3767978f3733036f37311fdf37209e4f36d449cf3686238f3305146f30ebb49f2f30256f2df8832f2d187a3f2caac3cf2c6f385f2c5148df2afb1f4f2a9cdecf280ddebf27b317ef26d17fff238c863f21b1b9ef205c88bf1da7bf0f1ce1097f1602d61f15fa153f1479f2ef1411580f13c68bc
  | 7, 45 => 0xfc054af5fbf9ae36fbe655c0fbce9b1dfbabe82bfb7bd62efb62f4eefb535208fb50f6a5fb461b56fb3e6e67fb2abd33fb185e60fb16741ffae4e9d8facfb439fac7c221fabea793fab0dfb1fa9321d7fa5c6d5cfa546e3bfa338982fa2886acfa25ad8bfa146545f9f82676f9c5a654f9a137abf987b19bf978afbdf9721adff967a173f96651c2f9611aa0f9306dbef90e8f31f9042433f8e20f35f8d9e37ef880c6d4f874971ff87409edf86d377cf848f742f83c1c2af83832fff821a1bdf81404faf7f8234bf7daf812f783690ff7813a1af75e3aa7f75b3d8ef75095bbf73443f7f72e3071f6fb34a4f6f70947f6c4084ff6b5bc52f691f664f68e4a3d
  | 7, 46 => 0xffff0634fffea3a6fff40832ffe6c897ffbc9c1dffb86463ffb58b28ff9838c8ff86098aff4b81f0ff3d1588ff115a90ff040615fef73d3dfee65ea4fee14d72feca0541febad3befeb59004fea4321afe9bb05efe971ab2fe949126fe935de6fe8eb75afe7e7e7afe24198cfe1daa88fe19b549fdeaed64fdc99a8dfdaefc54fd9b6aecfd90ee05fd73f514fd676c26fd456c53fcf9cd2ffcf0eee5fcd1bd17fcb46725fc8c7284fc8bca0cfc8b0565fc79df8bfc7614e9fc73cc8dfc656da1fc28594efc20dd5a
  | 8, 0 => 0x1867ad141851019618097fbf18035660179ba5681741648716c885cc167ebc1d147387c8141f8fdd141724b913b478a2133606d912cd7365126f593f126ac74e11b6e00f111d5c6110eee49c10dfc44d10af5719109989db108cbea2108a8de80f970d4b0f1c517e0ecd7e060e9187990e1bf8f30de1f81f0db3a33c0d4c5b2b0d359d660d31a8270cd4669f0cd29d6b0cc838990c11c00d0bcc5a030b91d2690b8bbf6b0b54aaed0af1fed60ae68dfb0ac3db090a9f6c030a5133e109efeca509d69a7109c8d28f08cb2a350890a29b088c92c207f0d02407a3890607852a5a07540f0806940e5504e56c620402104d03e57276028b04db0226ae2700f26ece
  | 8, 1 => 0x2dbb214e2cf45da32c8c60822c8995d12b7a0cc62b5379482b3f852c2b384c952aa9504829e93d17293de1852900b4f728a5bcb427928aca268e2ccc2566d73a2563fe1924f1d90e24ba3ed622b82bf62238b79e2209c14921f40ce021d460ea21a9023c216e7aa22085ba6f2043f5dc1feb40ca1fbe639e1f96edc61f505e561f28e87e1eb180c41eaec2be1e08fcca1dbf2e791da0f8bb1d43fbd41d42c60e1d22f2e51cc1ea541c9e7def1c7f660e1c3bd1d81c1160c61c02e4e51b96e8611ad3e37a1acafc521a9cd5361a6beff41a3039c419f5b22a19b15e6819959b0d196926bf194eea6e19269d171917953718ed5c0818bc18ae18b98c20189246be
  | 8, 2 => 0x452bb7f644ea489043fdcee443cb0728436b49e542ed440f42a809fe417604ab414c6349412582f0409e34a4409e09bb400015073ff1a89f3fd89f2f3fd242ec3f643da43f1911403ede89a63eca17bc3eb72f933e0da1cd3d9f9c853d9cd9ed3d7b1e3a3d41059b3d0bb5b13d084ce73cc117773c5cd0913c05e1c63bcc4b8e3a9cdd1a3a4a87f93a1aa6c2392a12193889bf72376a4f6936aa157736209e1535e8537e35db239335d7bc18357365643567276734d1c21a33dbc03533ac494933833edf33513a6032c96d1e3265f79931c32ec331b30d7c315f0dca313507a630fa978930797d6f3069bd2d303d82692ff1212a2fdad6522ee5f83b2ea7d59d
  | 8, 3 => 0x60364b426013f4555fecffb25eec2d245ebd6c475e7cdd7a5e4f53365e471a635c5597f65c0fa18f5b919bb95b8b47325b8a9b545b7badac5b1760205ab5abb15a9a33625a910ab559428c4e567ab1f456713ef9563a363755b00d5b555e780a5514da2a53e9ff785390ad1952d41b9452b2351451d26b8151726d4d516466395111b38450acfd9850a840dd4fed6a864fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4ed13bb34def43ed4de98c734dcff4e94d2885244cae6cf64c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b43cfa04b36c4a04b0d46544a258bc549c137dd490e14d748be36e948a30f48479295b946f3f1d646d95771465f78f8
  | 8, 4 => 0x74e52aef74e1c74f749a204b745f98b1745985b3742c1b03740279ad73f742fa73f1936973eac0f873be14ec739f2b397391a15173793d247278be2071e3fb2171a29ed371801e4471631f67712a2db9706ffaba705b213270519bba70227bd6700149d46f653f376f36b6b86ef402f46ea16f056e3ca8b56d97aec66ce0bd3b6bf5ec266bf2d3266b58cb236af4746f6aeac5db6a866f276a314b076a0e5a8069904ec968b3dea467af13ba67360e8c6716b47367108e5265be9174655be55d65508c2c64ede015644d15206448c29f6438425e63ff7f4763d8096f63ce0236620d6f8d61be9c15619f6a45611f665760f5b64260c081b7608a602b604bbc7e
  | 8, 5 => 0x8c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a713de389941c668911bc2488c8f86088a3b6dc877f470c8646d6de861a5c81860042dd859d96c6857f3777851f22be84d0ab2d84a42b8b842625b584135e958402ce37836a9b7e83490ab082fc9636824f20f6824ebd7681f4635f81d7164a81a2fbbd816c4ed88124f5e7811ec7de81127705810644fc80b185228077f71980067e947fbb0c1d7f2d59fd7ed5e67c7e4497577e2a903d7dd7bdf57db0481d7d57e2b57b7c8fb07b4367897ab727867a98c0657a5bb7ea7a076bf279fc07f67937382478e4f5a277e2f71d779b444e76cf8eee76518918764d3db575b7bbb075a33707759045d8
  | 8, 6 => 0xa4c92733a48e9f99a451de4ea404d723a3d3d878a3bebdf8a3ac4ce7a304b735a240ba31a184c90da0bdc985a08341eba05927dd9ef0436e9e626cf09e34edaf9df24a1a9deb9d439de491ff9dc6e8679c4dfd449c26fc249c17a61a9bca85189b87d20b9b4c7f429b237b579a80d3c49a7af97c9a02cdee9839f57d97b3be8397a2ad889790a9e0977c745d97181da995ed985c95cb9afe958aec45956af0e495546bd0950b535294dbd1b494a14a1a9492ddb294213f909406f9df93080b4c928a0576923c767591e23aae91c994b7917f8e979150519690943691903af60b8ea1b5b78e5c135a8e349d828e3118c78dbf9f568d29a2818ca877188c83f89b
  | 8, 7 => 0xc088584ac026c9e4bf75efa6be769f18be2c3e52bbb7e986bb553d6fbaa031c9ba322c81b981579cb97ac3e0b940c30cb93bfb01b8db3bf4b8a0b45ab806c79fb800f691b7f96484b7f0e2c8b7794bf6b772dcf2b6f09d56b6c9277eb6b375dab5e0fc76b535655eb523cd87b3ef6d88b3c7f7b0b3b19fc6b399a266b19e29acb1914e94b0b06ff8afe37ca7af99e6ccaf8e44b8af7aafbbaf359018af0a244eae6ff2a8ae08364cacab5189ab75d046ab2fae5aa9ffad1da99d0106a96bd003a9536d8da91c00b9a8fdcabba8f48ae1a84f9619a831e22ca77550a7a64e8b36a643b4c5a61c3eeda5dd0329a5938a8ba54e664ba54e32aba5312b42a4ef5610
  | 8, 8 => 0xd7c1c93cd753c3f4d749a837d71460e3d7047ca4d69e5019d676da41d58f793dd53fdb85d5053b33d45c4130d4034cd6d3f99519d35f5289d304bc80d2b37aa2d278f308d271ba71d23eabb7d0ab1f49cff609b7ce63f497ce16f6e3cdef810bcdc8ba32cd52d7cdcccd458fcca5cfb7cb5da1a9cad7f953ca94fea2ca93785dca8c625dca58f0c3ca5896e9ca1e5d15c9ad816cc98e47ffc972257ac92fe007c9123a57c90dcec6c8bac5fac7fd48dcc7abb727c76b3ee8c74aa3c2c6dc9e7ac66c1ee5c6579413c629c73fc5547d17c52d073fc492f2f4c3d7ebcbc3753fb4c3101f35c2157f87c169a7a0c1522335c11b76cfc0edcc81c09467eac08ae272
  | 8, 9 => 0xf0715766f029aa86ef1c2e8feeb98278edfb11d3edacebaceda65fbaed71f1d3ed03ec8becf3ebfdece124ddecdb2a90ec85e6b5ec663512ec43e29bec01c0ebebe13684eb6b0ca8eb1c83beeacf38b1eace13c6eaa4dc92ea5d0618ea3d5493ea36d74aea15debbe95ac8b5e892c0b4e78c552be72b167be7125d9fe6fe5703e6c3db03e6a45857e6527f1ce5685c65e3a3bb46e337d007e2fd486de2760958e1c02f6ee183f5d5e0b0bd65e042b81de03fa7b4df1b03fddf0b1436de7c5035ddb2f137dd44ebefdce9ce0ddb9c4d56dae1e332dabcacbbda70651bda5e734eda067d68da025fd3d9f67adfd9e2caf7d99ad6ebd992242bd963f390d7fdd228
  | 8, 10 => 0xffb3f673ff89d50dff652815ff257e59fee73185fee14d72fdf7bd66fdf4a2a0fdbd35ccfd1304b1fcf0cb2cfcd4c3e5fc8e1f15fc4e4806fba0a51cfb7afc57fb1f7172fae4e9d8fabb6945fab21684f9ef9b5ef98cef47f93fa945f8ec2452f8037aa5f7af6be0f779aaaaf75ba0adf6b22f67f6b00b97f63e7977f542c7dcf4ed8e48f4b6683ef452118af42e45c1f3f2f90df36e4cfcf2084b3af1de1c4af179c596f0ef3257
  | 9, 0 => 0xf9554771f92dd199f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172ba47a138b749d50ab40748eeb158ad0fa4234630a0e187959437159c8302b3d677cbd18269904ec962a89ff75d017f514e31041e4df67c8444efaef6448b58423f5575473ef2c9303ba45360196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x62828620248018131504311003828a02c6220031518504c4400e032a62024801d9320163250058a6202c80a0047185304c44004eb2862024801d941016415000006201c091807518131012400c0a2a8a188800c406914105001ba8202c622000081a31012400623002a824801d831416311001bac2202622007050c058c44006283462024801d943016435007b28402c84a00c64c4050124000f1880a024801c1460c1311003b08682c86200760c9058c8401620a80a024801c165101311003b08682c86200b101a5050c400
  | 1 => 0xe0a3020988801d84241642100638a082c62200454c5450c44008098a0b1888001e310164050032aca18809200731153100640062034a0a08800dd410c40490003cc0a28622004741a504c4400e0a18620248000031002038c03b28602c86a0007518058c4400001880b18a601c0354c40490018a0102c6220070584404c44006232801024800c465041049003828c18a6220040518504c4400620348a182801d931016315003b20301c09200364c415012400ec20a0b2088014165101311002328c02c622004041a31012400
  | 2 => 0xea1880a024800dd410c400900032622280720070518504c4400000b00b188600c531002049003026ca08622004301431012400c098a86188800c435014049002280d22a6220065115410c4400629880a0248019540406039002028c0826220040518304c4400e62320b1888010145514311002080a1880920065594404c4400001880b21a6001e461413110032a0100c0720070055310124006e8b00b188800c54604131100000809880718006814310124008ca3062004801c1410163110018a8c182622007051831012400
  | 3 => 0x86024404006550c018c0000c2a1a6218000181410c430000000001882040042016424c0400c0a28629800000035012202000000101c40000404c9320c04006282c6218000118504c83016eb2a82188801193101610500238c098a622007058c404c4400623006a8248011c10416311000306202c82200404d9410c4400e0a08620248011c304163110003262228032000701a450c44008098a62024800c40481640500188ca1820920046014310124000c1880b21880115069143110030262a2862200464c4058c1400
  | 4 => 0xaa2a01c6000031504310c00002ca28071800001a3504130000228a418260200464c5310c0000c22828698000181521013010000086a18404004550c310c00000000c0910100000450c4202003006a824600000005503880800c0a1864180800550080e300000000000000000450d4104c0000030280918000000430c42020002a62024600000500e048c0400c620a821800000043006202003028401c602006110d038c00000101409180800004100e20200302820246000065041048c00006c80c09180000d531012300
  | 5 => 0x2086200460000000c4048808008c2826218000101314c4300003028a188600004350c008c04006202c80980001953100e30000302620246000032002048c0400000000000180141425083010000007024404003600a048c0400001aa09101000d810504300002028a1026020035414048c00000018807100000d9420c83010022a6200c6000065002048c00008081c0918000181430063000018a030246000000006038808008282c82180000c43500630000302a62026000000816310c000080a2860980800594500e301
  | 6 => 0x32a6200c60000404c8038c0400808a80718000000415042020022a8a1906020045144304c0000c0a1809180800c9058c830100302a2202600000510c048c04002a8140718080101058c830100202868246000035014048c0400caa08621800000045406202001b28200c6000000055048808000002c86900000144201230100202829886000063145404c0000c41aa0918080002018123000030286a026000046416104c000000000090810018453501300003086a82460000610c1048c00006a81c09180000d535006300
  | 7 => 0x6a00c4040032016324c04000002c629000000a05901301000002a02440400008d4018c00008aa2807180800004040e200003028a19060200460c1320c04000d2886098000059058c13010029aa62026020000016430808000301c09180001013101230000212840046020036441038c00006ca08621800018843402301000000301c4000043416430c00000001c09100000d500812300001900101c6020000000038408008aa2862180000143101230000034a0a18600003600a038c04006298809180000554340e300
  | 8 => 0x2326a0246000046041038c00000002c62101000552540e30100034a0a106020015014048c000000208031010011500806300002320b182600006540a038c040062a186218000185454c4300003188a8826000000000000008002aa02071800001a3101230000310608246020000104310808006c0aa0918000118204c83010018aa221a6000005006048c000000000860810010d058c43000020205024602000000002840c00c222a60980000c53100e300000000a81c40400460c1310c00008c18207180000004540e202
  | 9 => 0x2180b21a60200001040488080080a1a86180800004300e2020029aa620260000430c4008c0000c0a28609800005903812300002026402460200324c8048c0400c221a0918000014028123010030886804600004354c414c0000000aa07100001814200a301001b02a81c6000004816404c0000620a809180000d80180e30000282a221a6000036416314c0000c098a6218000181450c9301000328a01c6020036095038c0400000a807100000c14040e300002020b188600006050c048c0000000a80710100118104c4300
  | 10 => 0x32a0301c600005050d430c0000a2a88809800001a5050430000028070246000036016310c0000869880118000059058c53000021a6a00c60000434c1430c00004a99007180800c131012300001b20301c60000650c1048c00002c81c09180800d500806300002020302460000460c5310c00008c98a01180000194500e300001b28202460000314c1310c00008c82809180001883040e301000aa62024600000280e048c04008c82c60980801154500e300000006201c4040040504310c00002c82c869808018145081301
  | 11 => 0x2320302460000414c1410c00006a9a809180800c5450c1300003086081c6000016416434c00006202c6098000000314c4202001320702460200404d4018c000062988011800018145041300000348a0826000016494038c040062a2a62180000120590130100328608246020006941310c00002c9280918080185404c4300003288680c6000040509420c0400c00aa0918000000001041020018a0101c6000026416304c040080a9086980800d540412300000008a01c4000050514310c00004a92809180800d501812300
  | 12 => 0xb20b1826000043544304c0000caa1064180800004500e202003282081c60000600d5048c040080a8886980000c5450c43000012a0101c6020003816404c040000288869010011830406300003188280c600006210d038c04008aa286098000181420123010023262004600004350c320c040062a28209800008152101301001328a01c6020043148434c04008aa020318000185304063000028260a186000031501310c00008628860980000d950504300000040301c60000460d5104c00000ca2805180800c405904300
  | 13 => 0x21a861886000040544304c000082a08071800004151101300001880100c600004050d310c000060a98809800010d430063000018a8698860000460c4008c00008aa2803180000c44500e300001b02080c6000035501018c000062028091800000e05012300002028a98a6000041416310c0000ca18a031800010905908301002026080c60000320d4028c0400c0a9880980800c80501230100034a421a6020046041018c0000ca9880918000101430c43000012a4a01c60200314c4018c0000c2a1862180001943040a301
  | 14 => 0x31a8a9886000043416404c0000c0a08071800001a520c13010018a0100c6000040406038c0000ca2026218000185304c4300002080b20a6000063501038c00006c88209180000c40081230000004070246000006941430c04000a988031800001a5110d3000018aa098860000310d4048c0000ca18203180000c405841300002026281c6000045504310c00000702c809800001441012300000b20b1926020036416404c00008098262180001190588130100082620246000043406038c0000c0a18071800018853501301
  | 15 => 0x18a0a024600004350c008c00002a982071800001443412300001aa6a0826000065501314c0000a0a1a821800014141504300001b0208246000036006048c0000c0a1a861800010145041300002320b19060200404c1048c00008202c62180001182040e301001b22a01c6000025014048c04004aa02071808001a32012301002028a1826000000054048800008698a8618000188454c13010020a821886000051544434c00008c1820718080101454c430000302861886000065501018c0000011a8051808018c41412300
  | 16 => 0x1926400460200610d5018c00000d22840980800c153105300002026280c6000001816404c0000c012a09180800c50081230000230a29826000041504008c00006402c809808010d0590c30100292a42026020036016320c04008c9aa031800014135504300001320b1926020006915310c00000a21809180001413150c300002320a0246020035014048c00008298a8218000101310063000021a070246000006514018c00000d228609800019431012300003028a1826020040514310c0000808aa07180000553200e301
  | 17 => 0x28286a1860200354d4048c00008aa2805180800d915412300001880a8246000003814048c0400ca19205180800c1058c4300000aa6201c6000046081028c04002c9a8031800010c0590d3000020286a1860000460c1028c0400c421a091808018141006300001900702460200304d4018c00002a80407180800d941002300002180b1886000031114018c0000c6a02031800010d31012300000040501c60200460d5204c04000a19009180800d94500630000302841906020051544304c000080a8262180001013500a301
  | 18 => 0x3188a80c60000454c4038c0000c2a1a86180000554040e301002026aa08600004040a038c040062882621800018d404c4300000348a1886000043144434c0000c6a020918000002038123010032a861886000046406038c00008a82c62180000d53500a301001320b21a602000001630480000629aa0318000115420c830100202628246000001854038c000080a0a82180001944340a301003028601c6020043406048c000080a9060980801094200e301001880b21860000464c1018c00002a8a809180000c153101301
  | 19 => 0x1b20b082600006050c028c0400ca20a0718000141058c4300001882a01c6000000816320c04006ca88869800000a050123010018a6a0826000063105008c0000ca10209180800c105901300000b0070246000040515018c0000c6a0a821800001a450c130100232609886000040495038c0400829880918000119304123000002a6201c60000000000000040062a9882980000d9059053000021a8601460200434c4038c00008c282629800018d4140e300002280b1886000030406038c00008c82c621800011935006300
  | 20 => 0x2300b1886000031406038c0000caa18091800010153105300001b2a22026000045544304c00000021a6210100141404c5300000342a01c60000001143148080086a28209800018543406300000000000c2040036514104c000062a88609800010d450c130000208620246000036415048c000020a0262180000d9054063000021a0101c60000404d5048c0000caa0803180000c1038123000032a6401c60200404d5018c0000c22026218000141305043000032801024602000001641080800c6202621800010103812301
  | 21 => 0x820b1886000030544434c000060988071800011931012300001b28201c6000031505310c000082a1a8218000104150123000021a0a0246000046541310c00006281c09180000d94500e3000002862824600005354c414c0000a098a82180001011540e3010022a6a00c6000053416404c000086804031800011931412300001880b20a6000030406048c0000628aa071800010c310123000032a809886000031416404c00008c82a03180001014340e300000320b188600000694c414c00000d0a8091800010135041300
  | 22 => 0xa62024020000115038800000018203100000003101220000000a0a184020000109038804000028284100800000000e100000008a0824000000016320804000002c809000000040504200000006a8824000000114204804000021284100800003240a201000008618840000000d50188000000004031000000000812200001880302460000460c4048c000080a1a03180000021500e300001b22a0246000000114018808006aa282098000105355043000021a0102460000414c4008c0000a2a2860980000c1430c4300
  | 23 => 0x640244020000141430800000021a0510080000054122010000082804400000000203880400002020910000000434c4200000008601c400000000e0488040000014091008000041504200000008a990402000010d320804000000405100800003504120000000a0a08400000001631080000001aa09100800004040e20100000a418240200000c5048808000020220900000004341220000000a420240200000c4018800000029880900000004350c200000008081440200000140488040000288609000000005012200
  | 24 => 0x8a1904020000108048804000021a011008000001812200000006280c400000000a0388040000202091008000035412200000008a01c40200000c1038800000020240900800003140e20000000a221a4000000101430804000012a0710080000404c5200000008a182400000010131080000001826210000000314c420000000a098840000000c800880400002026410080000008122010000082188400000010d43080400001a805100800001050420000000649904020000114314800000021a031000000000105102
  | 25 => 0x8401c402000010d414800000019209100800003540a2010000084824402000008102880400002180910000000204c8201000006a0244000000114310800000002c84100800001540e201000002a82440000001143048040000228051008000043412201000000a824400000011531080000001880310100000454c5200000008080c400000014d404804000029a809000000025412201000000a814402000010c038804000002a07100000004140e2000000086014402000011531080800001826410080000058c9201
  | 26 => 0x628244000000115028804000002c82100000004240a201000004a0244020000114018800000002c861008000040505200000002081c4000000141320804000022a609000000041406200000006200440000001053108000000210051008000032402201000008a9824020000115018800000020801100000004100e200000000a81c402000010d00880000001aa821000000035012201000000018a2040000148434804000018209100000003500620000000841904020000144404800000019007100800003040a201
  | 27 => 0x6081c4020000115204804000021a60900000004140e20200000a620a4000000101324804000020a0910000000430022000000080a1a4000000016434804000021a071000000035081201000000b21840000000c1048804000002c80900800004200220100000408244020000115038804000021a82100000002500e201000008a9924020000041310800000029280900800000010d1020000084990402000014c424804000002c84900800004050d201000008600c400000014131480000002180910080000450c9201
  | 28 => 0x6aa10402000010d404800000020a609000000005905200000000b082400000010c32080400002028490080000404c1200000004081c40200001050188080000082091000000041012200000008a8824000000101430800000028a86100000003050c200000008681c4040000101420804000019207100800003200a20100000a2a0240000000814208040000082031000000042402201000000b10240200000c500880000002080310000000404c1201000006298240000000c1430804000002a031000000031441200
  | 29 => 0xc200000000040440000000008688000000000c11000000000192202000000040440400000000908080000000c8101000000021a2020000000310400000018a0310100000535052000000062a1840000000c5038808000021a2090000000414c42020000062a08400000014543480000001aa4090080000414c520000000a4a184020000145304800000021a091010000035406202000000b18240200000c1410800000021a0710080000414122020000086004402000010d01880800002828690000000434c5200
  | 30 => 0x41440000000000908000000000811010000000218202000000000840400000000108000000001091010000000082200000000041040000000000508080000000c510000000001822020000000038404000000084080800000010c100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x781d0701b068190341805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
  | 5, 1 => 0xe4380dc260d8050d4340cc32068310c02f0b82d0b0050282b0a8290a0270982509023088210801f
  | 5, 2 => 0x14c521445006c4f138171344c12c4a124480c047118451104310816104400fc3e0f43c0a43b0383a
  | 5, 3 => 0x386a1a46819c23198651906318831184600f85f1785d0245c16c241680416431160571585500454
  | 5, 4 => 0x1cc721c4701bc6e1b4261b06b
  | 6, 0 => 0x2408f2308e1fc8d2308b2288922087218852107520c82204801fc7e1f47c1ec7a1e4781dc761d474
  | 6, 1 => 0x2a8a216ca92a0a7298a52901528ca2284a02549f2789d2709b2689926097258952508c24c9223c91
  | 6, 2 => 0x23cc430cc230484300922fc952f8bd2f0bb2e8ad24cb92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab
  | 6, 3 => 0x370d436c8f36895364d835cd6354d434cd2324d1340cf338ad334b3330cb328be324c831cbd318c5
  | 6, 4 => 0x3ccf23c48f3c0c03bcee3b4ec3acea3a4e830ce7398e5390b938ce2308e11f0e036cdf1f4de370dd
  | 6, 5 => 0x42909421074190541103409012b1003fcfe3f4fc3ecfa3d87f2548c3e4f83dcd03d8b33d48c250f4
  | 6, 6 => 0x1d4ab45921480d547d1e4751c1dd1b469194611730d164550c45113449114410f25d0e4350c42cbb
  | 6, 7 => 0x4e1374d9354d0e54cd32449314c0894bc324652e48d2d4b12b4a9293952849d26494784592448d22
  | 6, 8 => 0x5354c52d4a524954094851d463a5455114339942505401e13f3ed004f8944f53c4ec774e9393ed25
  | 6, 9 => 0x5792023cb93a95d370b15711c56d5a564fb4808356157559554095454d522e4d0544fb5414f53878
  | 6, 10 => 0x23d6e5b4c53616c5ad6a255695a1675995f594bd590923ecf158cde249621e56123d60464e957c93
  | 6, 11 => 0x610b944983609816017f5dd515f8e45f57c1f0df5ed7a5e5785dcfe5d9755d1735c9714f1035c16f
  | 6, 12 => 0x65d26658453fccc655940bd93649912cd9063d3550c95638156358c3e18b62989620a061d8629985
  | 6, 13 => 0x6ac8c6a8956a5a81dc7c69d75698b33e1a55b1a468da21d5a16819f6799d6719b2988f66999660ff
  | 6, 14 => 0x228e1289ba2451621db96e1b7249b64395e241386d5b4655b36c8be6c47a6c1af6b8bd6b5a8205ac
  | 6, 15 => 0x441c74f8a1719c52cdc41fdc35adc223ce1705c0441bf325036f8fb245952208f6f50023dbc6ec9d
  | 6, 16 => 0x2f0f2744b44f9d02c9cf5a0af414b671d01301ce5e9cd345064953e495cc72d502b5ca1fcf5725c8
  | 6, 17 => 0x2f9de774d57711276db1609da4a9d90c88f760f12f9d723dd6754d02cdb12e9d4425d374943230b6
  | 6, 18 => 0x3c8eb7b5ec7ade3384924e4f77a894299e9381e879de6359e54f9e42cde3384d2789e13595b781df
  | 6, 19 => 0x3b4f77f5fc7edfa6e1f93d1d47e0f7449f75a5f67d4ef555f43e0bc2e5f37c9f12f9f0251ef7b94e
  | 6, 20 => 0x43e083548f81d1c1dd235a0be81a05810ed764be80cfb808be8047875a00750fe3f1037fc8f2f5fe
  | 6, 21 => 0x3c8ff8420f4d5b22113149c8d0547f3eca43920e20478248ad8360c1f08f49c8282e0a458e582495
  | 6, 22 => 0x3c0a92a1123910085c78858e94dd1d4d9024d0a2402154de141e13084cc52f89d5b5253721237211
  | 6, 23 => 0x2cd10471b03708f2ecb88721b4482f44a008689248219115465448f5148f2a8ed2ec748613f4013d
  | 6, 24 => 0x8aa298a2278989542563322258922350e224f8e957d12438c4884c28821f879335559457e1d3fcbd
  | 6, 25 => 0x255705bcf0408e17e16a429721e231200be8c1681e1038be2e2f8da8b4d72cd3e23e2c531aa5862b
  | 6, 26 => 0x449038dd812010e8d8f88d57d74dc64bdbe3c624420773c177544ed45c9529a342c4956e6334a632
  | 6, 27 => 0x914dc4891865e2d1d64490d1230e4290640648c18fd90815978f9f38f63c2f9058ee3a628b38e638
  | 6, 28 => 0x4e24e655ac4cdd86a9439364c6a4dc0c8ae92d2c4b952929a3396499211247a475a246669234f93c
  | 6, 29 => 0x324eb956544097840e5381876568ed51199494be94978945c86563e4d95823d3b2fa503164f24d19
  | 6, 30 => 0x2408d7154a9715c23c861d520255c496c8348d12540d01fe5a70259324b329a581e14f95c8f958be
  | 6, 31 => 0x2326557ca5748a43e0a36fe645e2638148f98a619809f3a17597c7930e562cc8f6c55f24e5e4365d
  | 6, 32 => 0x338927848f4f1bf25d959b0ad9ac971e26a849dc9a57b5266899d12475749991d78ce14b495289c9
  | 6, 33 => 0x8be739c9ed1fd1d7b25c321ca40c8f9c4f71fcc6606707b1471e1e8249e53126f30e6e78d959b5d0
  | 6, 34 => 0x38d4167e009e5036657540e349e2778d5fd1153e9d9034495f054aa1e0ed7c1ee9d5109d1d444884
  | 6, 35 => 0x6c127a193882cfa36a85a1283a08ad3d4c5a0656a027f9f8d09f603221435e27c9ece99e9755818b
  | 6, 36 => 0x84e8a2f0972ed1e75d1a84a153ae8983c2f6fcbea2111441786f0bb1d09d249fe449055ca8740d01
  | 6, 37 => 0x3fd231d20026cbe541cd260d12509280092a3874a356d2552f569c972122250fba3110856142168b
  | 6, 38 => 0x25a9652494a5694a4e25a15d32b2238821f75e9287681282916c6821d5393ace5a41d0a3cbd50e19
  | 6, 39 => 0x3a912a715d8dca28be9b569e2a695878d023c26189d5b982268b61aa66986dddd89696a5cdf53223
  | 6, 40 => 0x465f836df65a5f457d592f4d4a78c5364bc3611d408b9a0a32694c91dd20220bc8c5eb2229d2e53e
  | 6, 41 => 0x8cce91f0f3a86388e9e325e394f2a05d975250d03b17325e9f961fe3fce78d8bd2f8e2449317509a
  | 6, 42 => 0x23c15916a541d43a924483682392a32cc84a887c82a403d8a42f9838fd8265e2d3e63d2ce3439261
  | 6, 43 => 0xaae503707f44897aa92893e1642516a5aa925e4c5ece9aa19446e86a09ce432a7a99359225391cbe
  | 6, 44 => 0x30ab26d4842cdb55025aac6b06c2282edad4f2af9502f8692e9bc76abaad204bb698ebab1855e0ff
  | 6, 45 => 0x5acf853112706b539500438fb3edbead1bd5512387d9f1fdea6e55f44948474f21e15e4e27b242b3
  | 6, 46 => 0x2f9658d1955b633378c02cd435e8865e0f0adce1428ad2ec4b6ea307291237c9444a93802b69593e
  | 6, 47 => 0x495b1af581af2701d637769203ca6eac15ea59033cabb6c6ba892b9ae1d395a67810f15988f2f117
  | 6, 48 => 0x2829f2558e3a5e3386c244a783c13e6318b220fb904beb04941fec09d57739abf3edcd5d6bea09ef
  | 6, 49 => 0xb29a0674804e2807da7e9852665ac939cccb22c79e8b333ac64652e54ac5a0ac462d1d9267a77ec3
  | 6, 50 => 0x95a063b5036a2053ac9494a87425eb752013ee064495e449a7a4ecb8faa34ed10a0d72a595b751b8
  | 6, 51 => 0xc6
  | 7, 0 => 0x25ee3b32e2b86e0b7edeb76dcb6d09b6ad9b62d5b5ed6b547723ed4b4ed2b448fb42cf44aceb36cc
  | 7, 1 => 0xbcef12faf21ded9bc6f0bbeeebb6dbbb2ebbaadcba6e8b3ae74c6e6b71315a2e45a08f496e5b92d1
  | 7, 2 => 0x1ec8fbff01b8700b9aecbfd78bf895bf6fcbece6beaf929a9325cf8be2f4bdd3cbdaf4bdaf5b7af4
  | 7, 3 => 0x5a168c36efc06d5c30e6c22f6c2deac1b00c0f0a3a6f49ab09c2307c18e9ba4c5c16e3c130344b02
  | 7, 4 => 0x4c719c6309c23172487bc5b15b8f14c0c921ec7bb83139ab12c46d54491223f10bbefec3effc38c5
  | 7, 5 => 0x3a7201ef1f220e9c7ae3b5f1ec7563c0f1cc4f1b6570eb83121ecf8a4f1823d123aee0c1892c3f1a
  | 7, 6 => 0x9aae2cacc5b7f2ab76febf909b3729be909ca31fc9f26c3b2531724a4f08c32ccc8ef4c8903c871a
  | 7, 7 => 0xbe72fcac8f4248fb8912cb96844b051deef1dcc523cdccb4ebb72e744b28c372cca6ef5a2e5b8b2b
  | 7, 8 => 0xc64b3ce4e9bdb38b8eedcdedb39b36b847b44adbcbb17cd6f1cd326ccf00ccad1cc7143a730b46d4
  | 7, 9 => 0xc46dbd06cd9aacccf3404947bcfed2ccb3e3151939b3d23f0fb5693cf30fbda6abb6cc4c73b4273a
  | 7, 10 => 0x3f711d2ad7baf0eb5ad7cf0f8b5543b830cb9f1dd2748c4747d1b45c3931d1343b32d8d0b2bbe6e1
  | 7, 11 => 0x3a74fd3b11d374c9ab4b44ad623efabfc7bcd26ac2336b36d5ccb08c9693bf3171ef18bbd95c68c5
  | 7, 12 => 0x5a0e6b5b38ba2fccdb08b42e3d5912b6f304c4f8d5503d52e3d4c7b424ad31752c607b5a351ce350
  | 7, 13 => 0x3ff2e39b0344ad9d6f05c4f53d6a6ad0759d06e8494c5b3ed6d60adbbaecd16e6d5eefa4eec1ef19
  | 7, 14 => 0xbbadcd1f60d330fd2319baeefc6b5f23eced6b18c78c53a75ed775644af6b731958f59d730931509
  | 7, 15 => 0x39b19b72ceb8ef9b9e93d2745a4d12c5ed8cab6423f63222f5b3168bd6eed8b61c46eeb3af4b366a
  | 7, 16 => 0x3e369d2131c2af34c568da3674c6f9c37663170c31578bd4c5c72e4b732b3a71cd9b11bb365c46df
  | 7, 17 => 0xdbf164776edb76cbb912dad31d4efa40344bb319bbb31cab6ac3309cbcadc2edd1df0fb83033e31b
  | 7, 18 => 0xc147bbbb264c6d5bc74ec8f73dcb33d5371b5d12bc4f8316d64fb1ac736ac2f009ab1cdc0dc1eee3
  | 7, 19 => 0xda26ab36cdcbf327aaf9c6affcc512cad12dd741dd3113174eb830ad387b1eee7c7109be6e1dbb74
  | 7, 20 => 0xb6edc49512ddf1b9a87bbd30ab9163c730742509ddb05cd26a31531d910939b069a943c2877b5d12
  | 7, 21 => 0xb7103dead7d2495b5092c72f5c7347d4f4bb92d2cf6e4c670542734caf2ebfb5bde719c6b78baedc
  | 7, 22 => 0xd191dc46d5d0768df8e6c475bdf512d134bd46dbda319b86d9b317839968ccc8fbe30ebd77cb737b
  | 7, 23 => 0xbd87bc47819a909bb8ad44978b88ebca30ec3112d1b5ac0ad2c3ad6e034fdfed5b6f04ca73bdc503
  | 7, 24 => 0xc726ab8334b8339c3c7fe1746bc6decd2f7c4d6823ed69aacc3e30ad0784b6b83e08ad44b05c2ae4
  | 7, 25 => 0x43aeeb938944968b8eebb6d12b8788372f9cd8e942711c670abdf87caf86bc2d5b470539895dfca6
  | 7, 26 => 0xbaf131ec7b3366ac4e93b6753b5b692b6f4e3353d1168bd38b2b74344909d1343d387758ee64fb8a
  | 7, 27 => 0x23c7bb787b25f2fcdc7b93afeb447bc26dfbb71cd1315d1d1223f75b5b5a44b45b7f8dbfb5f7aafe
  | 7, 28 => 0xe3ad5bcb0ed5708c5aecc4f61bfad5e2ec6d7779c32fac9eeb44af62fae4bd746bc88fc96e7b8785
  | 7, 29 => 0xd1143b32f62b4ebb72eee4303daeecc72d9b8ed92b4c55a2feb3a9339ae3d2f75e3d95ccd1248531
  | 7, 30 => 0x3e2cfb36fcc2f2bd9b2bc535f316d3def242488f654c5c0f2e24b13b93119ab53d9d122ced9c26cc
  | 7, 31 => 0xc2f93e4aebcd2ddd32f1bad03e4512c6b34b8f094251240ee2a4f15c0cff58d12c3759c6b4ab6309
  | 7, 32 => 0xd5efac9ed55a109bac771eedfc02cec8eff39aeea4f1ac2acebbf47df70ac7b05cad1223e6ac1723
  | 7, 33 => 0xb548fcd0e6b8749b86d658ef4b9c97ccb09bd742bbad6be2e05a2d8c04e92faf2b7f05316e5c1968
  | 7, 34 => 0x3e3414c6d2bd077cc912be477a4f0dbd370c3f09d0770b37572cf034266a23d43e53061e308426f8
  | 7, 35 => 0xb607b23398e5f00c687bc2713cdb10c9adcc3078e5b03e547bc7f14c647bdc4ad4948fb9097be2e1
  | 7, 36 => 0xba70cc9b9bd00f8c4d12d1b44b4adb1ef31b5f11d39313148fa4ee2e6b05e6774bd968c9f411feff
  | 7, 37 => 0xcf112bbf94d72d1b96e1bd4ade731dc3e93c96e6cd1eacdf17c0f0fc38ebc3f1ac3b11c3334c376e
  | 7, 38 => 0xd8f56e22e5c14c5b5f4023ce6b5c77b30dce7781402dbc388f3ae6ad8ed6c30ebc4d31e075ac472b
  | 7, 39 => 0xb6eebbbae144b38cb8e644b4c3a66ab6f093af42c6771da0d0bb39fb66d3426ceb6750bf87bb5f9e
  | 7, 40 => 0xc208fc2af6c64c5bd332dbadbb3af6c3909c470fb32f9b430cbe7711ef219aaf023d0943aebe8112
  | 7, 41 => 0xb76ecb8f85d2968b5c7bc0b48c76f3be6d8e0931bd578d8531c30eb3a70144b77d14e6c3b7144b11
  | 7, 42 => 0x5a334b8ee1c0ca6c26e8bbb4a44b52c2693c0c8fc06d5c0fa2d7b18c3131b4b11d8732340fdcd3a1
  | 7, 43 => 0x1ed68c6c77bbb1ac0ed9d0b1ad9f54bead5cdb5bd7a6a4c6ecb5b2c2576a5a365b96ed3e37123d31
  | 7, 44 => 0xe3ba49ab8eba32b399685a385db342db2f344ad9e8f6cbf912c9353db131bd6d547707d9f86dc2e6
  | 7, 45 => 0xe26f1314e6cbb72b36cf232ff1deefc3f06c32d5bff1323cc5d1b53ca36ed12f6db0f8425123e341
  | 7, 46 => 0xe9ad7a4ef9316ff31731cef37e94ebb82dcbbe6ab7334d1131b72ffb4b093a77144af623f1a1ef06
  | 7, 47 => 0xdc739c1a6ab370dbf08f24b0cdc64e3af0fdcb8925693ddb1339b7bd92f6c1adc3a64e23f39b9331
  | 7, 48 => 0xc46dc40ecd3173cc3323e66eec474bc4d1239b1f449093e2f9c6ce9c479c4489439912e072bb34ad
  | 7, 49 => 0xc8f34c2f3dc28ebd1ae4e68e6d4ae2c14fd316e4d0f69b5eefe2a6ad06f5b4f8c5a305b7300deb3a
  | 7, 50 => 0xea3a7d4ed1d06deb8af0d1125d1168b82cdd4909b8342b487bc619cd1ad6c6b36b4b3444968e608f
  | 7, 51 => 0xdc6e8ea4e9d4f53d06d9317353af0c3a6d6c46cdb6745c66e4c2682b6f5044b03beed9b58e9cd353
  | 7, 52 => 0xcccbebfb05b731cd6affda2dccd0c5c648fe54b3e9777b5edcbbed17a8c5def64bd328d69095a3aa
  | 7, 53 => 0xc7f4c7a8b1c3f33b735f24af6c1b43c60eb336f6de78a25f77b9112b86ffb82dbc44c55a343e2375
  | 7, 54 => 0xe3310bb7783169344b089ab94e3af42b6d8bdb253e2f444b47bb6ec2b512b3ace4278dbd4e6beae1
  | 7, 55 => 0x398c5c1f32b66ccc28eb9a88fbd7465a2e3eb356dfb124c6d6a4efec38e642509c72feca08f39bab
  | 7, 56 => 0xb8f6ab8b2fc2f09caf183e32fb82e2c5b6e6577fb5912c3931bd912b5f32c3395c2143e62dcb30f8
  | 7, 57 => 0xbff95314a63150344b373a4be1ec8fb4b90bbaebb347be0912bb8eb39b17d976b9a968316d93a786
  | 7, 58 => 0xd8715253a1b8706bbae1424a6e8efed7c7bb72fbd0aeeb4773be754bc734bf293b326a3731ab32f4
  | 7, 59 => 0x44b46be2f5c1efacac8f3fce9d06e0b3797e114339a6abbeff44b07dbef5cace6eaaebb9304d3b2b
  | 7, 60 => 0xbbae4c7131c4c8fcfefdbaedf2b512d2361d22dce1b6cc17091e112c6109c0f481ef329ab1358f87
  | 7, 61 => 0xb837a9ab41d608fa4f08d4ed5d2ed2c3b0ed131ac32cc3e3083170cdee93cad25bd727c6b35c7313
  | 7, 62 => 0xeb8e6eaceb3af0dc3b324c70edc70ad1394cb34144b34a4eefc2729eb70cd1b2b4770fc171cdc770
  | 7, 63 => 0x4c6e0be328bfafedc6d2b7b4224af7d1b34cbef4bc79ae6741b5b11a4f48e5ed61df5adbb0ee68ff
  | 7, 64 => 0xc2f1ce48e944b19bbf19cf296ccd093a725448fbc73afb333cbc2ece6cc5d372cb876823ed1b4512
  | 7, 65 => 0xc6711c472cc06d7be66ae7fa7bf9eabe4c52573cbf771d130ad387be30c5bd353c72e7a4f03d1360
  | 7, 66 => 0xc8705b4398c96f142710e1509d1ae0b547bdbad5cdaccbd7214487b3a48fc46f5d075a31512427b0
  | 7, 67 => 0xc0293a4f33d18b39ab0fb6968cc9314c755bd72bc58adbfb4ed0711cd3793171442531bdae6d3531
  | 7, 68 => 0xc4f211dc8fc4d683372b5a2cc399682b712b6390b3f58c18add6f0ed5eecb8f67be6d5a4f34be6ff
  | 7, 69 => 0xbbeefd807bc4efab3a93cc1121eeec2b736cac8fbad31b3d31d7b40b3ef3ca72fc00e6b4b34b6568
  | 7, 70 => 0xb5ae4b88c5be719db293bbb49bcfa33176cc3f03b471cc4ed7b9ef6a4d6844afac70c5c435bb775f
  | 7, 71 => 0xc27133147731742cead7d2b03cb6efe3a93bff32eb4adbe31f424e9ec4e9c66e544af3b7ece33ba3
  | 7, 72 => 0x5a30cc348fdc5433170fc7cf81ef14c3ed1c26f82539fa67b25e26abd492dd531c82e1c1b28e330d
  | 7, 73 => 0xb5d12c331cd0732daad4caee2d075229bb3b848fc3f45bc4f82f995d44ff476dbb4b1ac26e3da318
  | 7, 74 => 0x3af44c38e6b7f62ba2e9c1f0c44b31c7f05cc35240eeed1efa39b461ec8fbeb4ec44c5d1b4e39af9
  | 7, 75 => 0xccb88cff373af53cf705d10849ab08da794d12ede33534970abbb3acd31c1defac27347aa93c7f8c
  | 7, 76 => 0xc70ad316d4b48e623d12316e3b94e639ad1cb877317815a378be73cccb414973fbbb6ad8f0ab726a
  | 7, 77 => 0xcd744c3f5e31734d136a2fb02b487b4c6f9317363171fe0f2eb707bccb76ed342dc733e9d25de2db
  | 7, 78 => 0xbf356e6892b4b44a4effd407bb63a53e30cc3ef9e0711e2f7144b0e25f7bd4f11bbcb3dcad5d6753
  | 7, 79 => 0x1df1ba4eda1eeece693140cc5d5706b58ad3a70f9a895c3112b44923174b44affd1b0e4271ccd338
  | 7, 80 => 0xb5cc5da300b9babd7b16d5aeee274ab8f12bbad93acd0e6336b7f594c6ecd7344448f2e36dd9aad7
  | 7, 81 => 0xddc7bb92e6c3f06bbad9c7eee5a35ad4ecdd5b365a37ebfd63c48ffbc3444c76fe2f46e07532f87b
  | 7, 82 => 0xbd512b90dcb8a6a1eefebd317cbaf14264ec7909d1edcd4f20bdb41e1b17be8cd44aebbeafbdc75e
  | 7, 83 => 0x5a375c4793c4331b56ffb8ca6e7366c1eebbb109bbf5db5ee1d36f5b4509c5f75be6931ef1a2cfa5
  | 7, 84 => 0xb6ee44c6cddbf0323d12be968bb306b70c5bfce9c732ac707b3fd12b3b32b4768b66f1ccb06c3f2c
  | 7, 85 => 0xc3b26c2729bbd00b493c3e293bb37344b39b4adc3f7b5b8477c5301b87847ab3fcdcadda0e6bff09
  | 7, 86 => 0xe4b4be732ed571bdd348c587b3a72bbaf0ac2799e470e4970342719cdcadc6b0cca6e0dbb31e1d31
  | 7, 87 => 0xdc790d1f41bc711c16f4c68fbe4b34e8cebbc713b8b27e1293bbc8fe1b53b39312b6933e30bd1393
  | 7, 88 => 0xc2cc558effbc70e398e6bb87bc3b11c33ade8f5bb5700b8077c3143bf8fbbb4f8d1f08c2f52c291d
  | 7, 89 => 0x42745b5b133aecdbff4bd7cebd4797d46dbcd2d8d7519d4fa0deb06bb2dec187bd112524ae1b4568
  | 7, 90 => 0xb7103d6b36bac8fb7371c9f28e57193acf8bc8e9d7ed1be2e4d3ef3dff06b6e93ced03d5acdbd084
  | 7, 91 => 0xb8711c30e6c3b4623f9bd5711254cdc307bb60c5d837744ae4d07aee0b4db307b1eed3bfd09e62ee
  | 7, 92 => 0x4778dbb3944c713e06f6c92ecd6325cd2932b6e42b708b8912b5b371eefd3af71c3b91caedcb5578
  | 7, 93 => 0x2cf5cb88ad448dcb8efe298ebc707bc3b11cd293c4313
  | 8, 0 => 0xf088fef7c1f01121efb6effbaef8e6edbbb44ad8ef51244bbceebbbeebb9b63b7ee26aedfb6edad8
  | 8, 1 => 0xefc7bf07bfef3c4da2d8f0bc7f2bc9ef7c5f03bff23b6efbc4f1f00f1bbeb63c5f17bbedbc4f0bc3
  | 8, 2 => 0xf1fc5effcbb63bbf3bbceefc4ee7b8f37ccf17cbd1c8fedbbf44bbef27b7f27b9ee3b7ee48f31512
  | 8, 3 => 0xf208feebbe317bff37b944a935a3beee7cbf13c6f37bff0bc9f37b6effcda4fbff23b6f07b6edbc7
  | 8, 4 => 0xedfcdf1fc1ee7c9f3bbff1bb9efbbeee112f3bcef366af2fc3f27c5b63c544bbff23baf0bbea4fbe
  | 8, 5 => 0xf3568427baf23c8f1512f10e6c03b8b63cdb607b44912efbcdf1fb8f33c344bbdf3bbff0912ee7cd
  | 8, 6 => 0xf0bb6f03c4f1112f1912ee9129abbeb63b6eefcaf1bbdef7b9f148fee51223fc1317b7f37bff37c1
  | 8, 7 => 0x448e6f166af0fb6f0bc2da3c1f07b844bbcf3112eed125a3c54488ff1bbfee7cbefbbcf0c7bef912
  | 8, 8 => 0xda3c3edbb6f1fc7edfc023fbaa4ed8f3bc0ee3b6f33c744bb8b63bfeffcbee3b8f33cbf0bc5efbb9
  | 8, 9 => 0xedbbc1efb6efd12427c2f1fbac02d8edbc2f23bcee0c5f10e6f03c0427bad1fc6f37b8f0fbbb63be
  | 8, 10 => 0xf0c7bf33bc44bbdeebc6f2512edbcdf37cdee8e6ef3c2ee7cbeebc2f23caedbc5f2fcb44bcef27ce
  | 8, 11 => 0xf26d8b63c1f07bf5a3ceedbcaf1fc5efbcaf0ad8f2912f17b8ee293b63b6efbc7f0bc5ee07bf0fb9
  | 8, 12 => 0xb63cdef7bdeef00f13c9f23ba39ad8f37bff23baeebbbedfbeef7b931512ee7c6f1bb7effb7ef912
  | 8, 13 => 0xd1fc4ee7c1ee512b63c2ee8c5da3bdf37ba23fb8f34c59abccef7b9ee3caf13caf13c5f03c523e93
  | 8, 14 => 0xefbc344bbfef7c0efe6a5a3baf07c5efbc5effb8b63c0f33c0edbbeef3c5b62d8f2fc6ef3b6427ba
  | 8, 15 => 0xee7b9f27c2effc8f387b44bc3edbc4eda93effc8eebbbeebceeebb6edbbeeffbd44bbcef3b8f13bf
  | 8, 16 => 0xee3ceedfccf0bc5f3509efbcdf17cdeffcbedbc7ef0e623fbeefbc2ee7cdf37ba44bcea4fce23d12
  | 8, 17 => 0xee3ccd1ed81efcdf37b7ee3ccf0512f1bb9ef4c5f37b9f0fc1f13bbf27c9f0bbfeffbff2fca9ab00
  | 8, 18 => 0xda3c744912ee968f1bc539bcdedbc7f0912f3a6aedbc7eebbe39bcdee08ff2bccf1ad8eefc6f3a6a
  | 8, 19 => 0xedd12f2fc0efbc5f2fb8f33b8a4c8ff33caf0a6ab63cbf1747f087bf27be44bbe317c2b63cdedbba
  | 8, 20 => 0xee26aedbb923fb839ad8eefc2f0fbcee112f0bc6f1112317b7f0fc5ee7c0f03c8f07bdf1ad8b63bd
  | 8, 21 => 0xf03bcf23bc9aa93426d8f008f
  | 9, 0 => 0x8f23e6a23e6a9a91223c8f23e6a9aa6a23d129aa6a23c8f23d1223c8f23e6a23e6a44a6a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 56 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 56 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_912 : ∀ i, 912 ≤ i → i < 927 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 912 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 927 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)))) (range_split (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)) (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912))))))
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
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 1440 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1448 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704)))))) (range_split (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))) (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880)))) (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))))) (range_split (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248)))) (range_split (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344))) (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440)))))))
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
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 294 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 288 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 294 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (1098032786068231424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130400__k11_aux

theorem PEqualNP.Outside.V_meta_130400__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098032786068231424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098032786068231424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130400__k11_aux.upper, PEqualNP.Outside.V_meta_130400__k11_aux.lower⟩
