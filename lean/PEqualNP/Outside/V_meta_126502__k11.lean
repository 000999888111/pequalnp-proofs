import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126502__k11_aux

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
def goal_11 : Nat := 0x4455445544554455445544554455445544554455445544554455445544554455
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xa0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xaaaaf5f5aaaaf5f5aaaaf5f5aaaaf5f5aaaaf5f5aaaaf5f5aaaaf5f5aaaaf5f5
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaaaa0055aaaa0055aaaa0055aaaa0055aaaa0055aaaa0055aaaa0055aaaa0055
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xffff0000aaaa5555ffff0000aaaa5555ffff0000aaaa5555ffff0000aaaa5555
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xa0a0a0a0f5f5f5f5a0a0a0a0f5f5f5f5a0a0a0a0f5f5f5f5a0a0a0a0f5f5f5f5
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xccffccff00000000ccffccff00000000ccffccff00000000ccffccff
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xe4f5e4f5e4f5e4f5e4f5e4f5e4f5e4f5e4f5e4f5e4f5e4f5e4f5e4f5e4f5e4f5
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xeeaa4455eeaa4455eeaa4455eeaa4455eeaa4455eeaa4455eeaa4455eeaa4455
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaaaaa0f5aaaaa0f5aaaaa0f5aaaaa0f5aaaaa0f5aaaaa0f5aaaaa0f5aaaaa0f5
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x44554455000000004455445500000000445544550000000044554455
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa0a0a0a0a0f5a0f5a0a0a0a0a0f5a0f5a0a0a0a0a0f5a0f5a0a0a0a0a0f5a0f5
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xffffa0a0aaaaf5f5ffffa0a0aaaaf5f5ffffa0a0aaaaf5f5ffffa0a0aaaaf5f5
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffff0000aaaa0055ffff0000aaaa0055ffff0000aaaa0055ffff0000aaaa0055
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffff0000cc00ccffffff0000cc00ccffffff0000cc00ccffffff0000cc00ccff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeeaae4f5eeaae4f5eeaae4f5eeaae4f5eeaae4f5eeaae4f5eeaae4f5eeaae4f5
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa0a0a0a0e4f5e4f5a0a0a0a0e4f5e4f5a0a0a0a0e4f5e4f5a0a0a0a0e4f5e4f5
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffff0000eeaa4455ffff0000eeaa4455ffff0000eeaa4455ffff0000eeaa4455
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffffa0a0aaaaa0f5ffffa0a0aaaaa0f5ffffa0a0aaaaa0f5ffffa0a0aaaaa0f5
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffa0a0eeaae4f5ffffa0a0eeaae4f5ffffa0a0eeaae4f5ffffa0a0eeaae4f5
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (3, 2), (8, 10), (11, 10)]
def r1sG : List Nat := [1, 8, 3, 8, 11]
def r2sG : List Nat := [0, 0, 2, 10, 10]
def mpG : Nat := 0x1f
def pool6G : List Nat := [12142057095168]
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
  | 0, 0 => 0x6a95
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6380
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

namespace S_13
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 5), (12, 4), (9, 13), (12, 13)]
def r1sG : List Nat := [1, 8, 1, 12, 9, 12]
def r2sG : List Nat := [0, 0, 5, 4, 13, 13]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9934410350592]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3aa15
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30f34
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

namespace S_21
def pairsG : List (Nat × Nat) := [(1, 0), (16, 0), (1, 5), (1, 17), (20, 4), (16, 17), (20, 21)]
def r1sG : List Nat := [1, 16, 1, 1, 20, 16, 20]
def r2sG : List Nat := [0, 0, 5, 17, 4, 17, 21]
def mpG : Nat := 0x7f
def pool6G : List Nat := [22076467445760]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc906668d
  | 3, 0 => 0xda66e057d5f0f5ccc52c894e42976cd028b1a71611d50d73
  | 4, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xce00020cc00c330000c000c110011cc008220022
  | 0, 1 => 0x30003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x430340833073406354034323
  | 4, 0, 0 => 0x4303
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1a03972a1cb90d
  | 0, 1 => 0x2f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2f13e68a84f66c
  | 0, 1 => 0x2b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 5 := S_21.noCircuit

namespace S_25
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (16, 0), (1, 17), (9, 25), (16, 17), (24, 25)]
def r1sG : List Nat := [1, 8, 16, 1, 9, 16, 24]
def r2sG : List Nat := [0, 0, 0, 17, 25, 17, 25]
def mpG : Nat := 0x7f
def pool6G : List Nat := [9934410350592]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0be1cc3c1fdaca6a14886457e494ccb
  | 4, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000f0003000000c0f030000c080c0a020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x501a14e066883
  | 4, 0, 0 => 0xa03
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x16d23792d99
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x17d00fe3c78
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_25 == dom_25) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 5 := S_25.noCircuit

namespace S_49
def pairsG : List (Nat × Nat) := [(1, 0), (16, 0), (32, 0), (1, 17), (16, 17), (16, 48), (32, 48), (33, 49)]
def r1sG : List Nat := [1, 16, 32, 1, 16, 16, 32, 33]
def r2sG : List Nat := [0, 0, 0, 17, 17, 48, 48, 49]
def mpG : Nat := 0xff
def pool6G : List Nat := [36426171285504]
def xsM : List Nat := roots_49.map (· &&& dom_49)
def goalM : Nat := goal_49 &&& dom_49
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xefa1c4a7dc0bfcb3a482efc0
  | 3, 0 => 0xffa06c4cec0aa458dc0bfcb3a2dcb98c2e2d95e1
  | 4, 0 => 0xec0aa458
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2000200020002c000c000000010001000100010000c0000000f000300020002c0000000c0000000000010001
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x13244882
  | 3, 0, 0 => 0x1733a7184495274c3
  | 4, 0, 0 => 0x14e3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 50 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x89c476cdcd3232
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x98e06707f8f807
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_49 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_49 == dom_49) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_49 goalM u ys) : RunD dom_49 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_49 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_49 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_49 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_49 roots_49 goal_49 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_49 goal_49 := by
    have h0 : isConstB dom_49 goal_49 = false := by decide +kernel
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

end S_49

theorem low_49 : Lower dom_49 roots_49 goal_49 5 := S_49.noCircuit

def isoMv_26 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

def isoMv_37 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_37 : Lower dom_37 roots_37 goal_37 4 :=
  lower_iso isoMv_37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

def isoMv_42 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_56 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_56 : Lower dom_56 roots_56 goal_56 5 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 5), (3, 2), (3, 7), (12, 4), (8, 10), (9, 13), (11, 10), (11, 15), (12, 13), (12, 14)]
def r1sG : List Nat := [1, 8, 1, 3, 3, 12, 8, 9, 11, 11, 12, 12]
def r2sG : List Nat := [0, 0, 5, 2, 7, 4, 10, 13, 10, 15, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x96f0313a
  | 4, 0 => 0xe9dc3f85d5ebc1261d13005016bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff005555ffaacccc00fff0f0ccffaaaa
  | 0, 1 => 0xeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x72804724645240424034
  | 5, 0, 0 => 0x72404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe2c62fff31801dc2031d39d
  | 0, 1 => 0x39d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc096bfd4b5803feb4b7f694
  | 0, 1 => 0xfdc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772db2daeb8b64cd9056c159c7d57e3d3b0508a7f91
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x11
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (16, 0), (1, 17), (3, 2), (18, 2), (3, 19), (8, 10), (9, 25), (11, 10), (11, 27), (16, 17), (18, 19), (18, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [1, 8, 16, 1, 3, 18, 3, 8, 9, 11, 11, 16, 18, 18, 24, 24]
def r2sG : List Nat := [0, 0, 0, 17, 2, 2, 19, 10, 25, 10, 27, 17, 19, 26, 25, 26]
def mpG : Nat := 0xffff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 12
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe18d8bff3a1326ff27bfa63e079c4b9c977260ec2e1d636c1bc9e2aafa0897fadb20476ac32789d96bde9bf06d8a0f2
  | 5, 0 => 0xe0c836d47ca810b76a5fbd6e39a061352668f2b2256ff9442543baa61a9db4f61327a5fb
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1010101f0f0000f000f00e000e00c0c0c0ca0a0a0a00f000f0000f0f
  | 0, 1 => 0xf0f0a0af0f0f000050005a0f0a0fe0e0e0e5050505f0a0f0ac0f0c0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x632d46b21463a146582463c245b20453a049320468214652746542432104
  | 5, 0, 0 => 0xf65325653215063214053204065b246953250653a4e65325069324
  | 6, 0, 0 => 0x65324
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc886f824c782070036700759387d07db
  | 0, 1 => 0xff7dffa638243f7d3779f8a6c7db3e7d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fd48e780e780b6f05d48187f02b7
  | 0, 1 => 0xfd48ffc800375d7ffff8a2b7ffc8beff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 4 => 21
  | 5 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd5474334cb9141e8ae852fa7ae28ec0e9d277db19c691afc9b43e2f09ad1e5af86753f207b83038374592a754ac3a74a3734731c366700bb24ecb6e6244aec102429145824243124234720f421b3afde1978a7c2
  | 5, 0 => 0xfe59022bdfc18511de06fcd5c60a764cae4ac3c69dfa85c59d824dfa9d277db17ce430df6a603d985ca6efbe551e2d114dec47600650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61010a101000014110102101000000000285101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2ead4b3f32764688
  | 5, 0 => 0x14db6da91b55
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030, 1, 5)] (by decide +kernel) (by decide +kernel) low_25

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_42

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330000003300, 0, 8)] (by decide +kernel) (by decide +kernel) low_37

namespace S_53
def pairsG : List (Nat × Nat) := [(1, 0), (16, 0), (32, 0), (1, 5), (1, 17), (20, 4), (36, 4), (16, 17), (16, 48), (20, 21), (20, 52), (32, 48), (33, 37), (33, 49), (36, 37), (36, 52)]
def r1sG : List Nat := [1, 16, 32, 1, 1, 20, 36, 16, 16, 20, 20, 32, 33, 33, 36, 36]
def r2sG : List Nat := [0, 0, 0, 5, 17, 4, 4, 17, 48, 21, 52, 48, 37, 49, 37, 52]
def mpG : Nat := 0xffff
def pool6G : List Nat := [22076467445760]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 3
  | 4 => 12
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf82e0c82b2b185f64b1cbce8
  | 4, 0 => 0xf4bf14becd0e41cac3d1acaea8d97267a618f4358791bb3e7f01aa97630102774fbb8d6542b77f9d34a30ad811de43e1
  | 5, 0 => 0xe28df28bc5f8a18a9f0353f58c308bbb77ec0a575a3351de
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088008800891001100110011cc00c000cc00c33003300000000cc008800cc008b3003300220022cc000000cc00022002000220020
  | 0, 1 => 0x310031003100310000cc000000cc0000000110011c000c000c000c00000300000003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x253343032103
  | 4, 0, 0 => 0x41c6425174496b441c742196441704297b4197a423194417844537445164
  | 5, 0, 0 => 0x4197650451740419644319750497b4021974
  | 6, 0, 0 => 0x41974
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3019cfe6c7e2f84437bbf85d07a20000
  | 0, 1 => 0xcfe6f85d07a2c660381d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x72988d67fff8fd00ff98ff98af907298
  | 0, 1 => 0xdf6f506f0067d6680007
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 2 => 1
  | 3 => 4
  | 4 => 19
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xed62b36e
  | 3, 0 => 0xa91eba3f33faf47529d7b1c417fa4c55
  | 4, 0 => 0xfbba17ddeac6fa43e593b895de015f64d4237f91be2b5e1fae8fcc9097873c699736108a83b4ec79706ff2cb701ec6ec6ac06042531db19e52b73a5240f5afb837cf4a2222d1617b0f2c9bbc
  | 5, 0 => 0xefae9e0cd6ebbf24c718bdfca9f456bea7355e989c09c6a78ae29d826f7e33ba531db19e4e565e094ba19a124b506e3343ca2f9142547b2634e74be6327f83aa218c661015d5e500
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x851010000840400061000002840400000020000000400021000020440204412008101880000000000e2048020440200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x4321
  | 4, 0 => 0xa825ac56bba95258765
  | 5, 0 => 0x727222272227787228
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 2 => checkCutEntry dom_37 roots_37 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 0, 1)] (by decide +kernel) (by decide +kernel) low_56

def isoMv_58 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 7 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (16, 0), (1, 5), (1, 17), (3, 2), (18, 2), (3, 7), (3, 19), (12, 4), (20, 4), (22, 6), (8, 10), (9, 13), (9, 25), (11, 10), (11, 15), (11, 27), (12, 13), (12, 14), (16, 17), (18, 19), (18, 26), (20, 21), (22, 23), (22, 30), (24, 25), (24, 26), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 8, 16, 1, 1, 3, 18, 3, 3, 12, 20, 22, 8, 9, 9, 11, 11, 11, 12, 12, 16, 18, 18, 20, 22, 22, 24, 24, 28, 28]
def r2sG : List Nat := [0, 0, 0, 5, 17, 2, 2, 7, 19, 4, 4, 6, 10, 13, 25, 10, 15, 27, 13, 14, 17, 19, 26, 21, 23, 30, 25, 26, 29, 30]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 16
  | 5 => 106
  | 6 => 74
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6b66a185
  | 4, 0 => 0xfc01602df3efc84eef8831409f9f22db96fb10c28eca75c58e79bbb55e0a90065d8e94285c1942e144903cc43f1efb1b2b324145194581460cee1fb204163924
  | 5, 0 => 0x8b7113fb8952524f868ff4038397c5b8812fb217811daa367d83bd1e7c5b3b6179630d1677f230e4761a0e4b75611ce66c239bb36b6d245567a356f4669972586577c71d65282cab61f55c3b5f3f9b8b5af374095acadd27509c9daf4e455b754ddf7a204c96e77a4359664741d9ad193ee20e913bf4a04c387480053566f9e732b71f1930798bae2e3fc7632e274e6d2c50466c2aab74332888dfa127b345e82729535424e9cd3a22a84aa1216df3001fb5ca211f672c4e1f147a5d1d85073f1ba255e8179673a31702e27e1629ab1b153273ac1472fd861447860c10a833630d8621460bf4f2790a1946940943acdb04b2275503ee75ea03ddea7f02440df0
  | 5, 1 => 0xfb74a622f70d0f14f6036479ee377b78e789802ae43fccbfe1f551dfe11bf19edc70ac19d89d7607d3332ae6cd7a279bcb811addc43ca668c1e2aad9bd044252bca55d51bc2e4068bc234abeb8a529a6b5c0b1dcb2e5c98bb2cf89b0b1dd8ff5b05c0bdfb054b58daeccd192ad5c8742ab810390a7746d9fa717345aa243825da106df139efbf0759cff09479ce8f4e2981542e5973fa92c95a5cc9d8eecee358e26044c8c46adb4
  | 6, 0 => 0xbb285d15ba896e2fb7913fe4b5b5bc32b18612b9b14becfcb1391e7caf59c7e4ac783affac656c7fa9e72701a6eef8b6a25fa3a0a0a9a5cea096d74e9ee863539922226d9921a6d7967b665695aae22095a5cc9d887f5fa987b875c08508766b82dce6948265843b8072504d802ccc167f95d5887a04c1c1765854556fac7fbf64ff95c95c529d94587a1417577eeb975553a5b253b9c9234c6898454b9bf9d1497069fa476b0483466e5117462958ee432b17123cebd7bb3c2e7e81387480052d2c60c42cdd03432b00d0ed27b9bfe1271da32826b84402251e67731e7c3eae1b4f0df7167b5bfa13c78a960b7c984c0a9c9a5a0752e6ef042f0bce03254368
  | 6, 1 => 0xffae031bf18a4c6dec2a0a81ea0d2eb2e75593cbe5397cb5e05b7550d96ae784d36f260fbffc0f12
  | 7, 0 => 0xea902df2e39fa026b98e8086b762f0afb41bdfa3b123b158aade5e70aacb8ff092b4184b2583c69920b0149c14e17f6b0d59fc0a09e2bbbd
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff00cc00cc00aaaaa0a0ffffffaacc88cc88fffff0f0cc00ccffaaaaaaaa
  | 0, 1 => 0xffaaf0a0eeaaeeaaffffaaaa3333333355555555ff00ff00cccccccc00005555
  | 0, 2 => 0xffaaffaaeeeeeeee00000f0ff5f5f5f500ff00ffffff0000f0f0f0f0000000ff
  | 0, 3 => 0xccccccfff0f5f0f5eeeeee0055005500005500550000ffff11111111f1f1f1f1
  | 0, 4 => 0xfffffafafffffcfc115511554444444433223322eeeee0e0f0f0f5f5ccddccdd
  | 0, 5 => 0xffffccccfffffff0ffeeffeeffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x8d5d641c238041c6015448a50e4349153410218044910404086010434a185410f240408d28e434a14c41c218b428914841c600541020c04
  | 5, 0, 0 => 0x48a600655278901b51d244e014248901c54492dc6952286005509228b31525cf240548a45d01424892dc508d280315244031b52913806952440653548a61601522982405
  | 5, 0, 1 => 0x922862d522404d5548a44b655744031a54918006d512406da508d286015244601b5112443014249700c54974432d4248901b548a45f015124071a53525d1594a44b31a5
  | 5, 0, 2 => 0x48a44e2d5229400c508d2404d47289005548a50b31522892d5534a240554749118b54890054d5744601a50925c601472890155497440654a4462da548a44065401c21804
  | 5, 0, 3 => 0x49124b6d4708a580529424069522941805456013695244601051c22892d4a5092da548a5062d42496013549744e015124b4da509224b4d525c9015535229139522960155
  | 5, 0, 4 => 0x48a5a201525d118b529158b69525de24050925c92d4248a58b548a78901522a124054910c06d42357240508d296015245601b54912406d525d12cc51c25c9014234a24b5
  | 5, 0, 5 => 0x9228b914a44065a500d289150248a01955d10c0695250901354974408d525d180055d158069424970c0548a4600142497580549424b4d44491180508a24041574492da5
  | 5, 0, 6 => 0x9228e0152286015548a005315229102551025c90142289008549158b4d4408a24052912e469522803155
  | 6, 0, 0 => 0x35229100c60125d10c0548a4402cc600a44031a50125d1580548a456019648a449019600248a00c50125d124b501229158b5497456240649729158061125d1240648a4490086112291240648a45624b6
  | 6, 0, 1 => 0x1228901554a95d1240600749118054a92915806a122915806a1229124062912402da6352291180648a44600b60122912e459c248a240600a44601a509228900b600248a180598248a24060122910195
  | 6, 0, 2 => 0x9229624060125d100c500234a24050925ca240601244901b50122912cc500708a240535244901364912402d36012289005549744901b60124492dc50112404da548a44901b600248901350122913805
  | 6, 0, 3 => 0x352291580601744901a50125d1180500a45601a5a8248a240600249724051d25d1240635229124b600248a58051d2291580600a4492da501229118b529158901a600248a24b51d229124b65ca44901a6
  | 6, 0, 4 => 0x49729124b601229424050124560135ad25d1240601229424b5ad229158060124492d35ad229124b648a44901063525d12406
  | 7, 0, 0 => 0x124490135ad22912406352291240648a44900b600a44901a5012291180500248a24051d2291240601229100c50125d12405012291580501229124b548a45624064972912406
  | 8, 0, 0 => 0x122912405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff918003800000000003fffffff000e0683ffc0e44000e06e4003e1b9
  | 0, 1 => 0xf0300800003e1b9ffcfb7f7c9c761ffff0791bc0ff2020d8e278000c1202
  | 0, 2 => 0xf03fceec363e9f9000fc6efffc1e460fc037f7ff00c44ce30380000001b9
  | 0, 3 => 0xd8e27e73fc0e440d8fa103c0c12020fc0311000ff3bbf270581bf9c1e06
  | 0, 4 => 0xffffbff7fff8fe4fff079183600840f031c86c3600840ce3078083f38de4
  | 0, 5 => 0xffce3793ffffe46fdbfefefff3edfd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffc442a4b900056dd8663ffff198adae4603fff6f98a92e7bbd5b76198
  | 0, 1 => 0xfffd8663ffff198ffdd8661494661fa922799fe4ff000adae67800089e67
  | 0, 2 => 0xffffc663ffff9f80002419fbcdbeef06c03fffff24110ce34ba200000eef
  | 0, 3 => 0xadae7fbf38d2eefffffc442a4890000000399c00dbeef0000181f38d2e8f
  | 0, 4 => 0xfffdbe63ffffff80000399ea48986052518063fff6998ce36fbbeb6b9fe7
  | 0, 5 => 0xffef67c3fffff98ffffe7e3ffff9f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 44 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 44 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 44 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 4 => 18
  | 5 => 257
  | 6 => 290
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8cded88f459fd8ed1eea969cd1af76cb164cfe1ac911de4aab2bd46a0c288b38b4dcc5a872ac4b87671373a5cbc47f15a4887d953daf94d3d04baa038765b261e95219302b5c703
  | 5, 0 => 0x3e56005f3e0f2e163dd2654a3cf96d553c3888bb3b2675a437d678d43756f54335af4d643370115c32be839d32586bbf3217a38b3202ad672e1974102da2906d2d9b403b2cff23822ae8e13926b5479226afbc262583c69924f7b86724650f3a2210e15520b0149c1f16380d1d19b30a1ce8ea861c803d821c6efe031c3abc151ae126f51a5de5fe1a258aaa19df18e319c5ef0b176d17be176b2bd117273acf14e17f6b14662a8f144dd237138113d112e4fa68124b84e0123a456111a34ed30ed42a0a0df89c030b5dfbeb0b1051040af737270abe8ed60a3aa4d70926351f08c8dba208beeedb0897955e0865cda005952dcf051c5c95022a06d200225fdb
  | 5, 1 => 0x7d649af07d28f0e37b74059e7a5c5b7078df568e7890e8f378553ee67830cb997684438b76661e66758e001974064f5d72fa31aa7268ee9b7108d9316fac7fbf6e028c216d7ea6f86d56a71a6d155f576c86a9b56afe5a74691c4e006782115b6762b4e865e1fc5d644125c56321ee78623f718661a354cd5fd169db5fcb89555e5b94715d4d58b95abe661d59d281e85749f53355d4bf9c54c10e1553f9eae453f9558e53326ba552f98c5152a0e076519fbd25519b052751010d9f50d597524e74ac784dd8930f4d9bb4834cdacfe94c8ec1674c0ad94849bc0b1e4878c002476b048346519492456f89ce4235583c423235b8420b3176417de2953f4c697e
  | 5, 2 => 0xc06aee89bd72c03ebb973c8cbb751c4dbab27dbbba1b872db53ab94db41bdfa3b3bf2c19b381e644b2b6512eb2379b1ab123b158afc8a75bafb256e6ad32f503acd07910ab0600abaaf74155aade5e70aa323164a9f8ef0ea80fa116a7d1f596a5ec9609a591ef98a4d9c74ba46ad70ea3eb2a3ca2514dada164670aa0bb6ddb9f0a6a959f0327319ddae8749d620fde9b874cf79a36c5669a0787bf98cfda20981c950b970c960a95efa73492ffc5bc92b4184b91bb5b688e60e0038dcd842f8b84f8648a6184b888d77a3388d312c7874163cc866a2e3e85b5b92d857755e283ff60ca82ee540481f0b62881c6a8a580af0a93802ccc167fcf62217ea2c191
  | 5, 3 => 0xff279f43fe31e2dcfdff64f6fbdedb62fb5655fefb115ba8fa053d5ff9b4d14ff7f7daf9f6f65b19f50f1fd4f3caac54f36b039df333b5c6f32428fcf216f189f20c0af7f20b8adbf18a4c6df03b6dd7ef42c677edc32257ed7fbbadea9c6019ea902df2ea594295e9f63493e8ef705ae87fd4e2e75593cbe6a564bbe63cf5aae46cd8a6e4423a7ae4190d6be2c5a1fde174aa5bdf5e6fb5dee68deedd67e388dd0cc582db72e8f3da8abdb8da5796a7da4a37ffd878ff62d710d90cd5115174d3a7587cd2ac9724d1f17f51d02b7e42cfeca189cf90fb78ce4446c0cdf71ee9cdd357d9cdc5d776cd559a4fc956dd3ac4f174fec41e0c58c41d47bcc305114e
  | 5, 4 => 0xffe50da5
  | 6, 0 => 0x32d3405c32a2f01d31ac349430b117c62e71161b2dcf3e202cde55712c4f21532bf9d69a2b6546f32a7c12ed2995bf292815f0972726249d269d4de2269194f6266f74b725bdec562515df972497746b23423e9a22ae3d5a2200a8ef21e2c3d221c99be521c6893b205f4d0c1fc3c26e1f16380d1e69702e1e50a10f1e3bac671e2551cb1b9d70ea1b578f6c1b2ce8521ac2ffc51986eab11773a969162a946a15fb06b4151f252714f347781463a74f13f52d3d133b7c6413195c2512cc4e00113bf8670fc43c170f7cf7a40f7afd400e91fa400c5ebf740b26261c0ade54420aa74b430a03e2b5090f691808669b7e055409fa03732ac5019d2ee6001d64ce
  | 6, 1 => 0x6f67c6896ec079dc6d5a53076caf61d76bf2120f6ad94e756964aec267e51c19656abff26490fcc5648bc13a63f4caac62f7203662c36fa2619fc93160fc9c616009783e5e2e0e305d0a1a1c5cba21e25b4f406c5b35c6415ab7497958e6f25c58c267945836681f57e66fe5573d80645667333e5606e48855e50f08522a38b6519fbd254f6731104e94281c4c67d2ee4c17dab44ad7f59e4975830c48071dec47f6507147dfadaf47bdfd5c472e25f7466d415d4556a6e94523fb8544b7c79044686d62431deb01428d0354420b31764188c1e53fe406063fd137863e49a4933cd9093b3b1e5a1b399c815f3693b653364aa81e34b1055a3414ebf133d80d65
  | 6, 2 => 0xa7f9f41fa7efdf20a43b2752a252f922a2514dada18c6593a0d53b089ff48b659fd341cf9f6775559e13164a9db708499d5a4f729d4bf3ff9bf035089b1ae7ff98e3564c989ce8d7989598a59642d91395464249941bf36193efc7929398e024932c0ffa916f27169069c14a8f5b40ab8d14c11b8ce78f538a6184b889d7050f87cc21bc863508a885cb8e4585a091e584691f64840e858a839f2b3c80f7dc488033d1dc7f5dffb97f482aa17d809bfb7d2e058d7cfbddfb7cab4ef27c9da73d7b72526d78a547bc778f0ba9770f4e3f76bb6257764585d575ff193a75ad19717529471774767d95736c0bfb7308fdf9712ca5fc7016b4ff6f92c96d6f89a1c1
  | 6, 3 => 0xe6a1530fe5514195e4063d6fe402e0d9de17f42adc962f48dc6c9a6ddc45315ad8f0e129d8d3f1efd878ff62d8344ba8d7717f5dd6950074d55cb1a2d088ffa5ceef2316ce52c4facd39c9f0cba2ea2ccb3a316aca4ed952ca3a6bcec9ea7394c9b67325c6be44dac6bcc35fc69407d2c57b2755c522e6d0c4ba6a74c13b0927c078f1f2bf7000e0be42dadcbdf3e4bbbdd07f3bbd447109bce62531bbe2f450baa62ab4ba91efa4b9fd5ffdb9ac9224b8fccd3eb762f0afb70531b2b6ae09a1b53566ecb3b5db56b331484eb2b1ba1eb1ed5575b1546e71b0ad104ab066581eaf19960badfc96a0ade2fa2fabf7e5b9a9f20c42a99b710ca928e4a3a84eabcd
  | 6, 4 => 0xfed8b612fd9f3052fa9d9133f9818a2df9777f19f7af5776f72b4324f62828bdf609668af51082ecf5049981f414322bf1e8a254f071ae4cefbcd746eece15b8eebf4699eea19148ee63e078ee3af611ee22fab7ed7865d0ed2257f0ecfb3426eba9b53beba962fdeba23326eb523aece9ec75c7e9a3dbc4e9812080e8d692d6e8aa04dbe85a0ca1
  | 7, 0 => 0xe269044ad5d7a2ceceef2316c3e14ac6a78f08149dcd98c6974979bd8fd54a877f5dffb962f72036599be9b2569c8b90564c935634b0cb8f2c356191258c480e24f7b86721a8620b202fbf561f16380d1e29e5df090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2081c404020288080062082c1081202001922080020041400000028080e202208144040002840482409010000e1050018a2080030040908071010000210168902404000384110201101314c920440982404413048098201101000000006001440400214405a040901000000024218040400000005800310100000003
  | 1 => 0xed110480982051012100220240908404020188098242101240022024080c4041220480a0a409012444120280908404c1018808a0011010000210240882404000184140060882800c11020501c4040000001000208828008110409082404410088080001082324842020000000c060388080001082a040e202
  | 2 => 0xa1040019220400028408006288100006102001022040021040800208810000e102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40c102058a0c244080e182840608080
  | 5, 0 => 0x3c74e080c6cd19305471720208160454a13244001022406861e38682
  | 5, 1 => 0x4e213254c092964210e04488c31644541212e80206187c2021020110
  | 5, 2 => 0x48c08043a342002018b0862c13082a2142f5c443284ab562b10a94a8
  | 5, 3 => 0x6a8001a50d0f8850199994e4032a1058cb2307440438943214454127
  | 5, 4 => 0x20dd2aa6c08c9320952a44455d2a72e040852dd42b10d98882240108
  | 5, 5 => 0x40ecf9670ac42b20b88232260400782020466595203295d940409006
  | 5, 6 => 0x307480278b41233e7d4b366087066e08eb652f880426081087a849ba
  | 5, 7 => 0x8401130c2a02a10510105a5843b285d81f1220e82568830880c1f9e
  | 5, 8 => 0xb
  | 6, 0 => 0x8a6484460a18304a5010e4b05543050e1c38410980822022a04b8119
  | 6, 1 => 0x1d0d5022904cc0050c8138609441551e328822181d551822a0808caa
  | 6, 2 => 0x54c0cb06121741870552a0864dc1861012a8664caa040a11905052aa
  | 6, 3 => 0x3208419551969d10a48168118c82860a1c3290434043060aa5510102
  | 6, 4 => 0x32854218eaa02a1111502320a2023264402800842a4b0a04682aa082
  | 6, 5 => 0x5a4d42a046422a88aa0436010142820a22d880962558a4cc66110108
  | 6, 6 => 0xcb210210c012a585a03010c21401d08c99541a3c5050e3132666082
  | 6, 7 => 0x111d841901842d320813052b81028c66221890e2442c081428208840
  | 6, 8 => 0x5518246861152a3ab184652a8cc054c0c808c3a44281004488b0e142
  | 6, 9 => 0x183f
  | 7, 0 => 0x219041022a0865519081020208082045411504
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 6 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 7 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 106 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 106 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 74 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 74 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_15

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (16, 0), (32, 0), (1, 17), (3, 2), (18, 2), (34, 2), (3, 19), (8, 10), (9, 25), (11, 10), (42, 10), (11, 27), (16, 17), (16, 48), (18, 19), (18, 26), (18, 50), (24, 25), (24, 26), (24, 56), (32, 48), (33, 49), (34, 50), (35, 51), (40, 56), (41, 57), (42, 58), (43, 59)]
def r1sG : List Nat := [1, 8, 16, 32, 1, 3, 18, 34, 3, 8, 9, 11, 42, 11, 16, 16, 18, 18, 18, 24, 24, 24, 32, 33, 34, 35, 40, 41, 42, 43]
def r2sG : List Nat := [0, 0, 0, 0, 17, 2, 2, 2, 19, 10, 25, 10, 10, 27, 17, 48, 19, 26, 50, 25, 26, 56, 48, 49, 50, 51, 56, 57, 58, 59]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 2
  | 4 => 66
  | 5 => 83
  | 6 => 26
  | 7 => 8
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeaab968b24689fcb
  | 4, 0 => 0xec49911bec38b91de7bfb095e4f32b60dba76559d98eecdbd43eb0cfd3f2d5bad3d2b4bccf961dfbcceeb56cc7429d59bda48e12aad80889aac10853a9eb371ba043e0419eda78189c2cb37197ff41c59021c82b8fc3ba4a8db56a2c8c3af4488a4ee9f687183c08865131e9824c111081a422ce796aa28f775fbd25722514d26ff7089b6fbf92026a6775986938aba0644455c361fa906461049e2e5d6d0ecd57f339494c5d036946fd425b3fbccbfa3a92cfe43a8223a735b854ab32a9be982d9a88572961ad0325312b372283a48620a1814620a0218c1e3e37fa1d9ba8871cb94da91ac6b0361a8a6a4909e8fbf0060c69e6050601d6032d25a002efdeb9
  | 4, 1 => 0xf97b1bc5f5d2d888
  | 5, 0 => 0xd2818458d04b292ecc35ed04ca4b7ee0ba2966cab9cb58e9b64292e7b4896847b2527700b1e1ffb8af9b47faabf1f4b7a372412ea2ef6beba1675bc49f0898089e0f6ab89c2cb37199fea73a96d1b44d8e47fa868b8075d88b0c3ccd7dd329487cf28c117257cc0a7104e0fa69fcd477650ce12f649a6e83577d6852522d2c46521dd1e64f5abfe44f38c9d64bb2bb1845e81fde43747c59426059193f8460723e14e5ed3923de29303185772e9945362c3a817a2939aeca28c68400273090ac25d9a3bc24b0164621d0fa401fda77271e70ef321c5b30a61bea5b400e597c2e0a6cf9d70a24758308a07c4807e16f470742197305bb98c903968b7a0180ecfe
  | 5, 1 => 0xffb9fa82f6f6540bf497904ff1cc57f5f1b2acd0ede58412ec6cc189eaffb432e90cb67be885eda6e68a7051e185fd34e0ed3c85e0b5c94fdfbc592cd853a4a2d4c8a6f2d3f2d5bad39ea18e
  | 6, 0 => 0xdbe99e57a51f0c239fbf75b79c5f6aa98f147fce8b8e7110818506f17f60166a6e74fb2e6d7c1af8698bff11691564c2670c46a4632b7cc861acb03858a0e3d55642201951382f4b4a24687b4a002b7b342c142231a80ded2c4877812adb6a2a1bd3f69417ed22b1
  | 7, 0 => 0xe4fac21bdf9b2bafcf26aac2a967b509987c99cd9113e5437407ca1a5bafac8c
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303000000005050505f0f00000a0a0505f000f000f000f00c0c0c0c0c0c0c0cf0f0f0f0a0a0a0af0f00000f0f0000c000c0f0c000c0f
  | 0, 1 => 0xc0c0c0c0c080c08000000000050005c000c000c000c00000000f0000000ff0f0f000e0e0e00f0f00000a0a0000000000000000505f0f0f0f0f0a0f0a
  | 0, 2 => 0xc0c0c0c0c0d0c0d00f000f000f000f000000001010101f000f0f0f000f0a0000f0f00000f0ff0f0f0f0f0f0f0af0f0f0f0f0f0e0ef0f00000e0e0000
  | 0, 3 => 0x5000500303030303020302000000f0005000ff0f0f000f0a0f00f0f0f0f0e0a0e0af0f0f000f0f0f00f0f0f0f0f0f0a0af0f0f0f0e0e0e0e
  | 0, 4 => 0xf0f0c0c0e0e0c0cf0f0c000e0a0c00c0c0c0f0c0c0c0fc0c0c000c080c00f0f0f0f00000000a0a0a0a0a0a0a0a000000004040404c0c0f0f0c0c0e0e
  | 0, 5 => 0xf0f00000a0a000030300000303f0f0c0c0f0f0c0cf0f0f0f0f0e0f0ef0f00000f0a0000000000001050105c0c0c0c0c0c0c08000030301010303
  | 0, 6 => 0x5050000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1440cc20403
  | 4, 0, 0 => 0x9c047421b081409a3534648601420205740811ce408159540940d3404318e448204d444240440813ce408134c408b04442840c942011c64
  | 4, 0, 1 => 0xd64c64081125409c04d409c06448c102240844e146c2113408134e4084813460158640834df420134641074c64202055420205e40810dd4
  | 4, 0, 2 => 0x6044c6464a1074081115468134642021d340d319f465b04442034c640a604440815ce460204e408111746c268142023d3410d4c640844d54
  | 4, 0, 3 => 0x8112a42013c642020694044195464a10d4602593464a0d640810ce46c1106409a28d4202353448204f408112840a705641131a140834ce4
  | 4, 0, 4 => 0x482ac342180934
  | 5, 0, 0 => 0x8110d19480440c650810d64d4021808140810d619516020445602b41115808140450a70440d426840d3565808111480ad0435081103256c602044501808159086020435
  | 5, 0, 1 => 0x6020444d42701103500268135020440ee58c136231402020d340811033942b440d352020434d580840d35602044554008435346421034d4204435350029c111000835934
  | 5, 0, 2 => 0x4880810d4008111540010d6190204a107521808111421034ef501b08111020440d5568110319421034c650020437d1108110358da3624d400441c640180844d0064a1034
  | 5, 0, 3 => 0x2026810d48081ac35081283594060110640080811d0004319f4008043190268a1035b4110319480840d358c112589580440c650080813d19081107500110d19190440c65
  | 5, 0, 4 => 0x21074d2c20204350040d319020441d3508110331420441c650440d3195809a04450440c6c14009c0434202043395908110d564204359400441a14002043390204a10d5
  | 5, 0, 5 => 0x12081103500808135192020435
  | 6, 0, 0 => 0x2b4110358c110d89360230e2593501808110358c10e2593600008110d401908110350000810d6400204a10358da103893600268110350231221d358c11221d368c110388c600008110740000440c64
  | 6, 0, 1 => 0x808110350000840d340020440d350020440c6502368136258c11038ae600060204448ed103893602310d89350002020434
  | 7, 0, 0 => 0x2310389358c1103893600008110348ed0440e26023044362502304389658da0440e260230448875
  | 8, 0, 0 => 0x230440e25
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33e3187c03fc2460000080bc383e02cc1ce783fc03db900ff01133c039b9
  | 0, 1 => 0xcc00e680007c044c000e0003c001b9f01cf10000000000000080bff83fbb
  | 0, 2 => 0xcc1fe7903c7c1fd00e3081bff83fbbff00feefffffffffffff7f40070040
  | 0, 3 => 0xe00808cf8061b0f1f07f7c383e02ff00f6e7c3ffe46fffff7f7fc73df9
  | 0, 4 => 0xcc1ce7830003800cf1ce7e70003800ff004222a802d31001c0103fc73df9
  | 0, 5 => 0xff00f6e4cc0061bccffe793fff3ffb00e0000003fc246cc1ce780cf8c61f
  | 0, 6 => 0x3fc044
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x33a3107c0121aefffb7ffffc3a3e00cc5cef83fede510ffff94430123aef
  | 0, 1 => 0xcc5cec0000000efc048e80000000effffffc43fede51000006bbffffff10
  | 0, 2 => 0xcc5cefbc3c5c1ff0000003fc3a3e0000006bbffffff10ffffffc3fffe510
  | 0, 3 => 0x486800ce8c410000003bffffff10fffffc43fffff10ffff9443ffffff0
  | 0, 4 => 0xffffffc3fffff10cc5cefbf3173b00ff920002a89651000486b833173be0
  | 0, 5 => 0xfffffffc3ffffff0ffff944000000efcc5cec00000000f
  | 0, 6 => 0x120000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 3 => 1
  | 4 => 112
  | 5 => 179
  | 6 => 138
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa8782b0d
  | 4, 0 => 0x803a88857e0fdc047d08b18f7bf54489781c87e6777f74f776a6dd2a75913aa374b3ba1c73dddc7e731e1728718cfbef7104e0fa6d7c1af86c29b5186c2920a468a0ef1663f3be096224231e60e842475a75d6d25937e92258a0e3d5577219dd56da2b7b56c2f52d52fb00fd51382f4b4de348e74b899c04496a405f434591fc3d10c8f133314a39305846ad2ff23f6a2ded356529b3b47428c684002868c8fc2784471c2378e04d23633d292194f7f71e08333f1bd3f6941b9d99051ae5df711a1994e319acdf1c195dab2f17ed22b1145fdd0313e6aad91370cd4f120c857d0e8e35650e13b38c0d9870960d6c71f70d1dc15607f29f960678a4bb048b8875
  | 4, 1 => 0xfebee561fbb4b6f9fb8e590efa7f1a0df9558c97f0829c7cea026caae781d0aae6abf30ce58d28c9e0ed3c85ddeb00f7db153259d958e820d7cc4d34d4c8a6f2d0e6672dcc05ffb0caaa5560c71bf436c5a79c78c045ece6be57b292bdb22cccb9cb58e9b971bbbfb6e59de6b0aac9bfad79be4fabcd0584aa6ab14aa5ff60c7a51f0c23a307ea45a1b5f6f5a0a2b6c19f3e6eef9b94b91195533ebc934b98b492d211cf8d7b08018c022f038b5a491c8b0c3ccd833f87c1823d54ed818506f1
  | 5, 0 => 0x4f9065224ebdc6d84d4827ef4ccd95da4c0d69cb49832b28491febbd48fae8af47ce558e477f96db4640e45a42b32f564092ae943edf5eaf3e3da0e13c76e0b53ab4dadf3976dcfe3878af7b3774109634174692332ecc9a31f5b8f830df3fad2ef0e0822dcf362e2db6c4492c953fa62c89c29b29de22a22896ea29287364992838dc4827882bf826a5d79625c4961424c2bd76201cc9dc1f7b8c891f796e491f0661b31e3aea771dc6b6ef1b1d52d519add85019161a0b17ae8b781684fe02146a78a0141180dc13b7bd9c137ebfff11dfc48d103fbb0d0f0260ba0d2fb18e0c52fe7c09dc07a509960ca9086c2a99060652f6051cd0f8036086bf02ede60e
  | 5, 1 => 0xb63d98abb6394ae3b5881477b5021167b48f7014b3b99276b193496aafd8c89aab6cd3e9aaec8365a8ed7320a8177aa3a651a3e9a649b86da3c441b9a19c4ff99fe9a6e79fbf75b79ebb58bb9de57b1d9c7474ee9c5f6aa99bcfdca198bf8545987c99cd95a0f238959e140b92eae06a91715b769113e54390d61d418c022f038924c20787d2ceb7857244368518b70583e49bff833f87c1830dd19b80d95ff47ffdc81c7f8bf0f47c4219ce75913aa373c9e2be730d003172040ed96da8a4da6cb251d265c7d23f6563d76a642cb3c65dfb22e05d38e8d85bfb1fff5beafa3e5bafac8c5b794efd593aeeea5785f7115737b07a54c3358c535d3c9a5150c97b
  | 5, 2 => 0xfff80845fd7a6c6bfd69eca3fc82c4aafc7a450dfa7cb4c5f62cebb7f4bdb71cf3063824f0867fb7efb2378cee446652ece5e9e2eca5b5dbeb9d839ae995ac5ce879d8b1e6c346cfe53d0151e506fc96e4fac21bdf726459df1a24e7dcfe1e25dcb69428dae19e37dab2685ed89cc9e2d6faca54d69f743ed58cc063d52ef4b4d372cdcccf26aac2caaa5560c9460d8ec93965b5c6cb7667c67c138dc41ee009c2de4b43c23e5238c0b18940bfa5b2aabedb8059bda64d35bbc654b0bb295d48baddbbe0b7319056b66f1cc9
  | 6, 0 => 0x4ddcc4a94d0b67864c2eb47449b7bd9d495a244b45d96f5144c40fa444a5276d40f90cd13f6479383e7591563e70bac73dffed743dbf5c3b3d5622633d45a29b3c55fb053a4759ac3983e33f385ec8e53737502d34996d143483af6e32e1ee1c300df1952e201c4a2cc19fda2c72e1272b79399229dfe90328a53d0b20b341121f67255c1f65d2121ceee1c51ce6d9fe1c311d641c2b91e01a8e1e5619e3579419c45e5417a94e0315862d3b134e83c4132414d30fb6f6d10f0260ba0bbb60490b9921e20a625f7c093102920921c386090c821008b4e6c406e7db2b06be32c706a72c5f0657c9850620e99a02ba013b026b632d021a083001c0a8d1008d3f38
  | 6, 1 => 0xe17805f1e021f484df9b2bafde970eb3ddc13115dc502ae6d6572792d57ca830d579ca03d5747288d0b1d339cd463606c9f14586c3c051f7c1a9de74c0b515ecbfa5b2aabf67a6ecac8e07caa5a38837a15648f79d149ed0949eeb8492590b09912c7f73907948c58e3452658c46a2a78be91fc3895ee12088fba1b5880788e88715e09a81729c497ebb14a77c8c19e37b58681a795292f6774fc68e772c83777615086a752bb62673f2fc8a7361c2ea734caeea730a82927302874e70baf5a56daaec26696d0a135fa23d215f5742815f4421ba5d0e41fb5cf4d2525af908cd58f87f2158f1d00356132c0153660379533c5b15518fca97501b71054ee98b7b
  | 6, 2 => 0xff8168a2fd82032dfd7a6c6bfba20aa8fab971d8f6194ea3f61500dbeac8395de8c92918e2496314
  | 7, 0 => 0xff8168a2ebb17d13bb341e12b5f0be62a693b8829374a8b289a9dbc07d43f9b47a230fa478f12a1a771306256ecbae43638b81de4638bc0343cbfcf33d5622632bc84770104786800f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20014406c921081d8a40900424c12020000c2000602880c1407103a1440203000000068403881c0060881304852020801c4061230480ca007101848c5203841824044003880c0c071018000000662102400123048080407101b040a20282982404000000141407101800c11010010220081018800000000203881200
  | 1 => 0x800061020000c20e0021440c0007083800c91070001420e0031441c0020081800000020000000e0021041c0001081800851020000c2060002840c00070818080a20300014204c10188080c0710380000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x1c22cb1811810400472892071800050430000001020c2001
  | 4, 1 => 0x20c000a00320204145004304400f0c838c00700d002300
  | 4, 2 => 0xa0010ca0004401022840c01411c208a5012844c330a292
  | 4, 3 => 0x1030c000108a0031820881ca
  | 5, 0 => 0x1a78174411c58a6d51c30c30da6580c85c20d50c058c54b
  | 5, 1 => 0x6016c40840e181e28f0d405a0550435431947c35550db0c3
  | 5, 2 => 0x551070d52830221031db0ca5550c20cc1849230620c30c8
  | 5, 3 => 0xd50558db5552035430c41038665432251c67c308185a10c
  | 5, 4 => 0x55a01b0560c31c0043a085c30e10c82820c39c00e20c404a
  | 5, 5 => 0x1a620550555556c15425430c11c3
  | 6, 0 => 0xbafb6dc6982f9ae9e3b675e7c2fba0a69b6a82cadbaa09a0
  | 6, 1 => 0xc5b82c9adc6abb19e75efa74b15c730eccacaac830829bf0
  | 6, 2 => 0x9a9b3156c8310eab17c60ce88269b59e6cecb60ba6c678f1
  | 6, 3 => 0x8299ac823a606d5d6dce0c600f4b2ccec82f8e90f16f582d
  | 6, 4 => 0x9e0574d60b20b30
  | 7, 0 => 0x82bb20ad75ebb2b82baeb5ec5eb5d7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 4 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 5 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 6 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 7 => checkCutEntry dom_27 roots_27 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 66 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 66 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 83 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 83 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 26 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 26 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 8 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330033003300, 0, 8)] (by decide +kernel) (by decide +kernel) low_53

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (16, 0), (32, 0), (1, 5), (1, 17), (3, 2), (18, 2), (34, 2), (3, 7), (3, 19), (12, 4), (20, 4), (36, 4), (22, 6), (38, 6), (8, 10), (9, 13), (9, 25), (11, 10), (42, 10), (11, 15), (11, 27), (12, 13), (12, 14), (46, 14), (16, 17), (16, 48), (18, 19), (18, 26), (18, 50), (20, 21), (20, 52), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (24, 56), (28, 29), (28, 30), (28, 60), (32, 48), (33, 37), (33, 49), (34, 50), (35, 39), (35, 51), (36, 37), (36, 52), (38, 39), (38, 54), (40, 56), (41, 45), (41, 57), (42, 58), (43, 47), (43, 59), (44, 45), (44, 60), (46, 47), (46, 62)]
def r1sG : List Nat := [1, 8, 16, 32, 1, 1, 3, 18, 34, 3, 3, 12, 20, 36, 22, 38, 8, 9, 9, 11, 42, 11, 11, 12, 12, 46, 16, 16, 18, 18, 18, 20, 20, 22, 22, 22, 24, 24, 24, 28, 28, 28, 32, 33, 33, 34, 35, 35, 36, 36, 38, 38, 40, 41, 41, 42, 43, 43, 44, 44, 46, 46]
def r2sG : List Nat := [0, 0, 0, 0, 5, 17, 2, 2, 2, 7, 19, 4, 4, 4, 6, 6, 10, 13, 25, 10, 10, 15, 27, 13, 14, 14, 17, 48, 19, 26, 50, 21, 52, 23, 30, 54, 25, 26, 56, 29, 30, 60, 48, 37, 49, 50, 39, 51, 37, 52, 39, 54, 56, 45, 57, 58, 47, 59, 45, 60, 47, 62]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 67
  | 6 => 321
  | 7 => 320
  | 8 => 95
  | 9 => 15
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2732d3f3
  | 4, 0 => 0xd9ecf5e52587fe23
  | 5, 0 => 0xe5b19c8de37ed373e218d719d83a8b8ecf2b7d36ce0597e5ca6c97cfc388542cbbda57a5b665b3e0b54e9ce7b108068bab386b2ba8d7a420a7e7f468a4f70832a4880e8aa1f8af599e7c11669ca62b019955b43e96d091fd90c5947d8a20d7c983f4d18278c258fe7525271c6edd68e26c6bf6546a4db688698d7c8967f9253f631e14f962a938e65dd9b62a5c1f94685bbb765e54b429ce4f0f65ac4c1697694a594fe5487338be4708d92243b23e083ec6261c3ceb67c43ce20b8e388318d7308eb27b2512cf41247e11641d6c57c61bf3ee7a1b5ce8a81ac1b78318a377b716881423162a9d501129e3730b8cdb0e0a3da4300a05b9e8096e9b4201b814e9
  | 5, 1 => 0xfe1ef2edf32b1ddeeafff30f
  | 6, 0 => 0x3b6c5d693b5c89523accbe4f39a796d638adb7f63840ee7f3794d5c1377256c4369c47c335e67b2034539a9633f5e53b334bd10032c3533332a2fe00324b1cd1311f0a2130f4566f3094183d2f84be3a2cf493382ce72c902b48b0b529f9425f29b56a2128b9518428af1a30282f408d25465095253cb39123b1ae1c2366cd2c2219a1cb21a061852185979320613759201656691eb270131e81505a1dd5e5221d01517b1c831e821c7347631bfe65fa1935275418d4377116f5545715be00a71539e9c6151f6df21316f02d11cef72f10e179f410202fe90f38cb8a0e4e0a630c1504c30ab573ad04b3e23503bfd9c0037b7f580339d6100290a0d600ba78ce
  | 6, 1 => 0x75db713a73bea222736b60106f194c076e032b776de74dd86c723eb86aeab00b6aa82e2b6a3f759e68020d3b677b8f076755900467174c1466da8e5c66892ed8663ce075653482ce63e9f2876395e47663793600609142515ffa84fa5ff7d7505efb2db95ef7a2ef5cd963235c6197345c33e8be5bf8166458636bf2572716fd55d074675552de89548a757e523dfed251d72aa450b3ce7f50b043b54eec30c44eb790b04e9203e94e7e7bd64e4de2614db840d64cb19c2c492635e7490b9d3948c29bcd479a3833473e98f44562475543f5417c42e5dac0429af9d04224ddfd416f02d9411b548f40cae3c83ea38e6c3d7ac91e3d59a8d83c0f3f123c01971d
  | 6, 2 => 0xa0ae7d099f6419e29e9ea5f59e2838989dc417c69d8c12329ceb3f7b9ca42fe79b7b6a999b30a2c69b2e0c0b9b13c5cb9a73a1039a38b7b997f8164c9783ff359748617a95e59ab79514ba0f946d316b93e71c9b9357cffb933afa74924d7d39923bc2a891f686b6918c332e911cbaa890c65c13902f3d6d8f9087f18f7cb88c8f6df3628f0157148d26436c8c2c41c98a56979b89d4c73889bd982089260a3f884a9470875aca4f86afbbab85d2414e854adcc884ebeaa984df95188429217e8137b6d480f4b74e80057fdd7ff27a5c7e7afb4d7e65a4547e1d245a7cddd15e7c7518d17c473df57a1b27d478f6c73277ecd9f177b8fe90766f45bf7663cfa7
  | 6, 3 => 0xd118d196d0abc416d0754170d058a805cfe3fbc6cf4fb688cf444070cf30e4c0cdc97b4dcd083142cc7d0ee4ca72e033ca2e9f12c9c0c485c9843d94c8105f46c6b08f89c66b2865c581faa7c3f851dcc3ac09efc3a2adb9c3889ef4c3352449c31fe667c0a7db19c080aedfbfd543a7bdd354cdbda37bc8bcf8446abc2542ebbb0d4753ba789182ba6238afb9a3a007b95a8402b93ac450b8ba428fb7db9e82b739484bb6c905edb61400c7b55b4e7fb38911cbb237d4e7b1382a0fb0656cacb00787c6af0b6a2aaed6390faeb0e530ae146348abd3716cab3eb38faab23da7aa3867dbaa297164a7cca18da507e2e2a2b490a5a24fce0ba225d3e8a18259ae
  | 6, 4 => 0xff4d23b6fea1b87efc6e1473fc660f6bfb95016efa62ca77fa201632f8448aabf7cfd2ecf7bac485f69dc5fff5d7f55ef5b19320f59e0b0df584a0b0f56d7198f3d68929f374cf32f13dc959f13b9beff04e1eb4ef8cd4a9eeb9c76aee2b0e86ed355237ece0d81fecb05e4cec56d0c2ec4ef31dec3d7d36eabfc867ea842c7ce9984988e969db11e8a89106e7ea72ffe756abd3e70577a8e606b435e4e53945e49a5855e31ab314e2e03693e2c6f979e2b5927ce29e08e9e27c1889e1688f90e0726830de9b82ffde062158dd8b9faadd3cc9cedc1f658fda46c8e9d6bbede4d652f91bd5cc8caed58e81bed44a7b56d434b94fd421313cd16c018bd119f210
  | 6, 5 => 0xff82fb29
  | 7, 0 => 0x2e8d43b82e6c68262bed68c52af61e482a8b744429cf28f9283c9c4b26c045b625b1d9cf24deb01a24c2253822ed3636227d2b9e2212a5e521dc168d20cfd2a91fc469311f14d9b71ec106fc1eb8b8771dd645d51da9aa701ceb16e01bde7d8b1a6dd1431a69fe8419e674bb1927bffa18fc64d3184cd559177afc8d168f6a32163d5ab7162e958d153dfe3914c64409144fa77b12ece3f412d4145e1216ecdd11b89e5c1182c6e9113e1cae0fd2311f0f0b369b0ea810f30d16ec7b0bee4add0a05761f08b3f92a088d020b07e7365307d3ae4007a314cb06675ff60526467f050cdc22046b341a02f6bd74019fb52f019ba605017ed56f00ef6a9d00c3d761
  | 7, 1 => 0x605add075fae57ee5e06b7485de14e8e5cf888025a5f4638598f033458904433576b59ab574e334a57194a305604e29b553b8ad954d09d035498a88053e6805853c8d36d52b13d6252ae20a150d9319f50a390014f3530d54ef1d5f54cc3be474cad02654ba266b94b1c48d349ca78f449bfa0e8492fd24848d1eaf6485d3eb74695e5d2458174334493f6f843d2aced438ec766435e00ae4329f9a242c9bb7042496c59423d3c4e41f4fcb9407c91e13db2a2c53d7e53e83ca2e1bb3b60f10738f9f1d038372d073820348c37c10e6437b77bff377256c437462a7f37260ed736b1e541359c705f3571875b34a7e73e324bf99c31d3c6f330f90a0630b6f38d
  | 7, 2 => 0x96fa934b96e0d21495612cd3955a7cc094ee460f94d3183a9474261b94412ab3928215f691ae6a4590269b488b90331e89ee0a4089392e3088a4e8f2889972da8690f515862e5fd985625aa9844d2e458265678b8167be348113ac5680edd7b17e78efae7dbcf1097d6f894a7d157b327cddd15e7c7518d17b4fb6487b09e3c77a8570c379d5e14977c666a776b3daf8764d76d475acfccc7333b50672c7289e72c6e58472afb66c721bbd667130d0ec712d462270197dc36f6933316f0f06566e899a276e073fea6cdc20436ab9dd9c697fc20a695cba306806179a67eba764676966d966af526f637ea3ce63290d386318ee0662f7302762e007ba6121d3f7
  | 7, 3 => 0xc8047a66c66ef354c505a12dc2fe0cc2c2cf312ec18d607ac0ed0054bf8fc338be09149fbdaef969bc9562babbe5d340bbc07883ba3a7919ba24e09cb8a25620b88ec8b7b8506391b765a26ab73d5cbeb690e5aeb5627960b4ea33d8b4d71a95b47971a3b4367bb2b3b7fce1b3460140b2bbd8efb26f73fdb199bd15b02ea413b00e18b2aff9baf9aed9d31aae1bfba2aca94436ac2c6b59ac2c1e29aac45fc2aab8de38aa816580aa164caba90d5b2ea8bf4466a6bdcddda61d02e8a57ee11fa56dd629a496874da36f580da17ec228a0916e07a01086a99ff5c97f9f5be69f9e7accc59e5917389c6f382f9bf33b539be75a36995d02aa975cb90a972bb304
  | 7, 4 => 0xfef815ebfead7c1cfdc6b327fdc41fb9fc9c1365fa201632fa1a47aaf9e7fbb1f96ab830f8d63a48f84aa17ff75b3d8ef6dee745f6cffb88f4b1bbbcf2d6ebbff0ea082befc142ddeebccb9bed8e5ccaecc8d02fec6e8ee7ec4191a9ebbeff6dea2ee938e9e94aa7e82cf4dfe74d843be6442956e63c5efae3c270f2e3a96caee34e74c9e2d121b1e2199ef9e0b4305edc054a56db45d854daf593efdacf94ecd9b71962d90a8542d88225c5d7d682c4d770e5e0d6b5699bd5d850ecd552a614d49207edd478e301d3e6bbecd3ad9e47d2bd5fbbd2b65212d215ad7fd10c1a82d0eb8f21cf2de79dcd2bb73acc51631ccbfe3f51cb902735c98d7a58c849a3fa
  | 8, 0 => 0xb0b06ff8abb131efa9167547a811fe05a5c3c151a51431d7a304b7359e05792c9bce994c9b6ed163949b0abe91eda2fd907613238d452c7b8c0b847c89b75f9f88831a07859d96c684fccbd184e5599f824f20f6819ed664810644fc78e4f5a27515aaed71e3fb216e2c4cff6d7b8cdc6bc4a6676ad542766983d67d694eed6367712e0c67360e8c65fe76a06438425e5ebd6c475bf5441b55c46a995593a3e152b235144e2dd3f5497bcdb23cc117772d505d862cbd25fd2c1c5b082c1c17ee2a82788c296eb02d286438c027f3768b24c639ab2373bfe12140d9ce175be9b213b478a211f4d1ad0d4c5b2b0ad6bdf209703723031fab5e0314d35200f26ece
  | 8, 1 => 0xff0a3806fdf4a2a0fcb33318fc1eeddaf98cef47f8dc5f91f5f81425eb406b8feace13c6ea0c25f7e892c0b4e44b50b2e3e0a6aede33e284d5f72ec6d533aff5d3c303add15b5376cfe49c9cce1b7673cad7f953ca934f18c70cbdc8c66c1ee5c238e3d9be620e8cbdc06684bc4befdebbd7439fbaf4e799b22b6cb2
  | 9, 0 => 0xf61649e1dcc8f24bba47a138b749d50ab03b1c5fa42346308061f032575aab963ef2c9303e51fe3b3ba45360242a74e0167ebc1d154a76850ee8d64b
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000aaaa5555ff00ff00ff00ff00cccccccccccccccca0a0a0a0a0a0a0a0ffffffffaaaaaaaaffffa0a0ffffa0a0cc00ccffcc00ccff
  | 0, 1 => 0xffffffffffaaffaafffff0f0fffaf0f0ffffffffeeeeeeeeffffaaaaffffaaaa00000f0f00000f0ff0f0f0f0f0f0f0f0aaaaaaaaffaaffaa0000ffff0000ffff
  | 0, 2 => 0xffffffff00000000ffaaf0a0ffaaf0a0ccddccddccddccddaaaaaaaaaaaaaaaa3333333333333333fffff0f0fffff0f0aaaaaaaaeeeeeeee0000000055555555
  | 0, 3 => 0xffffffffeeaaeeaafffff0f0aaaaa0a0cc00cc00cc00cc0000ff00ff00ff00ff5555555500550055ffffffaaffffffaaeeaaeeaaeeaaeeaafffff0f0eeeee0e0
  | 0, 4 => 0xffffff00ffffff005555555555555555f0f0a0a0f5f5a0a0fffff0f0fafaf0f0cccccccccc88cc88ffaa0055ffaa0055f0f0f0f0f0f5f0f5aaaaaaaaaaffaaff
  | 0, 5 => 0xfffff0f0fefef0f0ccccccccccddccdd0000000055005500fffff0f0ffaaf0a00000000011111111cc00cc55cc00cc5500000000444444440000555500005555
  | 0, 6 => 0xeeeeeeeeeeeeeeeeffaaffaaffaaffaa33333333332233220000000000550055f0f0f0f0f1f1f1f1aaaaaaaabbbbbbbbcc88ccddcc88ccdd3322332233223322
  | 0, 7 => 0xcccccccccccccc88ffffffffffffaaaaffff0000aaaa0000f0f5f0f5f0f5f0f5ffff0055ffff0055f0f0f5f5f0f0f5f5ffaa0000ffaa0000cc88cc88cc88cc88
  | 0, 8 => 0x111111111111111100000055000000550000ffaa0000ffaa0055005500550055f0f0f0f0f5f5f5f5f0f0f0f0f0f0f5f5fffaf0f0fffaf0f0ffffccccffffcccc
  | 0, 9 => 0xf0f1f0f1f0f1f0f1ffffff00eeeeee00ffffff00ffaaff00f0f0f0f5f0f0f0f5ccccccffccccccff000000ff000000ffffffffffffffeeeeffff0000eeee0000
  | 0, 10 => 0xffffcccceeeecccccc55cc55cc55cc55aaaaaaaaffffaaaacccccc88cccccc88ffff0000ffaa0000fffff0f5fffff0f5ffffffffffffffaaccccccddccccccdd
  | 0, 11 => 0xffffeeeeffffeeeefffffff0fffffff0cccccccfcccccccfffeeffeeffeeffeeaaffaaaaaaffaaaafffffffffffffafaf0f5f0f0f0f5f0f0f0f0f1f1f0f0f1f1
  | 0, 12 => 0x55000000550000ffffaaaaffaaaaaa00000f0a00000f0af0f0f0f0f5f5f0f033333322333333220000000000005555fffffcfcfffffcfcccddccccccddcccc
  | 0, 13 => 0xff00ffffff00ffaa0000000011551155ffffcc00eeaacc00000000ff005500ff0000333311113333ffffaaaaeeeeaaaacccccc00cc88cc00ccccffffcccceeee
  | 0, 14 => 0xffaacc88ffaacc88fffffefefffffefe00001111000011110000000055550000ffffffffffeeffee00003333000033330011001100110011ffffffeeffffffee
  | 0, 15 => 0x30300000303fffffffafffffffa0000000f0000000ffffffafafffffafa0000ffff0000aaaaffeeccccffeecccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x41c00340c142034
  | 5, 0, 0 => 0x41d08440a7c1121815411e1810e282344861d51a0890c38a1c5043641478224309a8f1a0890c52e6890c32a3411818154b872c54a282181498b5241c29120a3c10e1811468218145a8214104885
  | 5, 0, 1 => 0xa2888820a5c605322d490c0a4c8282483029d51a4860520a5c38a009941071410da82241c2205043021c16a1c2a50841478218105a823c3029d50c1450428a0920c0871478224311a9744282145
  | 5, 0, 2 => 0x24302105aa3c12c1811411218155a921810e1051e4860420a0828a22214b8714a8a28c0a105905243029052a3c11218754907082482824e4861d5044829350a341120aa1410c0a745a974e486195
  | 5, 0, 3 => 0x47860526a0890c08d141070acd9282243022d52e1c53128a28209104141120a7542972414ca85243029d20a5c39628c146825e302a820e297205044821c50a08907082547822411428214110085
  | 5, 0, 4 => 0x920c0a4d41071400a2920a114105
  | 6, 0, 0 => 0x2e1db163a5186071410e1062e4821438a1878c0e2821060e1421416418012181421052e1db3c3a518bbb0e28e9462e1c2ba3a5189070a5082963e0828a28218385145082b62e69c8a70518b876e50e0b62e49b14262187820e28a356
  | 6, 0, 1 => 0x2e1c514611182c308504106041c2c2085187820e2822861e4838428418002241422852e4829d4c21810c7a1451d6181c50420b58782148ca086001c28a22414b8782d9c146044a00c0a1187820e29f946043038514ad9f3d0a28a136
  | 6, 0, 2 => 0x920a40514518b9a241ce9462e482948e2181070a297146046890c0a118bbc08522086241c21420b58b851454a0862ee450429198782581c21460e16194264181071474a3462e29c14111581120e14a2b6041c50438a189070850e106
  | 6, 0, 3 => 0x2e1c2cc08518685145041061a0890c0a1181071474a4a62e1db0a965187820e8421462e48214882181070a28a2b6044860708718b876c5098b6181c28a3a418b8778509c461e0890c0e118b871464a4a62e1c226382d8b920a74a286
  | 6, 0, 4 => 0xe2821420d18ba71464a0861e7c10714518b870a2a8146041c2b3085181070a28ea86241c29d28418b876d3c214605383851451814d0e28e9462ed851528218b920e509c460a28a1310418f824e1c51461a097870a518b870a28ca86
  | 6, 0, 5 => 0x4486070a7581058610a0867cf450428718b876d3021462e1c29d4c2d810c0e2822d6043028a26218b92181c2996041d08428d1868218145086049c51d28218b8a705220861e0865314118b9a7228a1362f483850851a8820e291946
  | 6, 0, 6 => 0x2ed855428218b8782d8a1362e1c2948e2d828a282082960e1450450418b926c74a0862e1de1529118bd20ed82146044838428b581120a5098861a08905282181070b0ca1362e1db0aa051810c0e2823461e0851d28218ba7241cea66
  | 6, 0, 7 => 0x1a086480a299f3d0a28e9462e30294262d8b870b61b9462e1db1670518b871474a4660478385284d8b87085220b62e48395291181120e10a3462e1db3c705183c30850e106055c38a28718bbb0e29c1462e1db0aac5183851412a906
  | 6, 0, 8 => 0x1a1c514384181070a2992b61e1c514264180170e2801452e1ee160851812724302846041451410ad8b871454a446041c50428d18504287041062e1c504b711878a08504106b40890c0a118b87b210a4462e483948e71890c0e142106
  | 6, 0, 9 => 0x3411218154b9a181c51962e483b628c18782182820863e1c28a28418b9a1474a0862e6890770518b920e16e9461e0890c0a118007141049050e1619d28418b871474a4562e6890c3a51a8820e28e9460490385284d8504282082d6
  | 6, 0, 10 => 0x41451410a5811a181c51d6041c28a96518682181c51c62e1db1d282d8b857810a0861e08607144d81070a5098b6057890c0a118b877874a446000890c0a4d478d043038a61e08707085186820e14a0b61a083856651810c1410e086
  | 6, 0, 11 => 0x44af8c0a11878d04483946041c2b328ad8b9a722aa146044821438218f82181c28a61a08c070a518b920e74a4460a28e9410418b87147534a6041e18428718b877228a3061e0890428218b878210a4460008f0c0a114b8a284e2086
  | 6, 0, 12 => 0x2e9c51d4c2181070a8421467a145042989810c0a28e8862e1c2ba284d8f82241c2946047838428718b9a7228e946058490c0a118bb67810a0862e3028a32218b871580a4461a0890728718b871550a4461e1c52328418782241ca136
  | 6, 0, 13 => 0x838a082546070b0c2106041c2c33a518b870a10a6562e49b3828218107141103461e0838a5c51810a085042d62e1db16284d8385c810a1062e4829928218782181c52362e1db0a298d8b8c0850e0b62e1db3c284d800248302845
  | 6, 0, 14 => 0x2e1c53829198b870af0a9462eec504299d81071450e2b6049038428718782241d19462e28a9488218b8782d8e946042821410d187820e28a2b62e482a62621810c7a1451360008605082d41277a28e946044829d28218782cc1c5046
  | 6, 0, 15 => 0x2e483852a518b870b3db9462e1db0429958002243021c52e49b9438218b8a291ce08618145041041810714b8a3461e08384282d800f044860452e28e941115811e0e14e946041c51426d18b870b6021460414568282186820e28a346
  | 6, 1, 0 => 0x2e9c60714658b8714e0a4561e1c51d28418905085041062e1db3c2a51811218142106041c28a29ad8ba72430e946181c28a26418682d41c28a6053438ad2518b920a509a861a30385144193871474a1062e3029d282d81070850e0b6
  | 6, 1, 1 => 0x2e1c55629118b870a64a0b6005c90c0a654b920ed8a946049c60714759f0f1a1c51462ed8514602181070a289a86241c2942641814d0e28a13604903853a5186820e1452862f4838429118b9a14e0a0861a483852841a882a6282146
  | 6, 1, 2 => 0x2e1c2a6262d9f1f0e1451462e1c515299d8782181c51d6041c29d282d8002243029d52e9c9073251810c0e161846041c28a29b98b877410a1c62e1db38282d816d0e145146041c52328d18b872c10a4462e1de38291181071410a6c6
  | 6, 1, 3 => 0x2e482263821810c7a2821c6181c28a20a58ba70e74a0b61a0851438218782145098862e1db0a2a51878d0428a08604486070a4d816f1410a0862e1c28a96998b877228a9461a0890c0e158127241ce9462e28e9488218b920ee0a446
  | 6, 1, 4 => 0x782241ce946
  | 7, 0, 0 => 0x86070a289b17341db0aa851cb92be3028428e00682181c28a600093871474a3002e1c53829118bf00ed850428e093920e1421472e1450429104397c2482842821c002181450410c5d3b61410a087041c5042870839725003850899c0174e1c51928c3c10c0e145047
  | 7, 0, 1 => 0x41c504287043801a089070a518b9a0ed851d28e00bb614509886e63c1071410a38f041c5042821cb870a29b94e4e5f09218142147003c1071474a3002e2822638218002241421410c5c3b61410a7171e089070a10a380041c2c308518bdf0a2821410e5d3870a10a0b7
  | 7, 0, 2 => 0x2f7838508505b802e1c294262d8b876c15e0428e0011e0e1421462eec3851410a3d11e0838a0851c0070a28a1052c5db0a085220871a0828a085043870a2821421d1c017241db1d28c0af8c0e14504705789070a10a3800448385284d80170f05b0428c5c6051474a087
  | 7, 0, 3 => 0x2e1c28a3250438d041c28a28addf020e1451426e5e00514dca087005c9042870433e1a083851451cb87145421488e5c38514dca757005c60508505b3e04145042821cb876c5828428e5c3b614509c472e9db391410a3970e15b84282dc0170e1454b28c083851474a107
  | 7, 0, 4 => 0x2e1c28a4c4c43802e4860428718b870a28a9488e5f0870a10a0b7041c28a0851a380041c28a28ad8ba7241c2b728e001240e1421462e9c38514523b800e28214384181070a28e9410e5dd876c282147003c38a085083170ed85382821c161241c28428e00b8514753086
  | 7, 0, 5 => 0x41de8514509b801e08607141180020e1421416c00002243028452e4a0076c10a3802e482b728218017341c51d28c00b85145238862e1db771410a3970e145044dc9cbf6241c28428e5cd120e1421472e9c38a085223800e2821420b58bdc0a29b9410e3c1400e282147
  | 7, 0, 6 => 0x3c1120e10a3170ed9c8a7051c0170e5828428c00b8714509c4605343851410a3974e3038a3a51cb876c28a9488e5c38514509a87005c3857810a3170fe1b0a0851cbde241c2b728e00b8a08522086005c9053a5043020e145042929c002181c50438c5c38a6e50e087
  | 7, 0, 7 => 0x5c3857410a3172430385284dc1270a2821410e00b870850e0b61e341071410a39780145044c21cb92be1c2b728e5fd120e14a137005c90c0a74a31734483b60851c002241c21438c1c28a085041072e483dc6c10a3800e1451d2841810c0e1450420e0828a08504797
  | 7, 0, 8 => 0x92083851410a397341db0a7051c78d041c28a28ef81071410a1c7005c3b62c10a3002e9c38a3a998002181c28a3ac3c1051410a0877c3c1071410a3974e483850899c0170ed9e0428c5c3dc722821472f849070adca38d049c3851451c1120e1421420e00b8c0e145196
  | 7, 0, 9 => 0x2f789070a1133802e483854c4d8b87141131c10e00b870adca0b600089070a74a317241c294262dcb920e14214f6e00b920a113086005db0a3a5043002e483b67051800218f428a08c001071410a2d6000828a284c431724d82842821c017241c29928c006820a28a086
  | 7, 0, 10 => 0x5c90508514302ae1c28a0851c1077a2821438e5c3b61410a727005d3920e74a3170e1450429d5cb92803028428e5c3b61474a447801c28a08508397349c38a3a51cb870a282148ce00b870a74a0b6005c38a2a522300041c50428d18b870a29b9494e5c3b614509887
  | 7, 0, 11 => 0x2e1c28a3a984380241c284284180029a1c50428c5c3851410a4572fc038514dca39734486050851e8820e1450428e5c3b61410a4672f849070a11338280303851411cba70a29b9410e5c38a0850e2877c083851474a3802e483b7287180170e28a4738c006070a282106
  | 7, 0, 12 => 0x4686070a2823820ef428a3a51cb876c1421416e5c3857810a4471e093871410a38d0e145042841c112801c28428e00b876c28a3062e486070850e3970e1453729c5cbc06c2821410e00b9a0e29c1462e1db3914509b9734145042821cbfa241c21438e001070a282286
  | 7, 0, 13 => 0x2e1c504291043800428214382180170e28e9488c5ee361410a087003c10a08504317241c2842911cb876c282148ae5c3851474a2872e1c28a089a53be0e145042841c002243038508c5c385145238872e9c9076c10a397801c284282dc0170e1422616c5c3b614542147
  | 7, 0, 14 => 0x2e3028a284c43970ed9e042911cbbb0e2821488e5cd076c28a1372fe89070a74a3970ed828a2a51c00d041c51438c00b926c10a0862e4838428705b97257c3850851c00f041c51426c3410c0e1450472ff09070a10a397be145372821c00f1a0838a28c5cd361410a087
  | 7, 0, 15 => 0xf9e851410a3002e1c51d292981070a28214c4e5c9076c10a447041c28a284c838d04483850851c7820e2821468e5d38514113087007c1070a28a31724303853a51cbde241db0428e00b920ed8a13604145042820839734e428a0851e48d041c28a28e00b920e1131c6
  | 7, 1, 0 => 0x2f849076c10a38f041e98a0851cb920e14214fae5c9070a74a0b72e1e0b60a10a3802e1452626218b92801c2b728e5cd36722821472e1dc8a08522380041451d282181277a1450428e5c38a085226777c089070a10a3802ed853828218bfc241db0428e00b851464a086
  | 7, 1, 1 => 0x5c3851454a3020e1450428adc01714dca1c10c083851410a7272e1450428222b802e9c51d282180070b0c21420c001570e1451462e1db0a705223970ed851d2821cbc00e2821488e00b920e14ea66041c28a284c43f31a083851451c00f041c52328c341070a28a087
  | 7, 1, 2 => 0x5c907085223000a2821410418b920adc21410e3c3851410a1072e1db0a08525397bc482842821cb9a0e2821488e00b920a5098862e1ee0a085223802e48385291d80170ed821416c5fb120e15b9472e9c90c0a10a3802e1de0429118b920f702b728e9c3851410a107
  | 7, 1, 3 => 0x5cd391410a35a04483850851c682801c28a28e5cd0c0e28e9471a083c80a28a3802e1db0a2a518bde243028428e5c3b67228e947005c90c0a509b0280145042821cbdf0e29b9438e5c60a0850e087049c6070a2823800e145142641800d0e1451420c5db0a08504457
  | 8, 0, 0 => 0x1070a28a136005c9076c14214700006820e145146005c9070a10a0b72e683b60a28214800001051410a086003c1070a28214700093870a282147005e0070a282267005c90c0e1421472e686070a282148005fd120e1421472e1db390a2821480000b871410a4460000b920e14e946005c28a6e10a087
  | 8, 0, 1 => 0x5c3dc6c2821472e1c28a6e10a08800007820e282146005c385145098872e9c6070a2821480000b851474a086005e0076c2821470000b8514dca086005cd070a282147005c3b672282147005d3870a29b9470000b8a0850e086005c3b61410a087005c9400e1421470000b920e1422660000b876c28e946
  | 8, 0, 2 => 0x1070a28e946005e0051410a0870000b85141130860000b876c29c146005db051410a0870000b870a28c9462f7c6070a282148005d3870a28226700083851410a107005c6070a28a1370000b920ed82146005c3851410a727005ef870a29b947005c6051410a087005cd076c28214700001071410a1c6
  | 8, 0, 3 => 0x5c6071410a1c70000b921814214600003851410a106005c9070adc2147005ef120e1421470000b920e14a136005c38a0850e0870000b920a10a0862f7e0070a2821480000b8714dca1c60000ba70e28e946005d3920e1421472e1db051410a4482e693870a2821480000b870a29313600083851410a087
  | 8, 0, 4 => 0x5c3b61410a44700341070a2821470000b870a10a0b6005c6070a28e9470000b876c28a1360000b87141131c600001120e1421460000bb61410a086005ef870a282147005c3851474a087005c3851410a447005f0920e142147000010c0e145046005c38514dca087005d3876c282147000a0070a282147
  | 8, 0, 5 => 0x5c3851410a2870000b85145098860000b920e15b9460000b870a28a4762f006070a28214800083bd0a282147005c3dc0a29b947005c38514113087005d3851410a0870000b870a28ea662e1db051410a088005e0070a29b9470000b920e10a1c600f81070a282147005c3851410a4a7
  | 9, 0, 0 => 0x2e1c504287180020e1450428c5c38514dc2147005c38514509b002e1450428218ba70e1450428e00b876c282146005c9070a10a317801c28a0851c0170e145044cc5c3b60a2821472e303851410a3970e145042821c0170e1451d28c00b870a29b946
  | 10, 0, 0 => 0xb870a282146
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff0014210000000001810802ffc00fc00ffc200b38ce00e7278c7c00000000000000003ffffc00027ea77900000ffff001421338ffc000278a779
  | 0, 1 => 0xffffffc00ffebdefc0f03ff8380f800fffff039c9fb9fe4360dbfffc6e56f50fc3f00001fc1defc0f038f8380f8000d836fc007bc39cfffffc0003ffaf7b
  | 0, 2 => 0xfffff00008428423c0003f003800800ce3f903ff9e3df30360d800006e067131cc7fc6361ce0ffc0f03ffff80f8840d836039c1b91bc400003fffd815886
  | 0, 3 => 0xfffff00009fa9de7c0f00000200a000ce00000009e0000000ffc0ffc00f7fdf27c903ff843c633ff0dbffffff5ef7cf83600009f819c7c0f000e7200e080
  | 0, 4 => 0xffc00ffffffd621bc9f27ffff91f98e00000ffff0014213c0f038f8380f800ce33800009e21d0000f27f00000a108f03c0e3ffe03e210360d80ffc6e56f5
  | 0, 5 => 0xf03c0e3fce03e20338ce00ffe78d7c400000fc00604200bc0f03f00380a80000000fc63604601b38f24000278a10800000039c0010203c9f24000391a90a
  | 0, 6 => 0xcfb3e039c9fb1fc7ff0dbf003ff0e7331cc7fc0061ca0ec000000ffc005084f03c0ffe3e07e018360dbf18def1e77ce3f900009e29d20c701bf001870833
  | 0, 7 => 0xce338039c9e31f03ffffffffe7ef7fd0000000000000003c0f278fff80f98c003c9ffff003c633c9f278f8391f90a00000fc000000003380c00002780640
  | 0, 8 => 0x304c1fc63604e03800f24000000a108ffc360000ffc39cc00f240ffc00f18cf03c0ffffe07e21bc0f038f8381f802f03c0ffe0e03e00338ce3fffe78d7c4
  | 0, 9 => 0xf03c1e3e3e03e033ff0000e727e4080ffc00fc00ffc200bc0f278f8380f908ce3ff039c9e39fe400ffc000000a779fffffffff9fbdff4000000e70004080
  | 0, 10 => 0xce338039c9e31f0338f240ffe78f18c0d836ffff1b95bd7380c00e727846c000000fc000000003c0f27ffff80f98cffffffffffffffff38fe40e7278e7c8
  | 0, 11 => 0xcfb3effff9fb5fd7fff03fffffff886ce33f039c9e31fe7ffcfbfe73ffcff30d83603ff1b95bd7ffffffffffefffdf03c0e3ffe03e213c1f078f8381f80a
  | 0, 12 => 0x3ff0014210360dbf0006e06710fc3600001fc19cfc0f03ffff80f88431c06fc6361c60dc000000001810802fe3f8fffffe3ff1338ce00ffe78d7c4
  | 0, 13 => 0xffffffc00ffebdec00003fffd815886ce00000009e0000000ffc0ffc00f7fd31cc7fc6361ce0fc360d80e706e46f1ce00000009e00003ffffc0e727ee7f9
  | 0, 14 => 0xce030fc009e01903feffbfffffefff5304c10000604a02800003fffc005084fffffff9cfffbfecc731c000187283b000c10063000c033ffcfbffffffdff7
  | 0, 15 => 0x1c07000001c00effffdbfffffffef70003f00000001de7f6fdbffffeefef5fffff00009fa9de738ce3fe7278c7c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab6adffff1101082adab6dbdf5dfdefffc00fd08ffc000338ce12e7379c7c05495220a02880843ffffedbdce60630fffffffff39818c338549242379fbdf
  | 0, 1 => 0xfffffffffffc18c3fffffffffe6fe30ffffffffffff1fc3ffffffffce60630000000000064073fd2f4b8f83a2fa105d9766dadffc18c1525480003bbfbdf
  | 0, 2 => 0xfffff92520000003ff5dbf6b7e60630ce3b94bdede7ff3d765d89294e6063031cc7b463218e0fffffffffffe6fe305d9766dadfff1fc000001242319f9cf
  | 0, 3 => 0xfffffffffffc18c3ffffedbdce60630ce0004908de4000000ffc0bdc00ffffa26899252003e73ffffffffffff0630df9766dadffc18c3fffffffffe6c630
  | 0, 4 => 0xffeadffffffc108289a276d6b19f9cff4bd2ebe82880843fffffdfdfe6fe30ce3384b9cde41802ad093f6b444fdeff4bd2e3e0e8bef7d765d89294e6ffff
  | 0, 5 => 0xffffffffff9bf8c338ce12e7379ffcf000004908c640003fffffffffe60630000000000000e03f38001242379f9cf000004908c67070000000000319f9cf
  | 0, 6 => 0xdfb7e6fbdfff1fc3ff5dbf6b7ff063031cc7b46321800c000000000000f9cff4bd2e3e0e8be87d765d89294e63e3fce130498cde7ff3cc711ad084860030
  | 0, 7 => 0xce3384b9cde41803ffffffffce60630ab6adb6f71101083d2f6f8fcba2fbdfab6adffff113f7bfd2f4b8f83bbfbdfab424fdad1101083384c12633790600
  | 0, 8 => 0x204819042000e03c00000000000f9cf549520000eec084000a24094800f9cff4bd2ebe8eefef7fd2f4b8f83bbfbdfffff6ffedf9bf8c3bdef7ffff7dc7e0
  | 0, 9 => 0xf4bd3e3e2e8be87fffab7ffffff0420ffeadffffffc1083d2f4b8f83a2fbdfce37a4b9cde7ff7c00548000000fbdfffffffffffff1fc2adab7fffc440420
  | 0, 10 => 0xef7bdffffdf71f8338a252d6b79f9cf5d9766dad39818c338ce12e73790600ab6adffff1101083fffffffffe6fffffffffffffffc18c338ce12e7379ffcf
  | 0, 11 => 0xffffffffffff1fc3ffffffffffffe30ce3384b9cde71f3fffdfbfef7ffc7f05dbff26f739818c3fffffffffe6fe30f4bdbe3f2e8be843d2f4b8f83a2fa1f
  | 0, 12 => 0x28902520000003ffffffffce606300000000000640003d2f4bafa3a2fa1031cc7b46321800c000000000319f9cfffffffffffffffc338ee52f7b79c7c0
  | 0, 13 => 0xffd52fd08ffc084000000000000f9cfef6adffffdf4108000548000000fbdf108420000208e07fffffffffce60630ce2284b9cde410037ade92e73fbc7d0
  | 0, 14 => 0xef534fdaddf41883ffffffffffffff0000000000000e03c000012420000000ffffffffffff1fc042108000082381f000810042000e03ffffffffffffc7f0
  | 0, 15 => 0x3fffffffffffffe30000000000000073ffffffffffe6fe305495200002880843bdcf3fef77dc7e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 126 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 126 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 126 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 126 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 21
  | 5 => 281
  | 6 => 1677
  | 7 => 2555
  | 8 => 710
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf210cab4ea6a5339e8f1e9ede7bfb2f6e5a1732add1e2b5cb07ccee6a538870188d85318718609fd6b7a0cd969a426746653afb161392b5060aed85450f2ccf545c054713bdb64552ad7b19d28b971d109e00701
  | 5, 0 => 0x393abe2d354053dd350a6bc833b64e7130a8bcdd2fcd75402f8473d42e0070fb2a99bd9829a1db7329a1cd342830dae0280ce49027dd2c9625b77f29247a13cb243ca125241b80df22ce6fda221e615921e7572b212d9aa120696edd2015ce9c1f15bcb91e342ecb1e122e461c5e48661ad2fde9192454b818c32b0417e0e22817bd0791170614ec1646964114cde6221322f3311144509310ba9b750f2610c70ef118940aae9e510a3597e80a06625808d8b7ec08d11acd08c6cd9408c38581085f288b07cab9c20772830006a88dc8060216a10588412904daf24f0474f0e004220c3d039a43360344f68902b7885d00e1a1f8004aa4900049cc7300130daa
  | 5, 1 => 0x7040b2906fd565a46f44f20e6e7347246dbcd7296dac787c6d2b078a6badc2b06aeaf9856abcc788695f32b9692d095c68b6e4b567f98edb66c757e4668f785364defc61644599486336f0d8630915fc5fb89f395f39be1b5e8a2ea15e4c3a9c5c6beed55bbf61945a807a29582c90cf57f0c98f56f173a455488fe354a052cc5248d83b5199ec085025c4675010c56a500f68694fb1605e4f4e8d594e52660b4e17680b4cc04ea74c6eecaf4c4e89cb4b639fc74a57bc7d48599ba547ba4a6a473a0ae444ead564446d187944698daf43d2aced4361cb1a424b4de341cb7ae73f2543f93c8b34f03c7602853c7277bb3b92750a3b4c4d853a5437ef399af101
  | 5, 2 => 0xa9e1be6ea91d6102a9149879a8f9427ba8e8a51ea80bf103a769b320a46553cfa3b9e957a386234ca26a2f2aa11d82859f7c1a969e9d76899d56a3789d42bc939b2de3279a7319369a062cb598f44eed98b317f397f8164c97b851739598111694849b5b91455c2c8fd84d4e8e4824828b452fd2894e463888e7abef88267b65875aca4f871d7f3986f4446e8671bd9a84d604a2837a6dbe833602868323387683010a5d823d42a081a7cebd80eef3b0802f65717fe58bc37fc50ef67efd2e7a7e0a39817cdeeeae7cb2efa87c25b5c27c12cfc17bd692167b3eec927aec87e877ee75cf77dd27fd7736634e7724f63376c8f54e752e8c1e72d7d97271186fa2
  | 5, 3 => 0xe3935cc1e302cf9ae256d975e124a27edf8d0aa8df0662b2de7c9c8cdd91d38fdd1e2b5cdcfdcff5db0ff5cdda36a739d9a22598d6831ae4d5145090d490f9bbd3f72a3ed39bf38dd318dfd9d318a8c9d310cb24d1460483ce71a15ece2614e8cdc74fafcd63d0dfca8f56dbca0c4315c9dc8b1bc82a6797c7ee0349c69d47f2c4cdce5fc4c7f95fc38aca52c2fd8a6ac2af8e93c2152d21c197557ec108a0f0bff6ed55bca6a819bc8ad01cbc5059c5bc2dd8a4bb0d4753bb067476bae30943b9bc6616b939e8f7b8d7514eb7a74e86b5f2bcc7b52251b6b3ac8739b30411eab1da2bbfb0f07719b0db2604b046159baed2374dac05c0ddaaba29e3a9e78111
  | 5, 4 => 0xff960f78ff7a326ffdbec019fd912b35fc7fd8aefc00b321fba0804dfb2f6be8f9f28eabf888daedf3eec68df3afecbaf2050225f194d684f09e4fcaf059251df05535b6f0275e6deb75ba3cea9cb232ea81b1c7e8304879e77c50d5e63322c7e4f4e5e9
  | 6, 0 => 0x7a314cb07a026d40791aab0077e2e14070da90e06e7de0f06a4e083069d73290692e4460685b121065bdc610657e887062dddd505e871ef05c0b75705be82cd05b364890535287a052cc49105214195051784de0502fa2d04e9f40004d5d03704a2bbfb0479d227046b827704519bd7044b73d70432cb0f041d951203e713f203d7daf603aceee7037391d303479b30031fab5e031cac040314d352030c682903079ead030712e302d371ec026fbc4202519e38024ebd9b01fbbf9501d5eada0197f1b601886a1f017880300168677b016047e2015d1969012fa94a012bd68b01295b6401056f4700e4a98700baec1000b4bbbb00919cf5007ca93f000b64a9
  | 6, 1 => 0x139fc0db139e0aae12b2322a12af40cc12948a211240035a122f03d911c2862711bff3ac11bfc98b11b9230c11b347271121a8c810ff56e310dc126d10d0a86010910100103c59990fd0f8420fa6735a0f2bded50ed8498c0ea810f30e689a960e6271b70dbba4b40da19cf10da05ad60d98b2ee0d66a1320d5c6fac0d275f760d19c0ea0cf8dc790c57eb4f0c4a12290c3406360c0ac29a0be7be490bb2f52f0ba3797f0ba088210b835d250b136b990ab789220a7a72330a5e1fd10a48b42c0a43bae50a3b0fe90a3105460a061e7509c1ac88099b764a0998bb54090a784008d72b5008c89a8c0832773007def80507ddea3307c2d97207af95db07a5bb9a
  | 6, 2 => 0x1e14173f1de7f2e51da917c71d5419e31d00d6b81cf699eb1cf647361ceb16e01ceaf8a81cce35eb1c5e48661c43f4eb1c335f621bf448a61bea8fe61bcb04461b6fde2d1b2e32f91ac48ee41ab5a35c1aacc3591aa3f2cf19c0ab4d19b04f98198e9dca19840af0195bbb341955a66a194f3bcf193332f4190dd1a318f04f9318defe75188faede188e838d18781783181fb02017f46cef17eba91417e3beda17b2770517aa707317a25d74179418b5178b6ae217537c0c172a4cc11714c91316a99d8e16a90c6a1699e6f11689586e166af4c615c58c0c15843832154a7685153d6238152e402d14e69ad114adea3614ab7ebc146b77e21451e6b113a61353
  | 6, 3 => 0x2a68a0fb2a5f333b2a536eb02a46c5772a402ac529f4353229924c75291f3a2928b689b028b34c75288a82df286438c0282de054280fbe1727faae99276fd013273afd81271af02026e3dbb72690da6426883168267805c3264b52d525f8ef3d25f56473259ae1112579b25c2567ef3b24e05bda24979b832469551e24402bef2416f48b23de5d2323d724a72389db232373bfe122c3cf3a22837401226196f22222c90e2212769c2202f18c21ee855221cda053217a6282216eb1d72149c371208533f42075b1d71f953f3e1f946bae1f694d181f3835051ebd85ec1eb8b8771e8c28661e7954061e6234b71e48f0381e342ecb1e2b0a451e1b19a81e18577c
  | 6, 4 => 0x3309d177330646ad3300dbe132f3dbd032efbe9632e7554d32aeb23c325909af3207d8f631cae27131ae6e353196304d3150943f3143a839313d3722312e201d31192b2a3110c1c030e806e130c2e3c5309a1fd63055d56c303f5a7a302091772ff246752ff1aa4f2fed5c022fd14e052fb07b5d2f7bed232f4544b42f3492612f1e76c22ef5ccf72ed7c2752ece4bf82ecc932e2eb560432e8946602e4ec4952e49b62c2deaa8772d57bdd92d40f8012d0036f62ceb27782cac53612c7bbb0b2c7ad38d2c2d091d2c25ca2a2c1c5b082c1c17ee2c0e2a6d2be97c972bdaf9a22b694f542b0d94852ab3f7ee2aa63b592a9f796c2a8e2df22a85323e2a82788c
  | 6, 5 => 0x3d84207b3d7e53e83d61912b3d6089e83d5352743d36ac1b3d24cca43ceafe1b3cdd446b3cc6baa23cc117773c8b34f03c837b383c3959963bde909c3bc0b3223ba6b3e93b92750a3b8c215c3b82477c3b7556763af764db3ad06f2f3ab9b4553aa8585f3a6d29643a5f07f13a43df113a2e30c239f917d439d81f7339adc2d13963632039599119393abe2d39266e4d38fc6dc638d6c4cc389acdea387b52bb385916843840534037cd10c8376568083747122336d68a1836962cc936928698363a5f0b35d5f78a35c57b97358a59e03574c605355199df351c8c79349fe60f3497268b34941efc340f1a05340c19b633d7788933bcb849335c499e3338c9b0
  | 6, 6 => 0x478894f6477165de476b8faa472776d5471b9ef5471a0859470a7b86465f99d745f2805e45f0102a45eef594458dd7734579ccc245408e84453d9d26452042ae451704da450f58a344c88f4f444564c644415a0b442ae2a3441320de43d55a2e43d0b5c843ba600943b524c8436f97a74363c3504341e1a34329f9a243227f3342ee7acf424195f5423af0bd419c0fa64180aa9a417218d64152a00b408288c2406849c4405adc863fc183af3fb19a443f97f3793f50e12c3f357bf63f17f39c3ec8cab73ec6dcdd3eb6d1e93e93cb723e8a54373e6940623e67f0b13e54b4253e4e195c3e41717c3e3fd1003e3383d43e022ef33df40a213de34a7b3daf7eb4
  | 6, 7 => 0x5552427b554b722e54ec907454cf9f125456e32e5424730a53c84ba0539df84a5326c70552eb198852b5903052ae20a1527ca5825238a3625201cbb851e89ebf51cd96ac519f80d0517bb5a35176574e514ff9065139febb5136c84351306bd2509d93e450129db94fe7be3c4f6b3f0c4eca35884ead7f6b4e6820604e43f82d4e2b3ee04e11a7c94df8ac9f4df7b0404d482a834cfb808c4ccc1a7e4cc3d6cf4c40f73d4c3316094c23152a4bf3d1554b758a6a4b0f26464af169d84ae1549c4aceabe24a91c6934a8f0fb74a7de97d4a294b244a0e188449c4620649c2417449b9082e49b4cd914937da1f489c83da485366cd4851f27a4841727047e54b91
  | 6, 8 => 0x5e25ca235dfadda25dcc3bde5dc68c4b5d80133e5d6c71605d6698645d21ee295d06ecaf5cfc81f05ce3ab585c7730a15c58f9485c186fa45bf5441b5be80f765bcd4b8f5bbf61945bb3e2b55b7c128b5b6598615b52a4875b188fba5acd6d245ac2c64c5a90d7cb5a71a5045a6b7ab35a5c95b85a4357685a2fa21759c892e0599b5cd959952c84597938305975027c595d5d225945eaf0585a9af1583e295157f2a8f357ef1e2957bdf83c57a97b625786b7c2577e3af15769e55857634c8f573a2d5e5738c8965736357b57318a0e56a4b3c25687184b566a08425628c16d5603b06c55ff67b555f5376855e3f0b255d6391655d0de5d5593a3e155857346
  | 6, 9 => 0x67d0eb4d6768cb75670b19bb669c157d668597166661db66664711fb663318ab661467a165fe76a065bfa74d6563860d653ac7b564eb336364ca4e0864c1d94a649365f86492c07b64769b4a64653469645c7ddc645053276445fa1e642b18446422abad6405194163c158d2637ea3ce6336f0d8631b80b26311760f62fa6cc462f6c8216272b55f6271f2d361f4c43161eae90961d113ad61aeafcf617a335e61716287615790ef61483cab6134e72a611f8b66606c15cd606148f3603ebfe65fe61a335fc84ed85f8d62285f640bda5f5bf3925f3c4d2a5f3951235f12a3695f0dbe8e5ed6be5b5ecf409a5eca65375ea128205e95706d5e4c3a9c5e37af42
  | 6, 10 => 0x704175f17041163f703f35117037a099702260076fd46fe16fcf62b46f5d72906f2dc9df6ee1fba66ecc90886ec7f6d76e9dc2dc6e8244c16e6bc12b6e3cfb146e2c4cff6e13b8366dc43f6a6dc40b316da0f54a6d5d01e86d58b9b46cf037e06cb977516cb5921b6caf6b636ca35bb26c83f91e6c7ab52f6c2432b06c02dfd56bf9ec0e6bd182e66ba281866ba23e6c6b99a2736b96581c6b78c8386b6742ad6b45defb6b3527e86b25c9426aef75d26abed57e6a851be66a84b17b6a7c88d86a73cc846a53feec6a22dc4569ffb87d69b2522969a24dc1699e157a69904ec9697fc20a694eed63693515d26886e4236885da2f68801b32685d29df680bf991
  | 6, 11 => 0x78ff014878edf63178ad64d478868d047844fa8577f3756077a60ff377790237776db15b772c7e707714481e76c863ae76c334637697bbed76348aac761ad08f75d6af827590fd6c75847c24756c7eaf75602dd9750ce6fe7505ca2874e42a6674cb00af74c0dcac74afadf574ab750f747b511b745ba6e074413adc74280e1f741d961173ce235973c44ac673b86fb6739b787f739614257373658e7372bda0735afad173301cac732a7544730f3ed072d132f0729dd9df72916e2972830bc0727de616727c53a1726a27b3724d4ca17230b96d71e6994a71d2bb8471c9213171bf6f3e7130d0ec7127a36f70b4eac570b2d3a570afe24770af9fcf704a0485
  | 6, 12 => 0x83779142836d1b308355f6a0832b89a082c1554c82b182eb823d0f9d8207a23c81db97eb819ed664816af3a8811692658109d5878102d9ba809cb4ee808da3be806e06f9804e1b71804992a2802c91d27ff33c727fe2152a7fa1636c7f707bdf7f43661c7f2504447ea28cb67e7b59927e6aa27f7e0cfe3b7ded2eb47de740117dd0dc6d7d9351b47d7706987d709e4b7ccea3ca7cc872687cac08357c6ee6847c62d6327c52bcd47c2cfebf7c2304da7c1a236a7bfee9b27bf38c1a7bd9b95a7b986fa07b97c8957b7b65bc7b35fe227b1c1e097b17b0a87b0178337af396647aec87e87adbb84d7aa4ccd07a4502fa7a392def79bb798e791de19e791d3d57
  | 6, 13 => 0x8b3ec48e8b37da298b1c625c8ab3a00f8aacf4dc8aa06f3d8a6376c68a3146398a22a4858a0e90e689dedf7989dd7af189c5dc2d89abe34a8998ca07892b90ec89199a5d889f4f27888a453688831a078879ac5388694276885c5dec8847f3df8825b57d87fee78b87ad03f787aaefaf87954eb68780365b8753460e872b1f85872a26f58701f51386f441bb86d3afd586d25eb0867b1097865b6c87863ad49a860b6a7a85f0b34885e0a7bf85c6576085c559d98571e1218567b43f855b4456852c0eae851f2d3a84fccbd184f60fd184ee9b3684e5599f84bb6a6b84af71708490da5b8478a73e845a4c4a83f605ee83ee054e83ecb785839b828c837a8c6f
  | 6, 14 => 0x973524ee9701a27096c3bb4496bb9300968b71379665de1e96428fad96246fd79611224696053d6d95612cd39519ca5f94cfaf2794bf680094a123eb949b0abe943a3aae93756780936b1c3d934d9a2d9323580592cac41192c819c69282abc3926b5a289212b35f920729ac91dcde8f91b47a6a9191109c917b3eb391433d879139874d91300a2f9106e82890a782b2904d1a5c901d5ecd9019f4c58fd84d4e8fd2e1428f9eb31c8f97b33d8f5f6e7a8f39b49b8efb67e08df641428dd1ef808d857c618d6927c08d1f183d8d0df2378cc2b8cc8c864e638c4a57a78c258b4f8c0b847c8bd6906c8b9b947a8b9b0b338b94e67c8b7c95308b5ca17d8b585f54
  | 6, 15 => 0xa17e06f3a0e6b8a3a0bfe828a0a6538ea06c2563a067a6e2a051d6a7a046a835a02405c69ff0b8869f83cd2f9f5be69f9f388aa49f0835469ef85bff9ea1f2d69e68eb3f9e2c253c9e05792c9df748919d62967e9d61e5449d50927e9d38871e9d1ed8df9d0b536c9cf631729ce8f0ca9cd38f039cc77e589cc629d89caa354b9ca895779c7e66799c02d06e9bfd73119bf33b539bb73cb29bac0bdf9b6ed1639b6d4f199b612b639b41dafe9aeb9f969ac0863c9a79d4e89a6688a69a609a1c9a4e34229a116e819958ee379948ba8d9940c01498ea7d51988741df987c7ec898786442985b951c97fe8bcd97f7038d97e89ac597dd954897b1517797690187
  | 6, 16 => 0xaa345053a9910935a97111f8a9531791a936c159a9167547a8c87fb1a8b16ed6a8a7f956a86d42a2a84812f4a8288bbea81f59c6a7ee3ccca7dafe93a7d621e8a7aed85ba78777f9a7489129a71d17e8a71bff35a716e363a70d77d5a705aa9da704a6faa6ff4b3aa6ce66d8a6c93fd8a65e8d11a6209b35a5f3b429a5277554a5216806a51431d7a51386d2a50385f3a4e0dc78a4d2d071a4caeca6a4a87489a4a0ea3ea48c1c24a489612ea4603b52a450fcbda4509d6da3f29f84a3ef970fa397503ba38e78eea36f24e3a320e429a30a4747a2c4221fa2953e5aa288e299a282508aa27c07c4a2460641a21c8e9aa20e5bdfa1d9e057a194d519a193a014
  | 6, 17 => 0xb4bfea0db474b0cab44d71b1b4395021b42d0ecdb40ac6d4b4009875b3ed8f41b37c22ccb34224c9b2db70f2b25784a9b19a4368b19227a5b1731b6fb170ca2cb1702a11b16362adb1634a1cb152f581b110ad84b0cf04deb0cabb3cb067f91bb061d03cb02bac09b02a8fa0b00539d8afcc689fafb74361afa669a5af91445eaf7e5981af6ffdb4af0deac8aed9d31aaec6526dae6211a5ae5749d4ae4970aeae439070add43178adc46fbaadb569b6adb2737dad9d63ffad982c2dad83aeb9ad73f346ac498916ac4812b1ac0f2044abc77934abb131efaba30154ab9ad4cfab9819d9ab910969ab701755ab6fd089aac90f88aa9a005eaa725debaa4234a8
  | 6, 18 => 0xbd031c76bd02f7f5bceea451bcd3840fbccc1761bcb9a38bbcaf54a4bca1c99bbc9bcc91bc9a28f3bc9611e8bc65dad3bc5cf16fbc4befdebc147e1bbbf916bdbbdb331ebbcb0df3bb836975bb50fce6bb3abb08bb390de7bafe0e6cbad98e39bacb5e89baa62e31ba52927fb9f3cb74b9e892e0b9dbe8b0b9837f04b978710ab97141a7b94e9310b905a2c6b8a8fc13b873eec7b8447ca3b810243bb803d04db7f31432b7eded6bb7cb761fb7bedbc5b776c9abb755b76eb7319e91b6db4e6bb6b37726b696a430b68abc47b67a304ab6629d24b6608407b620cae4b60feda2b6025ef2b5efbfa4b5ced733b5cb4dddb563fe2cb55330c3b5396a11b4e670c6
  | 6, 19 => 0xc4f69e58c4e82fa0c4c7ccbcc4baf6f7c482f24fc482bc81c447b376c421d42ec415091cc411d521c4113ff9c3d45e6ac3c048c8c3bfb98ac3acc831c38aca52c340192cc2c86b28c29b02eac2931251c28735b7c1b15563c1916cf3c18412e0c16e31ecc1532530c13d9aa8c124fce2c0f7699cc0d2de96c0d11676c0c06f3bc0bce471c05fca4bc05b932cc052ca9ac01375c4bfeb8a84bfe5a5e7bfd01377bfcf4e91bf83103fbf7ad4d9bf58326abf3df12bbf36bef4befc5a5cbeede8febeea572dbecd9470beaafa19be9ea4a5be6cb748be32bde7be09149fbdd64863bdb703dbbdb2a608bd91415fbd782162bd7741a2bd6f3cb2bd5ea88ebd3ceea5
  | 6, 20 => 0xd088a448d07f7f2bcf6ab695cf6981e7cf1a3dd0cee1c5a4cea35ab0ce4cef78ce42176cce2c67a2ce1b7673cde7583ccdac6b33cd0ac5cccc78d9f2cc04b720cbf360d0cbe88115cbe4c62acbcc0bcdcbb61416cb91aafacb8d046ccb6ace77cb0a6151cad7f953caa3fd2dca934f18ca6b44b5ca210556c9fa8d89c9f3df00c9e8f1bdc9b77f35c9acaecbc9a30338c992f9b8c97c1556c9736b2ec9103521c899f1b9c888ab5ac7f5478dc7e07732c7ac7026c79c5ca5c7868c30c7760865c74c31f4c735a4dfc718431dc70cbdc8c7063cc5c688dc4fc680bcadc668b3a3c6441f0fc6217e7cc60b1d07c5e6c423c5abb79dc5878339c53ae732c4f8abe9
  | 6, 21 => 0xd9298fa9d91cbf84d8f437dfd8ea71a8d8d5e89dd8d3ad3bd8a56e4bd85a8e33d839cf6ad823d6e5d80ce53dd7ee45f5d7a4811ed79846dad7803cafd7574ec5d75562d5d7309725d70b6d05d7050c1ed6ffa2c3d6d00a94d6c85889d6c82c63d6baa7f0d6b7a8d1d6b74750d6abe487d69f4494d6831ae4d6459c00d6204872d60f2f84d5e286bad5debce3d5be0633d5b11a0fd58afd7ed55ba823d4dab608d45034d1d406f206d3d750fdd3b9c55dd3b38414d39deaf3d397a595d3938089d3919ee7d3377c3cd2eadfe9d2b04f70d29297a5d25533f1d1feb4dad1fe5267d1c72ff2d1c4ec41d15b5376d14d22dbd13db7bbd137ceffd12f78e9d0fbc18d
  | 6, 22 => 0xe2a11b4be263c512e1e2b798e1d875aae156981be14fe103e14aa931e14212e7e134559ce10962c3e0fc7348e0e7ee5ce08b6078dfeb8daadf98124fdf8c326adf341bb9df1b4563df14e850df037b35dedca2f0ded61bcfdec4176bdea77a50dea5caa2de446e71ddd6809addb215cfddac7006dd980ef2dd91d38fdd8fb489dd711d5add41e8efdd296d28dd238efcdd144fc4dcc5f53cdcb8658cdc955db2dc7e9659dc64c43ddc0cbda8dc0bfa69dbedd02fdbe3a4f6dbe1995cdbdb08c2dbd77df8db7393c3db2ea93cdb031b01daf593efdaf4f7e1dacf94ecdaaadca9da7c516dda6f87ffd9ff8b2dd9da5ad5d9b93e2cd960fdc0d94c962ad932fd7d
  | 6, 23 => 0xecc272b8ec860b67ec595a59ec3cabffec3a7515ebdf7c6eebddce50eb37586deb148788eb063b73eaf044ffeabefd03ea98313fea82eb61ea648eb0ea52c552ea0c25f7e9ec7e7ae9a982c9e9a0bfa1e987f37be98653bfe9387ba4e926d55ae8fa658ee8d2cdf5e8722f42e85d7e0ce85c76ace8011a52e78e3cb2e7880934e71f50a7e69ff0a2e67a4dcee63c5efae617c208e5ffcc20e5ff8906e5e859eee5e3583ae5d4d32ee5b4834de5a44a7be5a32995e5929305e5927282e52ac870e5139958e4f0cb22e4dd538be494ac88e4888b2ee41f66dce3f154c3e3e0a6aee3b51718e38a580ae369c065e35deb6ce32242e9e31d7194e2d6db6ae2a1d6b3
  | 6, 24 => 0xf618f7e7f5c7aa25f560af66f48c12b2f47d215bf46aac3df4576a39f424fa27f3eba9b5f3db3bfcf3a96a59f380bc23f37a67e9f3534606f34f20c8f343aab0f33d865af332571ef2cceaccf2644912f20589e7f1e6e3c4f1c73558f1acc652f1a7e5c9f1a13655f10d569cf0d41a31f0c11a41f06bfba3f0566aeef01674e0efedab87efea4e15efbc1311efa6717fef8f73feef856412ef7727a5ef5c3c6cef42383fef346df2ef2e4513ef230076eeb8f17aeea8242dee958647ee903961ee69e843ee65203eee2f6883ee02388eedfeeccbeddf30b4eda7cf0feda498a6ed8c4959ed501a7eed2a2441ed24a06aed23beabed1aab77ed0e84cbecc7d07e
  | 6, 25 => 0xfdf4a2a0fdbec019fdb3413afda65c04fd9a0947fd899779fd0aed27fcff32befced7a19fce98030fcc4ca11fcb33318fca5027dfc9b7dabfc863cb3fc71d1b2fc3bb189fc38e285fc1eeddafc10bd3ffbf3b0affbef2e49fbdd8c74fbcaf047fba0804dfb87fb24fb5141bbfb36517cfb117f82fb0f47f2fae0a2aefa738941fa6db615fa59f976fa499284fa46563cf9e3614bf9c99897f9aebbfbf94b574ff9215aeff8eb3ac6f8c975d6f8c0404bf88aae60f87a7663f86d73fbf8672a21f859f57cf83bb9aaf8185697f8093cbaf806a823f7d45132f78a6fe7f788d79df77570eaf74ebf49f7499f22f7495c08f7322cf0f6b0076ef68bde85f68ace43
  | 6, 26 => 0xffd6511aff895948ff575473fef815ebfef5d706fee309ddfedfea9bfeb1feacfe9dca28fe6e4f93fe68485dfe5857cdfe3bb60a
  | 7, 0 => 0x6b83fe0069d5ced06747427065ca38b064b327106214ce80620bd3c061909390610f64e05d2cc1f05a82a2b059857940580107f057b19b90573298d056c7bd7056af0ba0567fa51055a5d290544cdf605406a460538808904defdab04cfcbb0046f88e9044918ea043b156104144e2403e6f8fd03c398ed03c1e6e303a7dab8035f42390355f44c031c85c903074d3402dcdecf02db817802ca2498028cb8b4024262c9023f1f1e023de4950229321f02120cf801f1b64401dfe0b301bb0b0101b7ed3901b60d1501b0eed7015f40100147cdde0126174f01189218010633220101eabb00ddc76000d64fc3002f67f000257cc0002526510022e4f50014ac10
  | 7, 1 => 0xdaeef0b0d4c56d90d3bb2c20d2ccb870cc9b58e0c9328990c86f98b0c7ffea00c7bf96f0c75b58b0c7515ce0c3025590c1b94cd0c0ac29a0bf9f7ce0bd16bcb0bce1c110bbbfd630bb355150b898b460b84a54b0b79ecc50b614b950b56fe220b54ce3d0af48c290ad6bdf20a5a70930a3597e80a2dbd5b0a2d480b0a200d4a0a097af20a08b6a309eaef44098a34cd097f4255097d898e0967d023096563b00965209609375b9d0929b8cc08c0717608c04d1d08ae6dda08ac8c42089e0e830893a88d086df8bb084aaa6508198c990812e9d20802b1d508028ac808026f1307ff60ed07b56b3407a3333a07a092090765d71d073cdff00733838c06d1977a
  | 7, 2 => 0x1425a5261412ad7713d4697113c0ad1d139e0aae138eec7e1384d4811364e287135b0b8e12f08f4312ea5eee12e412f312dd98a112b28f8c12a5b21f12935df6127f9ba2125bad5e122391de1207655a11f68f3211ef625411e476b411cfc046119a20571183b7ed115b2e171144509311319c93112353b81121a8c81100bba210fd7efd10e7a1df10e31f4f10dbea2c10d36d5b10bccd43108dfb001075422410391595102dc9f8101c849a1006d4801004e4b10fbf3aac0fae00fa0f5e8c8c0f39231c0f2caad00f2610c70f1f23630ee8d64b0edf210f0edc5dff0edaa5b00ed51c0e0ebbdfe60ea86f1c0ea774e50e7e84800e6394bb0e3dc3a50e24d17c
  | 7, 3 => 0x1ac694f11ac05fd31a76b50e1a6e326f1a3609ab1a0a201f1a0397ba19f749e419f1274919ec258819d3606619c79f441999832f196db911194670e51935b4981927c5591923b1bc191d8142191afe7b18f7b2bb18917f94188d8bba1873ad151862f0f8185ae1601840553e182077a41806210c17f65a8a17d145a217c4103717bc20f0179d6b24176ca46c176707ad172cd3f21700e99016b566be16a5a24d16a0d74d167ebc1d16708b82167019811650371a1625982515dbd96f15d74e96159152e7156233bb154a76851540c149153d41e01528a080152207481509151f14fb0e8014d22dbd14c1c47914bb851d149a4ea1148b359f1460b592143162c8
  | 7, 4 => 0x20fb4f1320d5173220bc90ad20b14afe20a83bda20989cb72016bee31ff147e71fce16b31fa9b9161f9c44651f9212df1f8d8b901f884b151f6296a31f548f781f296a971ee9d5711eb906901ea9cc221e85d81f1e7bd6e81e739e151e4065cd1e3d7d241e269c841e25b0711e170bb41e0e81591e0e7fe91e0c97d61e0994611e0524f51df306471de898621de7f2e51dce44a61dcbcdb41dc7c5df1da4e0dd1da329451d64beba1d4615901cf879fa1cd5a4881ca711891ca1fc5c1c92106b1c8c110f1c87385f1c70b31c1c66a8791c4083d61c166f5f1bd24d9b1b8240731b6b542a1b5aa7ce1b4aa1871b401b731b31df7a1b1aba531b171bf21b02258a
  | 7, 5 => 0x27d7772b27c003a927a7a87827872db927817c292773e4862736b76c272cc78e26f627b426c5b4ad269d048526817b752624995026144d36261142e9260ac48525d07e9b25b62fb2259f1f6f25620fe7253ec0b42534ac3625268f5924bff09524b39988249f1d5e24915091248544a5247496ea245dbecd242a74e0241c444524073ecf23f9b9c223efb98523e95a4623e9137a23e818dd23d3141423c8feee23b0b507236a0aa52352a1fc2346b73722ef836722bb779922a940eb22880a072287efb022272e9b221a04bf21b82f6421ac41c121a85f5b2192d987217c89ee21701c682161cccc214ac199213b8299212239f421125065210a49bc21080e48
  | 7, 6 => 0x2d903f452d6297c82d58ca852d505d862d4d54c12d3a10232ceb468f2ce31baf2cd5235a2cc897f82cc6b4a22cae43012ca651be2c9474892c7fa7ae2c73341a2c1192af2c06c5122bf30c492bb7e6892b87e7692b5cd7082b457b072b4529312b3208062b27edee2b14a1a82ae3339f2ac865b32ac5b9242abf74ef2a861a0b2a556fe22a5553532a4637d52a3e8d3b2a3a66b22a272d5e29f4353229ebfa5729e3925729ddc93e29a1d6a7299e99d92996a85b2988c78b294a2e97293ce347291ac24329183f49290d7ed9290c4662290ba1ff28c6e80f28c67316289b7f93289b69732898a3ce2874461f286739e72845ab90281d294127f479c127f3768b
  | 7, 7 => 0x33473dcf3344a17a331102a832f5b1f632e0796132dcac8932c20687329818b03249bc6931d4843d31cae27131bc8ad831b6f59e31af429a319ab20e319a2cef317df2313177ae5a31658fac3157be8231395f33311656bb3107d3ae30fab30230f3040e308f3f3f308ead5a3086291c30759d4c3067305c3055d56c304dfaaf3044b9103033a873303247ff301d96182ff00c9c2fb30d3b2fa0d4092f89bd162f6d42392f548d672f4061782f0fe7212ed3da532eb560432eb3210d2e80ed852e7627092e5afc922e5182e12e481a242e4563712e2d8b1b2e2033192e0948b22e00b9d02e00a7792df4cbec2df2199a2dc672312dc432782dc380d32d9da6f2
  | 7, 8 => 0x3b1437703ae5c8e63ac026123aa09d163a8ed4723a70e42a3a45614a3a3459363a2b82a53a2a98543a1fbb5339bc1c1239a4c267397674be3970a0b4393e4cc338db6def38c5ae4938bdfb4538b3f8173898d3af38879a0738773ab0385bf1fd3849566838127b37380d240237ccf07c377463e7376a4f6937586489374694fc37302a0a3722316636eeab78369fbb79369750de366d6c15361cbcec36013a9f35f1645335d968a535bab5a635afbee4358af03535823129356f55d43532e67c35017f8434f8584834c3851934be319534ac12e73497f91d3490cfe23483201c347150733458ce583448c8ce34046be433bcfbac337098c03352d12a33495379
  | 7, 9 => 0x4109a47a410814ab4102366141015db440f9801940be667a40a4490c40a1669c4095f970408655d9407f595f407a1f244059ba234039a2283fdde7cb3fd2a7f93f96f1e83f872d273f85f35b3f7f7fb63f775e1d3f6b47a13f35da293f35d3c73ef2c9303ec517f43ebd62003eb167ca3eb076c03e8c184a3e7f7df03e6d3b833e69e9703e51fe3b3e4585ef3e43cda03e343ff03e109cd53dccbcab3dba04c33da7cab93da22b0c3d6fe1493d4b38583d4337b83d35d18c3ce624ee3cc6eb813cb7623b3c992b2f3c98eb5e3c7eb0e93c5fea2a3c4da15b3c38fc7b3c32dd7e3c188c433bf830c23bdf9bf93bd23dc43bb4ec173ba453603b762a973b22fa39
  | 7, 10 => 0x47c2ddf3479792e147899ae04784acd44776975147520640473a6d92472a2d3d471c9da14706a6fe46e0cbc746da15bd46be5a2a46bb5a5d46a5aa934695e7ff4622f373461e683b461cc42045fe127745fa1d5945bd00e645b5059c45b2bcb64591ff1b458408bd457aef8e4559b20f453f5dcf44b1d3e744ae4d90447b915e4477a6064473e2b44461c4064449f6dc4428218143f4dd9943e9f3ef43e74c2043c8224a43c5ff0c43c35a3743a70ae54377d6ef436f32074363c350435368dd432ead39431d401e42f2ba7842edfc7142e485104258c7cf4242dd0841d69dcd41b19056419a071c41897812417ae7e7415dd6cd41588a44415419f5412b1b2c
  | 7, 11 => 0x4cc04ea74cadf95a4ca2cc974ca0b7c64c8db5434c43252a4c172de44c10e8864bf06c8f4be972ae4bb740834ba363834b9c124d4b90602a4b8f344c4b7555a74b47a9594b46dc7c4b4480574b435eac4b358aab4b3210f94b0bda964aee95694ae809a44ae5e7da4add31984ad0711d4a9f577c4a8eb9b74a7fa04d4a7deab24a5c1a924a5726ec4a4d04654a4cd7ba4a46619c4a33a05f4a22dbc94a0f52e44a00c1e249dcdc0e49d75a5f49d03e8749cc1a8349b6faac49a0cb714997ec9a4993a7f04975047e496ed6c649309dc0492756784904d46948de1a5a48926a71486c5377486bfde0486b9cc54860daab485b67824852ac274830af3348185d25
  | 7, 12 => 0x52b710ef52b2351452a4c564529decf75285341b527f44e15278ce1e5276b64152172ed352029f2b51e1ba9751cd96ac51c5d91b51c0c51e51a2d29a51818b88517de90d516e7e83516d7ad05109b97150eb94b950e48f45509d93e4508a575850816807507d8f715072fcc4506f7319506927075018edae5010c56a4fcea5c64f78e5b44f5a6fd74f3ff87f4f18fb834f0a25424ef588884ecd54ed4ebedef14ebdb7684eb014614eabf50f4eabb3414e6efcc94e5f4fa54e54bcf84e24e1914e1c7b884e1a86b44dfedf824df656554df6470a4dde51224dc1c48f4d9e0c0a4d96a5834d950f414d8bcd774d32e5ea4d04c13a4cf4fd7b4cd640494cd1a627
  | 7, 13 => 0x5783f4345771098b575ea4b4575aab96574c7afb5738927757359e81572aac1e5720bd415710d068570cca15570b439156d1b67056ca5f7656c2dec156b1349156afb24756aa409856a55ec456a303f65697767c56740b49566085d6563e7ee756381351561961b15608f77a55eaa36555ddc9fa55ac70c555a198b955a0b5dc5589eea55582580355784b9c557784d65539a68b55293f5f552679ba5516d48254ed09cd54e35c9054daeb1f54c2818354b65dcd549e4b6c548cc5b55467132054617bf9542a9fec53d6fdcd53d320e053cc25c153b2dafb53505252533d603a53397c1d5333ba72532868ae530dd695530aff9352f219fd52e9238d52cd0254
  | 7, 14 => 0x5d51ec065d47d1ee5d44c9795d0c7e285d05b91e5cf367e15cf009a45ce9db475cd6f2565cafb8405c6a97b45c1389b15bfb18255beb8edf5bea70c45bde15035bd782f45bc6de3d5bbd4f985b8a09e55b77eb375b6d297d5b45e9a95b22d3925aef23a75add61335aca5d735a9cf1fb5a971e9e5a7f1c125a79a54a5a757c235a61379f5a5847c05a47d4065a389e075a2bb9f55a14acbd5a0c64f75a07374859fe281759d2e09259c568c659b7ce7359b6267959a9369959a70911599774b75977c606595d5d22594cab8e59196ee158fc5c9c58fabdf658f9f4ac58ef4d3d58c59bcf58a5346358a0143c589f9f435874c9ef585d57bd5845bc7558085d46
  | 7, 15 => 0x63668026632a33a46322425c62cc084362bc2e5c62ae72da62a849fb628562b1627d29de62673e916245d47962387e78622e6247622d0e096226b0da621a0292619d7d87616dfee361698806615ea2ed61204c1e611e792360a24bfb60a2177a609dc393609a40646098323b608fea6d608d5a2f60867eb1605c2bfe604d6f1b6048fec5602bde88601d50b9601a2c656013f4555fe063185fdec53c5f8387e25f83829a5f7332555f59a4cd5f4dc8b15f2d444b5f2c80cb5f1933935f16c7ce5f06d49d5ee7df0c5e8e8c705e790f115e769a705e68b93c5e58b85d5e4828855e17f0f05e1605005dfc82eb5de5946e5dde93985dcb1cfa5dc044ee5da62f27
  | 7, 16 => 0x6a0f01a36a04aed269b46fdc69904ec96986998d69860ef46983d67d697a8e4069548d246946ec7d693a5d326930b7a7692e705169219b0968e6746468cdc736689eda76689b114968939ee068631d32681308dc680b4b5c67c9ecb667c664c367a20d5c676e07096767de4a67449e2d67237ec96722ad00670425a966f38b0366eb880166c925b066c18c7966a84d036678e449666e9a36664cd495664bccff663f8bb965a7990f659ebb80659d451b653bb5a9652bc5bd6521eab165156ff36505109c64eb336364ddb7c064b7656c64762c7b6438a6206438425e641e41f263cf269a63ba960e63b72ebb63b09b5e639a5bfb6397671263869767636d93d4
  | 7, 17 => 0x71541dde7148469c711d015371140e2f7113677d70e8476f70d14bca70d0781d7093ff717090df7c707937a6705526b0703080d5702c97067005dc266febd69a6fc8023a6fc727d96fc2e2136fb5b6716f93c2616f57915c6f508a4a6f44f20e6f0608ee6efb140d6efa600f6ee6cf816ee69dbb6e9f45546e9e44216e8e9c7b6e4253e66dc9e3346dc450316dbdca856cf7b6ca6cf3b7296cd5ab1b6ccf66e66cc879026cb455396c65454a6c54c6686c3a45336c322b636bf497796bcd14fa6bc4a6676bb6c94b6bab9a0f6ba70ca76b9ca6a46b3c1e276aef75d26ac5e7666ac4e77d6ab08d7f6a73cc846a6026b56a51184f6a30c6d46a1cb47d6a1c3648
  | 7, 18 => 0x77f3d70f77b2125f77b0679577af7d447781bc6c777af4977775d73b7765488677540ede772b419d7728366e7711717b76eef22276e595be76e3013076d3771076c863ae7693552d7692210f766c6af676584ee07640f6b9762ea15d75f6fc0575bb541d7567a9287562c3217550db8c754e9139753c1a057520f49f7519eab67515aaed74ff7fa474e4177e74cf8b987439f959742ec0a3742b12507412504374046d3d73e4b94e73a59f56739f2b39739d6ef2737fe7a9737f9b227367f39373499444733dc54a732141b47312259073035e30729f3136728970837259ef83724ad6d27242db88722646a171faf0d171e4136671cdbe417199af0d718115c8
  | 7, 19 => 0x7e37c5be7e2ed4767e1f317d7e151cff7e103b177e0f61747e0700227df44e697de22fbb7dd824b97dd724837dc536867db0442a7d9ce5e07d66c07c7cd3ad777ccde8247ca027e27c8e73657c6ce8657c49fce47bfcc00e7bac4d1a7b8ebac67b8055d47b7c8fb07b4e81d47b2a79de7a9eb29b7a92cd127a8cb28a7a8c37777a7a8aa97a76ac3e7a7502867a6c270e7a5716df7a1216db7a0be2f67a02aabd79fc07f679ef6f1079e87f1179e1aa6c799132927982e1ee797a4160795f7c1379436e277940bcee793bc013791b8b2f790082a578b7da0b78af2d6278a785ef78816219786dfc597862d6897855107678518cc67828bfc7780e15a17806e964
  | 7, 20 => 0x8411e46484117ec083c29e1a83b377ea83945b39838cae8a838c6a06834f6b1f83354db1832561d88317cac3830faa5c83079e2782b43b0382a62e81829647d0828b485b827e0f3d82771924825e6048825d3a7f8211e3e68206218881f05b0081b1568281a6e3df8147aab081371bd98135a99c81342b6c81220cbe811a9ba1810ec5a7810ac0a180ef51e580a1645e8072e161806e40e88061f03280583af680500fae804dd1cc8048c2d5803b0f17803a6ab48032d812800f86b87fafa8747f821f9d7f7d2b697f70dbad7f6f8a4d7f45c3837f12f1e07efc5bd57eed37017ed12b787ea9206f7ea8dd557e9e811e7e6fdc217e5eb0787e49c0ca7e4979c8
  | 7, 21 => 0x8b226ac38b1d4ebf8b1c625c8b1a23268a8e0fa58a7a9db88a70cca28a6f105b8a65a0758a50f3f78a1656d289e1768e89b75f9f89b4e72c8994e1e5893a28678928487388fa3a9788e5be5388b5d37e88b59c8a888b21fe8856115d88451f708820d241880e5c5387ac2b4a87a221e2879eb20c879749d6877cf99387465dba87428a318711bea486ed1c2486e4d1fc86d84bc286d28a6386c7898a86ac3b6886a4a341869c0aee869993fc861a5c81860c2be68604524a85c0a52485a908c18574e55285721f6a855eb9c7854d83588539f894852dea28852d752f852cab1c84f31fa784e236d684d765d284d37d1284bf76a6849badb08475d57484439cc9
  | 7, 22 => 0x91bd9d2791a36be291891ac59179094f9176a9b4914c64cb9125b9c391231caf911ab41a90f7d1fb90eaef8990cf140290cda95f90a53d739098f3119051e7449050defa9037d4f0902705c58ff476fe8fda591d8fd84d4e8fc3edfc8fb809908fb6970b8fb464b68f9ace6a8f5934768f4ddcde8f4a04488f2f8aec8efb547d8ed88acd8ead3fb68ea832898e902fad8e8f7bad8e4fc69d8e42f68a8e3ecefd8e1df7b78dfa8a278decc4d98d7d71178d7869e68d2939978cf966348ce4dcad8ccda0508cbb13f68c89107e8c88487d8c782bc08c6792cd8c010d138bf98d858bf5798d8beb11a48be7ca0f8be74c568baa665b8b74d89a8b5384d18b34a47b
  | 7, 23 => 0x990e95b298ed44b998dbb86e98c3175c98b855cf987437cd987077cd9865f28e9836ef269826774798205cce980e822f97fd6b5a97fafd0c97fa955c97d02f5197ab500b976c8913974a5a39974998829724f49c971dca5a970cb08096fce5c696c64fc496be9cc09699752a96919a6d96883b82967748319640399096305e1095f26d6195c7433b95a8d53d959c043895481594952cb06294d8a18b94b4fa759403b00c9400e2b093f5b43693c41c0193b97ea493a75ff693a6378693810ddf93593a8c93384e8a9323bdfe930e7096930bf36e92fc00d592fb6e8992e4a40692c1fb7a92bd2e2e9271f1ee9268e2c5924e311992496a499228dfa591d7069f
  | 7, 24 => 0xa06a0ba9a03a73baa02d0125a00ce30fa00a9e069ff3d51f9fd4e3529fb440729fab95ca9f9f4eb09f54fe8a9f54bb709f52f3889f2309dc9f2262779f14d9419ef85bff9ee7a4ec9ee6e44d9ed42a8b9ecf00e79e7ffada9e4ff7719e34e7139dfbc3f09dd6d0349d8694d69d5c02279d5a891c9d3f16bb9cd5fbe69ccb4b759caed7489ca753af9c993f119c72a3fe9c3ad3189c13384c9bea9eb89bd8f2ff9bd293199bce6d3a9b8e2a269b6d4f199b65def89b4683ef9b2dce579b2c1a0d9b113b719ad44bbd9ac49aaf9a84bbe69a56ee569a4707359a1aac199a0b54e999e092e299d2df3f99c1f15c998cf3379984615e993b856d99239bb4991a12f1
  | 7, 25 => 0xa80a659ca807f291a7f5defaa7df1306a799ed49a76b4f4da745388ba7352dc1a731e057a6f4c995a6df396ca689dde2a67654fda66fdde1a66c3e40a6375980a624513da618fea0a5ef21d7a5e53203a5c3c151a5ba3af2a5a7ab6ca58e5891a57d85cba51841d6a4c9831da4b7b929a4a64c0ea497b14ca469b9f2a462bf88a455c670a4234630a3ea1d9da3e1e4caa3bda261a3b74bbea3a74f86a37df0daa304b735a2f5f20ba2e90f99a2dd25e5a28a69a4a2845a4ea2785d63a26c1df5a24f97f8a22ec675a207c741a1f57f14a1c22db6a1987d1aa1937491a172db3aa141a9c7a13bd84ba12968a4a104f34fa0fe0114a0a97e27a0890108a06bbb55
  | 7, 26 => 0xae49084eadf95653adf473f8adf126b1add68ec3adcd7a96adc6d4e6adbb5be8ada47de2ad7f9a2fad404c73ad1c2228acf3eaaeacb391a9acac968aaca71451aca1c333aca07335ac8c0b0eac878988ac79ec60ac75ed0fac565cefac459d37ac2ca674ac2bc6f6ac08d977abf7c5d0abe5a722abd61055abad731dab65e7feab647f1bab4e75ccab00b1adaae07084aadfb3faaad5aae2aad28419aad24ca0aac769efaaa15941aa5f8a46aa452991aa3324b1a9f55f67a9a1a06ca9925c3da9882a2ba9536d8da94643b6a93f807fa927f774a91417a0a8d17e70a8cc5a0fa884b31fa87e8c2da87832e0a84e855da84a90f6a82101fba8206948a80e23e4
  | 7, 27 => 0xb4be85ccb4ab7f69b4265a72b4260588b41f3c63b4122ae2b405644db39f9490b341a868b338b889b332792db329e0dab31142b1b30c2abeb301dfb8b2ff93feb2f88354b2f591f6b2edab48b2e7a811b2e664a6b2e307eeb2db8c9ab2bc2bc8b2a43482b28e45b4b28e24e8b28d6730b274a0a9b2416d03b1d2d40ab1ce41b3b1a60c98b1963c18b1749a19b14cd742b13f9c81b133e235b129839cb1290a29b100ccf0b09ed18cb09e8e72b03f157db03b1c5fb02f4574b02cebc4b00539d8b00340a6afebb45aafdfdc54afdbb200afb5dacfaf8c2072af8ad50eaf85cf8daf8393a7af6e2a51aeec3634aeb5e1d0aea45c1eae820982ae7e30ecae611ac0
  | 7, 28 => 0xbb35131dbb1e0599bb0d1fa3bb0426ebbadd9c89bac311dfbab5601cba9621a3ba84dbb4ba7dee50ba78f0efba47a138ba063fd2b9cec865b9cc0f4ab97a58bbb96dcaf8b9432115b9238bb6b90d0024b8efc522b8de8bb2b8d80bcbb8b4c543b8a34724b893cf1fb83ac6a0b8293168b8257ff2b8073116b801bb90b7d114b0b791368db777de39b751f800b74d592fb749d50ab7401fceb72f4b60b7280d82b70873a4b6fa6d05b6f675c9b6f2a7d9b6e2d1dcb6b913f1b6b5c90fb6af85aab6acc6c5b6a0b5b7b63eb29ab63e8ff7b5fc08cbb5f4ab45b5ca4c10b5902909b58f8d19b58e14efb58df277b57ac8adb564410cb52ab44db526af85b4d59461
  | 7, 29 => 0xc0e33891c0cca9bec0b91266c0b58cbbc0b0f162c0aa5d7fc0a9e83cc091b6e1c06ea26fc03ddbb7c03a8db2c0391ff3c02daf84c0250ef6c017e51fbffa12edbfe816b0bfe71078bfcda32bbfb78547bfad1af1bfa287cabfa0fce0bf785106bf6ea05ebf653cc4bf41d191bf2ea517bee39f6ebedbb027beb019d9be8db2f3be87202cbe8696e4be4929dbbdf7ee65bdc06684bdbc3f11bdb9d175bdb6e017bd9047cbbd842415bd5c6ceabd569d44bd3c465cbd3a0726bd176949bcb47134bc9699b5bc77d7dbbc5e2dc9bc4e049dbc356830bc31cdcbbc1a4499bbf1bcf4bbe6eea8bbe6e79bbbe153b0bbd7439fbbbb2494bbba0dc6bba6d0a2bb50f1ff
  | 7, 30 => 0xc6f58d40c6ac59e0c69f7bf1c69e7be3c6996150c68e1c8cc68225dac673f56fc66c1ee5c6159836c5ead896c5d895c7c5d82793c5d29011c54af662c5453fa8c529e28dc5269e35c52396fcc5234e7bc4f8abe9c4f5ba8bc4f17c22c4e571b1c4cc83fec4a5493cc48b4146c44c6e7ac42d8921c3fa5effc3f04a81c3c1bbe5c3c18b93c3aba046c39de696c398ed4fc35a978dc35a0575c317b5fbc316116ec2f8f7a7c2e577f9c2d26848c2cb6f59c288da54c282d358c241f8b1c23da4f7c238e3d9c22b236ac2020bd2c1e6db99c1d7ed90c1bf9a6bc1b11d10c187a99ac169e848c1667777c157bd32c1438dfbc129af56c122e3d7c10c93d2c0f75b3d
  | 7, 31 => 0xcd4bfe0dcd3ae17acd197cd1cd0f316cccfb018accf33d18ccc52a17cc86101fcc5e9a47cc5dd503cc5cc0d2cc4c6a16cc2a050dcc240803cc15d089cbd8ca03cba4d3dccb843643cb761043cb5fd136cb3c41cccb2ed321caf0ddcccac5c575cab9c397ca996e56ca877297ca76db32ca73a4a4ca618691ca1e4e4aca011952c9f8ee7ac9f3d846c9d34933c972a169c96734aac95d4122c946bdd2c93cad34c93615f1c928a34fc91e0200c8fd0e1bc8f21298c8eec52bc8e2cba9c8d7be9bc8cc4763c8c9026fc8c688e1c8b268bec8b0bc41c89fe31cc8815c03c849e1cdc8284d85c81e2380c7d0da35c7b58e37c77fb61dc7552e9fc722c4afc703088c
  | 7, 32 => 0xd5207e7ed4f0f799d466f399d439a2cfd42e0e53d42b9bcbd3f92539d3f59f2ad3eac63ed3e6f896d3d3e2c2d3cbe778d3bd3c1ad3571d07d34c97d7d338bdb8d2d775c0d2b04a79d2a8e508d27de4f1d25533f1d24ce525d21b65e2d202c2d6d1f61820d1c7e360d1abbfbbd187f6b8d1816841d17fd6a4d174e28ad16ca0bed10b898ed0e09d4cd0cebaafd0b76c42d0a8ae76d09eaf9cd0965caed07fa50ed06fa9abd04b784dd008a737cf96ebf8cf7f9174cf73c5f6cf475077cf1ee104cf1408f8cf118c2ccee27a34cecb05edcec737afcec0107ace9294a2ce6c81c8ce32f271ce00b126cdfe4436cdfbffc3cdc8ba32cdc18071cdaffc61cd9e0f03
  | 7, 33 => 0xda2a499cda161a65da15412dda000898d9fc3bc0d9e1d477d9d510f8d9be3a16d982c8fbd967f682d95c3b61d95b6233d946fdeed9416795d934ea3dd90ac85cd8ed43cdd8ea71a8d8da8be4d8be7f82d8b7b395d8b064a9d8a9c1e2d8987093d896af63d8774db9d85f5d24d857b85ad83d10b6d83bde32d836f979d82762e5d825c4b2d812b856d7f9dca0d7f0a032d7e15ad0d7db0a89d7b3164ad7ae3c91d7899138d7721f06d751d736d734ab98d71460e3d6b7954cd697a97cd6827ea1d6786f97d66ede3dd6637804d60e0d7ed60a019dd608f81fd601c8cad5fe0fffd5e14379d5b41e40d57f7a4cd556b1f8d553001fd5484081d533aff5d528d7e9
  | 7, 34 => 0xdfcf7e54dfbfe2c3dfb96348dfa88eb9dfa7293edf9e3798df986d64df90cb3bdf4a96dddf38302cdf1b3d1cdf175d41df0b621cdefd49e9def2cd20dee4c313de99576bde9849e3de90e7f2de7f0b8bde1ab4d7de12074ade0de5f8ddf7d386ddab454add3dc04edd2c5711dd0c036cdcf8f7dcdcc8f24bdcbf3d0fdcbc79ffdcaf1abadc8e32f7dc4a4800dc43b0bbdc15be7adc0b8b92dc05d2a1dbf4efe4dbe7b969dbe31450dbe2d136dbd8a66bdbc31d8bdbacc59cdba270bddb94eee6db7d7cb4db70bc87db5f4acddb3dab48db34df73db33d0c5db0d61cedae88803dad6de3adad4760ddaa9d18eda5b5082da5ad8a3da50817dda46e11dda3091df
  | 7, 35 => 0xe6d7cebbe6cd35a2e6c7ab20e6b6811fe6b63e05e6a6bc5ee6341ff9e617dec7e5cdd772e57d9b0ee568b946e5671822e5589c89e54f234de54cc06ce546e050e53126b1e51c9ea3e4c83ad8e49a5b9be45d47dfe414a759e405b425e3dc344fe38f2d78e35f8c6fe349679ce33164c0e32e8ba3e32e2bb4e319da59e3042079e3026abbe2fe5ed7e2fab28ee2b50c0be2a3a791e29557f5e283c095e278fb6ee2785dd5e27552aee233c6a7e21dfef5e21a9930e217c7c4e1f74cd8e1e6cc0be1b48571e164f081e160058ce153e86de14fe103e14d27b3e11f530ee0bfa32fe0902febe08be9d6e07f22d5e077ba9fe068b406e05ddbfae010dfbadff5649c
  | 7, 36 => 0xedd626ecedaffd1eed8629efed75d9f5ed644c6fed463941ed34ab78ed302c67ed07d4adecf958ccecdc901decd494d3ecc5cb2aecb18e52ec99ef6dec87d0bfec5b7917ec490e3aec1d9924ebfea1f0ebf3a490ebeca87feb9e1ad9eb4ba032eb406b8feb332dd3eb29db12eb2014dbeb171cd0eaf59692eacdb883ea9a6fcaea94a516ea65f42aea3d394be9f7c371e9e47330e9ab07d6e9a32746e99d5fc0e9840b59e9785706e941d24ee93545f6e935373ae9060583e905adc7e8ea4c86e8c9e7cee8bab8e2e8ba5930e87c89cfe87c7351e87b3f33e86fe8c2e851780de816f84de7c060b3e7bb3fc4e7b588a7e78ea7e2e727d025e722680be71705cd
  | 7, 37 => 0xf4168d58f3f1355ef3c3978af3ad447af38ae8a0f3865b77f37d4792f3799035f37209e4f36cd955f345f7aaf32d51ddf2aec383f280ddebf2640f8ef237514bf21bf636f206f478f1fe0360f1e257c1f1b3849bf198c698f1784439f1411580f12222e6f10d569cf0fc1004f0ded38df0c05aa8f0be3d76f0ad96f3f0546a64f048a8b2f047ce9cf0471cebf02463a0eff24528efe7b902efbe8ca5efa703a7ef95be8def8f9175ef8b2bfcef896a76ef5ebb5def57b8faef503e6aef467c5aef295e11ef1a9296eedfda63eeb53332ee894606ee88c48fee28865dee21a2b8ee1f35f5ee07bedcee064d01edfb96caedf9a4f4edf51879ede6a26eede6024c
  | 7, 38 => 0xf9cdc7b6f983276ef9812c88f913e60bf90e8f31f8ec7033f8ea7c35f8dbc959f8c2d593f8c23d46f8c0b716f8bf77a1f8a61396f85b0967f847a8b0f8356f53f81dfd21f81b4d94f81aa65df80abc96f8037aa5f8019784f7f54a0af7d45132f7c43d1bf7b5566af7a0f73ef7813a1af766bc6df7493c8bf70f372df6ebbdfff6e30232f6b5bc52f6ab2546f690dbe6f68bde85f66671a5f635a2a4f6282c14f61a42fff61649e1f60c94a5f6028940f5d4c644f5cb8446f5c36f48f5abbc3ef59bf970f587c478f560fd0ff51e6bd5f50583edf4e153c6f4d779e6f4b303e2f4a6bcb5f4a423e9f493665bf484ad5cf48492a0f4782ca3f4619775f425a199
  | 7, 39 => 0xffe4f2f3ffd7a394ffbfa373ffae985cff94160cff60075cff4da10aff454294ff4427feff3e696eff17c595fed3200efea4321afe9a1802fe6ec95afe6c5cd0fe69f639fe5df694fe4b2f42fe3df756fe305f9ffe1dc1b9fe014aa3fdfa76aafdf145a7fdeaed64fd676c26fd25e832fd1ef78bfcef67f9fcd1a34bfcbd4b15fcb525fdfcb023d3fc97140dfc967d23fc68845efc37fc8cfbfc5ed1fbdc36defbd662d4fb810b30fb7e0009fb5c9134fb564cfffb50f6a5fb4de666fb3fb836fb1cf21bfb0a0772fb01dd07faf93d5efad69d61faa7d275fa9ef1a2fa783d57fa09d96dfa0187f4f9f77a77
  | 8, 0 => 0x14f312d414c25be7147ef837147805fc147387c8144456111439cce4141f8fdd12ccf870126ac74e11f546a611c9fc59116093e11106cdc710dfc44d108a262d106602d21026e8da0fff73020feca8e60f970d4b0f52f7e70f1c517e0ecd7e060eccb7400de1f81f0db6ae630db3a33c0d359d660d2e3d660cd4669f0af1fed60ae68dfb09efeca509d69a7108cb2a350801277907a38906076fb91e07540f080733838c072164de0716f6f906d33f740626d89105e2e7ad056ee26d04e466b604be9b5d0499b2c1044918ea03320e7802f5fddb02c7e1c602c40930025a06d3020fff7e01c0cf2f019bcd0d0185e19d01737d88011dc73700cbc9bb002f4827
  | 8, 1 => 0x3028a97a301d96182ff1212a2f21b87a2f1583e82f1086872ebcdb922e7627092d8044ba2d6782ad2d2b64b72cf45da32c9d909e2c58909a2c33b3742aa9504828a5bcb4285b3b5826dddbc725ba77b4259565192547379b24f1d90e24ba3ed624915091248349f2241a19e723937e852385f93e2359e13c2358f6eb22b3913a21f40ce020bd10b42085ba6f204508b51e4065cd1dbf2e791d42c60e1d2459041d0c61251c7f660e1c3bd1d81c1160c61b9b06e31ae554351a52295d19edd2a919b15e6819728323196926bf18ed5c08189246be17e3beda17c02815179ba5681742223f172371541703b38d169f5cd9167ebc1d167506e11568bc1b15128202
  | 8, 2 => 0x4541e84843cfd02242de0743423af0bd417604ab412582f040b9cff84066f10e4027bccd400015073ff9d5ab3ff13d583fd89f2f3f6fb3563efe3b2b3eca17bc3e28af7c3df0e01a3d9cd9ed3d88f5423d7b1e3a3ce7d84a3ca49d893c79d3023c5cd0913bfb60eb3bcc4b8e3bb392b23b6b92a33b458d6a3afc16493a9cdd1a39c37352398f9d1e392a1219380b1a5e377463e7376a4f69375c328c36aa15773551f27834e3ed3034d1c21a34bd92e334bca48e34a3b43e33e83ed833e1e4f433c0c90033ac4949336115603357dd273354954533513a60333db17b3265f7993263f9b83255b50f31c32ec3315f0dca30b17a1b30a941483044248c303ac828
  | 8, 3 => 0x5f3a646d5e9121b85e4f53365e471a635dece3b65daaf8da5d12d4cb5cfc81f05bcd8fcd5bc1505f5b7badac5b5cf9ab5b1760205ac80da45a910ab559bf3e13595fd07058652e3d56b13491560409b255fdc57d55da718055239fa45516b86d54bb116253fc1e2653e9ff7853d9ee5053ad13b652d41b94526f455b52377d0751529dc45111b38450c1bb7d509f8ca35072fcc44fdd6dec4f85907a4f4e6d214f1c75a54ed13bb34dcff4e94d2e4be94cd640494cae6cf64c8d80f44c6125d84c50a0f34b550f714acbdc1e4a93910d4a258bc54a0c99e049e5240849dfd619497c382f48a30f4847e5621747a4f90747732a2146cd9c50467e6c01463a0f17
  | 8, 4 => 0x7278be207244f78c72141cea71e90189712a2db970cd10a3704ba83370227bd66ff5e8216f1f7e7a6ee55b736ea16f056e7be1ef6e13b8366d97aec66d16df326c96dad26c8deaf36c66751b6c615d286c3cda7b6bf2d3266be357526be2999a6afb3f026a20792e6a0e5a8069999003699447e769904ec96986998d69821e2e6940e6c4690b8184690b0d3968db01f76874221a685bd80f67d73bec679e3ab86722ad0067108e52664b1a336608c4136601c8f465fc46bb6580f960655e0be1655be55d6502a58764ede01564d6e24c64bb1a6862a89ff7620d6f8d619f6a4561759bb260f5b64260c081b7608a602b603fd0126013f4556001d5a75fc170aa
  | 8, 5 => 0x88c8f86088c3fb85881542e487052ecb86bb2776866463d68646d6de861b4d85861a5c8185db428985b3ccb1857f3777849badb08402ce3783b6b8fb83b31a7d836cb1a683490ab0822179cd81a2fbbd816c4ed88128f3f38124f5e780d4e8878077f719801c3ae37ff4ae5b7f82a65d7f2d59fd7f1e4fa97ed5e67c7d82bb8b7c3a52057c20a1c37b7c8fb07b573e3c7b4367897ac297f57ab727867a98c06579ff8fe979fc07f679930e217985c097797a41607922d59578ba6f2e779b444e76b73a4776abcfae764401fc76374ac775cd0a4575a337077584e273752fd48174e1c74f73f742fa73d320ba73ce2359739f2b3973793d2472f58c2c72c2fd62
  | 8, 6 => 0x9d3b975e9c86972a9c6b500d9bed4a379bea8a5f9bca85189b6fcb9a9b4c7f429b0132a199d4553f99cced09999e3acc991cda3d989ed4679839f57d97de4ccf97a2ad88979476b89790a9e09763186296f519d996608734964fc4fc960bbbd995a70165958aec45956af0e4955b050b9542aab194ea215094dbd1b49492ddb2936b4ccf92e1305c92bd460992427637923c767591ffdd0791aceac49191109c917f8e979145d29c90dec3a290970119900cc7b68faa1b9f8f0950aa8ed4acb68eabe4628e9d72eb8e3118c78dbf9f568d8425078cac4f718ca1ca418c5ba5cf8b9a7c8c8b4b4a8a8b3625d88b1d15ca8add29228ac1d3288969c355895dd9a1
  | 8, 7 => 0xb4d33273b3f4240cb3ef6d88b3c7f7b0b35ff266b35f0bd7b34cace1b25ec8e9b2061d32b18aa1bdb158ad0fb14a7c74b141b29ab040f069b0316723af00eea8aedcf6e2ae739e3fae08364cadb8d1c0ad70b361ab858806ab7128a0ab08b705aaedf902aa51426ea9e770fda99d0106a9536d8da8fc3611a8aceb64a7de7870a77db8c7a6ea9da8a6cb0c5fa6bea662a65d0717a64e8b36a643b4c5a61c3eeda5ef21d7a5dd0329a5b35314a57263d1a558841ea54e664ba47f0d7ca3efa234a3bebdf8a3ac4ce7a1d1a5bba1d0719da156df12a08ce91fa022680c9f6d11319f2309dc9ee8568d9ebdebb09eadcef39ea1f2d69e86591b9e1d6d429ddb52d8
  | 8, 8 => 0xceb7c1d8ce904c00ce276027ce16f6e3cdef810bcdc8ba32cd869532cb78c448cb694c08cb41d630cad8ea57ca8c625dca86cefdca3cd449ca1e5d15c9ad816cc98e47ffc982fc62c88323f1c87455cdc82a4e78c6579413c6457565c5ca4838c58557c3c5234e7bc5112fcdc4d9d7b5c492f2f4c38aca52c3827a75c3753fb4c35ead5cc2d474bfc2157f87c1ad5ec7c026c9e4c016ba9bbfd6d0e9bf75efa6bec1ae41bebd2cbbbeaf8f93be769f18bd95ab3dbd15572dbcfd0d22bcc844cbbc41653bbb553d6fbab4727aba2b822db9a45e1db981579cb978175fb93140c9b8285278b806c79fb7f96484b7ef4a6cb7c3fbc4b7b328feb750509fb52b953e
  | 8, 9 => 0xe71fa43ee6b7ca32e68f428de603756be50d18f3e4ee680be4386609e3aa85bde3412cc1e27df1c3e260d469e1f09bdde1edd638e1c02f6ee149ac2be0fcdae2e0b0bd65e042b81de03fa7b4ddda770fddb2f137dd5c7139dd44ebefdc9be9a1dbdd221adb7c6105db747efcdb0d61cedae80bf1dae1e332dab6ff36da067d68d9e2caf7d8b7c90dd87e9d01d857bca8d80e38fad7a6873cd77ae2dbd7237710d71460e3d6fa1347d6a4388cd6363344d5e14379d4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2eeb599d27030e5d23eabb7d1e2be24d175aa0ed11942a1d118e234d111535ad0c1d6d6d0bc3a17d0ab1f49cff609b7ceca0d03
  | 8, 10 => 0xfcc46471fbadfa39fb3c38d9fb1f7172fabb6945fab21684fa5ed6e4fa1398e4f9eb2bdaf8ec2452f84d81faf8437cc5f8350b36f8037aa5f7a272fef6b00b97f63e7977f63b5758f4da989ff46969daf3c7c4c5f39a93b4f3898ba0f2c5d31ef2937f2df28c5bebf1de1c4af1dccc71f1cc6d1af198da04f179c596f029aa86ef2e9b0feecba126eeb98278ee9a4055ee18b783ed6973f8ed070007ec663512ec4ae460ec35abcbec31def3ebf3dd49ebed4b1aebeba476ebe13684eb8687baeb7d2b56eb6b0ca8eb2014dbeb0c2808eb047504eadf4d6eeaacf0ecea5d0618ea483678e9f6ba3be9e3dfc4e9b88a37e9877a69e8c274a3e78c552be75e7b1c
  | 8, 11 => 0xff89d50dff257e59ff123350fee73185feceb7ccfd7d53eb
  | 9, 0 => 0xfe971ab2f9554771f92dd199f8c4e5c0ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b40748eeb1a2b464b158ad0fa0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423d084ce7358f846f2b694f54196926bf1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x182a2a02600000000000001c004090a60981000003140e203001828098a603d931016435010000000000003001013040a300e23128081c801c1631454050000060a9280980000000000000560b2a8090880101624c121100182c2a0205200305894040640060a8aa4a02801d830416405001820d29280a003048405901400609300b202800c106945405001820502c80a0030549059014000e834a4a028001d06945405001822c02c80a0030589404844006099280908800c10181640500182a282c80a003058452501400
  | 1 => 0x420c000000000840ba8c2a0264a00000001000e203e4b18809088001d260164050000c0702c80a00654c94048440000202609086014503816405000006098a80980c0484058c94000000000014207d801816405000000502c809800008130485302001828080c6018d631454050000000080051019741a5250140000000000000100030501210c00000302c80980000001400e20300034a2a0260084069494050000000024609018000e05901300000000301c406000000000000c0000024609017058c52501400
  | 2 => 0xec0140b2028000a03816405002920702c80a0000018424c4304c6b18809088000030501028c0000c4982421800745805901400000000918a407c563101029000000d29280980000c121481302002020b1826000030501324c001c2c02c80a00000000000210a00182a6a02600000000202880c000018205101f6484058c9400e4a024201c8000006109038c11828080c072000008405901300c6b1880814800c161501039000000021062901b25012100e400001820b2026018d611494050002c0d29280a006558940484400
  | 3 => 0x688804060036016404c000000000000017114905901400000006080c40600000c500880c000018262901800000180a203000000b1924028403816405000000018a0510180000000000092c01c0b2028005940416325001828081407200000000000000a60b128081c8000030501314c00000010a409015748405901400002826090860000000000284240080a8a6098050509404c4404e4b1a809088000e26016405000000010a2010180101314c130100000000000194502816405002920302c80a000381a51501400
  | 4 => 0xeab188090880184069494050003cc4a9880a005154953501400002020a212608000000203880f92c6202032006358c52501400000006081c4060000000028408008098203180524840590140000034a6a02600000000a03880c0000000000058798553101400e2312a6202800c103816405001924202c80a000181a525014002eb288081c8014506949405000140d28a80a000381a52501400000008018a407490694540500192c620242200000c93048430000202a4982600c1404840390000060a98809805301a53501400
  | 5 => 0x1824201c6000051416404c00008480409182000c405909304000008081c4020016416304c10000000003081801854040e3000028aa4a02600000000000840c008480407182000812100e30000312a6202601c4635494050000000000200818001842406304c6b188080c800000010830480c3a6c02c80a00000000400e203eca024201c8001606945405003a8c4a02032000000031440203e2a020501c801c9404060390000060a0207180615894040e4004eb288081c80195635012110003ccaa0242200404c930484400
  | 6 => 0x700440800000c500880400ca102031800010900806304001020301c6000000016204800000002c40900800000340220400212869886080035544204c0000ca10207180000410590930400000608144000000105200808000029260900000840080e300000342081c6000061501028c0000c6a92809800000004885202002826490860000000d400881000c4a8a809800005805901300003128080c6000006881038c00000010807100000002048520200000428044040000002038800000010a60901000002040e201
  | 7 => 0x20221a0040416424c10000000040881800000000000100034208246080031016304c1000001820510100000000c5103001b24a8826000000014048810000302c409800018d404063000000028004406000000000842400ca182031820018d404c4304000000501c4000053416404c0000001828090000145535013000000080982402000000021040c000002c80900000414240e304000006481c4020065501210c00000d082071820000031002204000000019020600424c1018c1000c6a02071800010905901304
  | 8 => 0x2020301c600000000201880c0000000070818018452501300000000b18a40200000c1210800004c02c809800000201812304003128098a60000000c1214808008aa8860982000003140e2010003460824608000014c4048000000000608810000031501201000006080c400000010830480800809080718000000059012010000084a02408000004001880c0000000000070000042402204002020501c6000021016204c000000022081020014905901300000008010a404000004103880000a6a9880980001894040e300
  | 9 => 0x6a9024020050509310c10000002203101800000080a202001b2409086000061081038c0000c09080718000000304c5201000000101c4020000101304800000018a4090080084058c9300001820b2126080040416324c00000010262900800002040e2000032a809926000026416304c1000c62020318000000314c120100000001822060031016434c100000102609010000000000000000040b212608000000603880000c2a988098000141404c430400000000000200042501038c1000849820918200006058c1304
  | 10 => 0x34208146000061501324c0000000004288100109404063040021280988608000010100881000001820710000115450c1304001924201c60000001090448100064a0207180000c93508130000292a2a02600000014530480000c2a92809800010d3101230400000a4a024020000000018434002c82c40980000000000000d003086082460800424c4008c10000100c071800000021484203000040501c6000042406048c10004c8820718000000414c8203003288081c60000604c9210c0000001928090080109058c1304
  | 11 => 0xc0b2126080042416104c100000192641018018c4040a300001aa6a1026000031416404c00006080c09182000000000000f00312809086000062514304c10000012a01102000000000000400000609024040000014424810000101c0918200000000c110d00192809086000036481038c00002081c0918200195404c53000000000100204000008502880800001a8409000018d4040a300000002880440400001010388000000102051010014953501300000006298240000604c4048c100020814071800000000006109
  | 12 => 0x6a8824000000109304808002c82c6498000144058c1304000008098a4020063101210c0000c4a026498000141434c4304001b2a2902600000008102880c008498262182000000000e10d00202629826000000010018810000000c011020000000085103000008080a4080000005008810000000405100800001400a20300000809904060000149304804000020209102000002140a203001b24080c6000000012008810008481c091820000000000012002880b1026000063501210c0000002028490200000058c1200
  | 13 => 0x82848246080040416314c000000182649000018435481300000004280c406000000010442400c629280980000000400e204000008081a40800000c5324804000000040880800c9531013000000064982400000000032440c008498809182001852040e300000000000421a0035416204c00004c82c809820000040410204000b20b21a6080003816424c10006080c0718000000404852020031aa2a02600000005400881000000000000880000000c410d00000648044020065109304c10006200409182000d91040e300
  | 14 => 0x202202000010d30481000000828490200000000c1101000000101c408000010131480000001880910200000510812000000020a1a4080000101018810000021203102000000000e101000000501c402000000010443400000004088100000531012010028a0b10260000000003044380084a886098200185404c530000318a2a02600003040a038c00008099260980000c54040e300000006098a4000036441028c00000002062102000c131012304001924200460000000c1404804008698801182000c905901300
  | 15 => 0x2081c408000011510481000001a8409008000000041103000000b082408000004132480000000006088000000058412000000082824408000010102880000000040910200000510c12040000060988408000000e048810000002c849020000000806200000008680440800000000084100000000010808000032484200000000000420000000c104881000002928090000000058c120400000a09884080000041028800000028a849020000040406200000002082440800000003144040000000070800000051501200
  | 16 => 0x848824080000101324800000019201100000005148120000000809084000000105104810000019240900000003040a201000004080c4000000101038810000022860902000004241220400000010144000000115304810000029a84902000000590d2040000084982408000008121080000001924090080000000c9101000008698840800000813148000000202621020000050484200000006281c4000000109434810000018203102000004240e20400000a6a0240000000020188100000108011000000035481200
  | 17 => 0x222080000016414810000000064880000000000a1000000062804400000014131480000001aa2090200000404c9201000000000a20800000c1414810000028262900800002544120000000a498a40200000c9038800000000003080000003144120000000849884080000141324800000021282902000000590120400000030244080000101028804000002c64900000003140a20100000a6a024020000000034410000000008082000005050920400000868244080000016314800000028a609020000041402204
  | 18 => 0xc4104000000001c208000000021040000000002088000000000811000000000014202000000041441000000008488200000000c110400000000242080000000404400000000020882000000010d104000000000c208000000040441000001820710080000000c5100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x13048110400f0380d02c0c02c0a0240801c060140400c0200400
  | 5, 0 => 0xb41f0b02b0a8290a027098250901908c220840b0801f0641e0741c06c1a0641805c0a0241605414
  | 5, 1 => 0x114440744308842104400fc3e0683d0f03b0e8210e4380dc360d41e0d00c0cc32074310c02f0502e
  | 5, 2 => 0x1642216031074570781e1585515053148510740d1404f0a04e10c431344c12c4a02c49120471181e
  | 5, 3 => 0x1ac3a1206a0ac691a067198651901418c62184141801e17c5e174520bc1907c5c16c211683505415
  | 5, 4 => 0xe8581e8211e41d1e0770787604814044751d0101cc0f07814074721c4701bc681b82a0746d0506c
  | 5, 5 => 0x2204321c211607421885210140b4000b066168830c082054060cc8110c8001c7f1f87d050131f07b
  | 5, 6 => 0x2549424c9207c02244900043a0a88f1943a2388d1381e0d4740b02f0741f1a08c0848b2281922419
  | 5, 7 => 0x785429ca6294a428c2910c04194a21a424084812841e2809f2789d204192709b0509a2649825c96
  | 5, 8 => 0xb22c4b0020af078ae084831e05a0ac3a1c0150e8ad2b0ab130aa014a91b8a8
  | 6, 0 => 0x324c8078c7318c3314c430cc2304c02fcbe2f4532f0bb194332e8b92e07e2dc22078b62d4332d0b3
  | 6, 1 => 0x364151206b360d70b4d62487430cbd354d42d86d0ccd3348d1340591a42233cce334cc0f8cb32833
  | 6, 2 => 0x258b9390bc094b938ce2318e125ce00842237c2d1e0c1378dd078cc120dc2e4d936c3325821050da
  | 6, 3 => 0x78f63d4f43ccca1e0653c8f10f8f03bcee0b4ed3b0b63ac2b194ea3a4c50dce8268e7398dc1d0e5
  | 6, 4 => 0x35d03134810ccb119422408742e5011390033c65120ff3f8283f4e007cfc3ec273e8963e4143e0f7
  | 6, 5 => 0x314b12e4c343cd44390c084370c4b74350c42c223910a42508139071f42b06506414330508141021
  | 6, 6 => 0x50f12e1150910a460ff45d0a3b51615cff2e4221d115450ce44c96435121e05531d1109cc643110
  | 6, 7 => 0x499254901448d0239122330e63e027444333e4ea484212041e0cd201c11947d1e4751c46cb946919
  | 6, 8 => 0x2d8434c12f1d02246d2e388744b52c4ad1143d2a088b14a4c22d0b50ccb94a0223fd0c49cd63a429
  | 6, 9 => 0x4651f3f13948c21405380cd374d8143ac15155354d0b82e022088c54cc742c532404b63e4e82e531
  | 6, 10 => 0x15d213e0185013f4f93d30cb9294b34f0b14ecbb4e8153c8e32d9270ccb40781825833438ac3e8b1
  | 6, 11 => 0x791910d49520c62d4352c42451cb90cd1d1f4de430485182d084845154450cc1401425051143527
  | 6, 12 => 0x194d9368d6549515411c388434b14f440244f0220b54e534550881e1d074154ea2d94c2d94b52907
  | 6, 13 => 0xb4b1564b43083356029329571391f494b9558b64c027554f52f8b153d54135530f8b83651419474
  | 6, 14 => 0x59163534e30cc14589614d4b5440530ccb14a86d1f5604455f2cc744b0b95795d570c056d1d0895a
  | 6, 15 => 0x1e16c5ac962d8140dcb752d1b5a9692e92b1d55d4313d5a06b0501e15d673214b599650790042025
  | 6, 16 => 0x139711e0b93093a0dd6a4651f08970295624756f2cd18445033653d3e475095392e96e3a8b85856d
  | 6, 17 => 0x5c0b93582342022478b65d1284341f528333413c34cb13e5730cc33394215c9334fc240781e0cc21
  | 6, 18 => 0x1f42b0a083460d1078294004e5dcdd1f5492e4e93fd505d95d2f93c134c3450bb0857513895064e9
  | 6, 19 => 0x2e8ed5296d3f4b7460b413855498145e878535075e56a5846b30d230cc1e2e41e2c4da154f94dd78
  | 6, 20 => 0x478ea4203c32d6c34d4a085041d0e94b92b3fd152581e510223397b085285a4313bc96194c737911
  | 6, 21 => 0x51981084213fd3d5841e6017f195002e5005f8b14c0fc3f8ff2957d4f5254e16e4ccb62e8c85f033
  | 6, 22 => 0x3ccda61cb754d860ccb7430e30cce33998507cba5bc35611835207041c2d541194f465419820894d
  | 6, 23 => 0x2d8430b58e5a8b1634e0630334d82d3391b4f18b31cc7629400cd4c5a8ff6252325588444432e465
  | 6, 24 => 0x3fd94091932e50c2e0b65dd1d51cb34512608992431743c52f13967469461c10a645902d98f5f94f
  | 6, 25 => 0x30d73084ff078c40ad02411391d5784010f3fc144491d4890e654e6378db2e4d92e929054a85701e
  | 6, 26 => 0x5e4270cc142f81e1e4b13306d1342230d983f5880c59751c145c53a1e0d953cfa41d0d658b942958
  | 6, 27 => 0x598215c8ea4691c368704e4c05d9014b07b0cd300795c1f4481e8c55b5341e04e58135320536650c
  | 6, 28 => 0x4f083434b63b07d088e93e19e494d66703e050b10cd3a2c5193059d6559c5250c66c1d2e4e33859a
  | 6, 29 => 0xacf9685075cc332e4285c17148c926812e4dd3430cb1400f92e47f3759f3d01444513304e9588ee
  | 6, 30 => 0x4943e2c5764fda3339614c0d03c835688c759ceb084154257924833088cc2ecb74f51c3301e47198
  | 6, 31 => 0x599a7699200d5030b4311e13a0507d51c1f444e9655a53bd850cc180855d55c2d4106d1d5a45f539
  | 6, 32 => 0x301265c4bb1e0c1398225ecef090486a5485842d5fd0d078b16a0192596a090db41827510b95d516
  | 6, 33 => 0x3f829084a53c0246b928441ad1d1193e01e3a814155ac6181e07949430333a92b088336ac1e6a94d
  | 6, 34 => 0x1951b614d9404966457f07c592c42b474210797333db01388724d59488cc0a52e6bcb9258872d96a
  | 6, 35 => 0x6d8c61b42b4a1b5475b4061b3138b1091a22e4c26c8ea2e4216ad1e4a12625415051726c57555d8b
  | 6, 36 => 0x37cb92e4290b4964f4cd4f06d2e4a54b1b769c782f8332f96119586360221390d3fd601d021684fe
  | 6, 37 => 0x1e0740ccea0792207c2d5bd1c0dcba5f8432e14d4b8c13d58e6e53d2e4bd3bdb83fcb61e07453c22
  | 6, 38 => 0x47d37079ba499a12e42234cd51202d194b74e874084952d8b83411f444ea078774a95b325914093c
  | 6, 39 => 0x757314ce961923684240b51e38d5d314b13fce90f8cb0cccc339354947d6ecca4dc3c1f5735ed19
  | 6, 40 => 0x7d605bcdc09d83639a43fd73399bf3c1696adbe3ed096f4c62c5405dd0f074d93fcea2e55d6f0da
  | 6, 41 => 0x1f4cf709c13053d381136c4b636d644d86d3fc55444d75806b641914e4ed0cd472c4e9701984281e
  | 6, 42 => 0x792e330f9195524807f411c35dd4857502190335dcba474376fd26424fb0cd3b3bdaa4b1684b96a
  | 6, 43 => 0x742d6c4de2d9c4390222c4785c0d90707d318a50d5a21dc212c4c1088965352b2e49636c245a83e
  | 6, 44 => 0x2d19c10c211ec813a86538d0a084ff56da24b91947cbe5754f3a42348dc6634b1315c52e02b050b9
  | 6, 45 => 0x725aa688eb08421078963641e07943300927219040c2d71d1a2d97d3206d4f01d0cd103e4cc0a4b9
  | 6, 46 => 0x1555b2a0da738330b4b151d090f9243e566401c4734b36b570731b21b4ef675a65d5cb2f1ca0a0b1
  | 6, 47 => 0x5c0150acea09cd90551d1e01e4add0640b70c55c34033085bf13859084db6585935c3173d2e53d4d
  | 6, 48 => 0x51604d47d6b511680d55ccef06078294b15bc144f4da49da23f5c1744da534144a0de37d3c2d8c2
  | 6, 49 => 0x258955a9733e1040f9044f92307d3038c6557c4330c330517b2e454475a61e18b0ccda3fd824913d
  | 6, 50 => 0x56895055cd68c33400273e0d81dcb94f1773a56759c1f1f5843a9662b0fd0c4ed2f5c4734333686d
  | 6, 51 => 0x524b63e41e060c11f507705212e1023a10c748b937d0033ce54a55d478cc4ac69078d45458374433
  | 6, 52 => 0x1c141d195210c47cef0cd3e6410337014
  | 7, 0 => 0x77dd41f5de42d904b1d5775dc531db0cdb5751da765374c0c2761d7759d50acb17510c1f5d340822
  | 7, 1 => 0x7a4227a0222c5e74f1e63a5e567de31f5e40f8330f83378c2234d66789901d1e14c1731d1e047496
  | 7, 2 => 0x259f64c1287d41e7d1087cd7442cfc7c87d7c55d445f04b1ef4f1e91e1ee7b5e942c7d7b1357adea
  | 7, 3 => 0x3bdfd078da7f07d089fb7d1ef4c1260f95d765d20b5d92e54c7a9e22e4f87e9117e5f859911531f7
  | 7, 4 => 0x7b03380d3679df380a013bc334a1694c11138def4a200781ea40833641ff2587477cb97f9e679c7d
  | 7, 5 => 0x77111088e90ccb9088eb444b676d363f4c23f6056d4c1259fe77c7d811b54a1ea369e4565e23bd90
  | 7, 6 => 0x74e0a4084e1f6058260881cef7ca067c4220ccf82d9d1315a41f60177d117cdf74dda330a007b5f5
  | 7, 7 => 0x7a60c0cd1d2c5f230966771d8744227a9f14d9d42e4cc82dd97503e7d5087883343cef784b679833
  | 7, 8 => 0x8a0f8155d315e625930839db7a20d7683e258b92ecb1445ed574227c496814d308a028117077c96
  | 7, 9 => 0x530334c033814f8309ff530b98087d4220e750965a822659df3bd5d574b9641df301f64d60c1f610
  | 7, 10 => 0x4c1e2499af2e5f10787d25833781303a896855f8850967e0334402278ddf84df264212819f0845e2
  | 7, 11 => 0x7a4b60cdf2439900b5104d9f8641027aa1349a00868968650b088de5321885c3e7d9ea4692660216
  | 7, 12 => 0x85c338460c08508409897b4e97b20f754da8721b369117b4da408b6088fc49a0746e06765e9765e1
  | 7, 13 => 0x7a033779307c6147b8c51b422745594a21f0882177033810960860008970879f682dd45a61d7d4fd
  | 7, 14 => 0x2e50b7c8b13f07d5383e31622088337c422886203a95d82cff4a1905d0961942246d5d369b680d9f
  | 7, 15 => 0x784ef4f09688de3531025743e751f84c1662e55d3f0b179dd42c59f4ddd6409ef7501e799d1315df
  | 7, 16 => 0x760963a5e044604891e0825d30cd5d4a21378a167d6117d4b17d15d5c0e42d81e7561f43df27d5f9
  | 7, 17 => 0x1e10b3e074469e80cde383db50f8223f5e97a9d943217790e9498965a8b108a2684970895f040a1f
  | 7, 18 => 0x574c2641db408b984cc5575745ce1b089ed0cdf66510c391747c07d2c5fc7a5705ae025d1304b126
  | 7, 19 => 0x5986d1d0ff53d0280629764fd8162878e0f36a040ccff574b177a274ad59888145cd11088b9599e0
  | 7, 20 => 0x786582e2a4c0b67443e850c03a5ed821306d47d768b1784227a1d47952b7fd69690b97a43e2d814
  | 7, 21 => 0x531e88b4e481d3f84ddd8b20108a2b761d92d9fb1b60080de6780960cc14595d11f5286d6037d95d
  | 7, 22 => 0x86d113fcfc576251f5b5751667b8e98b9dc622060509659a0a4d5e380d5d2e5128ad37089b5259e4
  | 7, 23 => 0x7a61c4447d78de3408eb77d3630422751667aa0f2e4228ad237fde878dfe2e5df575e74243e6ce17
  | 7, 24 => 0x2c5db7760836a30780964f11b751fb475e087d9f48d66089ed424338ade77a1fb8bce3305e57e0e7
  | 7, 25 => 0x7e19076605838cc315908394e751df0520b5cc14575de76422791f41d0748ade48c5d1530e47d8eb
  | 7, 26 => 0xccfc8c9d4881e476a082d874755308047449a0974d9f2e55d788b17a03e3fde0575ed781d18920f
  | 7, 27 => 0x3f5df089288120e744217443334e0f300b6839e64c130749ff565ec2c5e25d1f42e4c27c5e88bdfe
  | 7, 28 => 0x575106d4d9776337810b81cfd1b4da7a1f12c5fb850c2789f85d074089ee42ddd1394c309d84460c
  | 7, 29 => 0x7e9e62c62b4da348021f805e27453086da41f55d3a6206242242e2b695e349a1c4098d2c47484213
  | 7, 30 => 0x44422300da309b584d117c074368747e5118254f8bde70cc336d5db77d5d599108a5df3a4b92c50f
  | 7, 31 => 0x548ef85dd63bd284d89625a2a7d50f7d0964c1e383ded4510946cd98d1665d20b7a1f18bdd530990
  | 7, 32 => 0x879f830a3053201640b679e0b870b65c21008911304963bc967881e4987d408b95651d2595d44908
  | 7, 33 => 0xfa14601280cdf4801e2808333fdfc8862f1f61a49822642047b01e0896a2e5ff3bd3542df07c1da
  | 7, 34 => 0x8b4da7d0fc08a35865ea548220ccff08a346d4cc67c3e0cc22408f93a50f7c87d259733a8c50f83e
  | 7, 35 => 0x7d43e57536754fc1f5e97ce36599e22e5117c4224da167d5743f0b688e1b0cde2445e677d5d784e4
  | 7, 36 => 0x3a5d20fa2d7a5080cdf2768c38a1d44a21a7b54c088b9748b9599de34d28444337702b82c771f60f
  | 7, 37 => 0x780fd42ddc3fde73a4ef25833575ea30033635ea259080f9d82e51a088b14c02d7a8148c022258cc
  | 7, 38 => 0x8e5e27d422499e459a23258ef750336409685e38640e482e37451ff4a0c17e1f580a34761d464128
  | 7, 39 => 0x1f63a0cd371f422530b6815ee57422408e408822865ed3a5d2051027d502308338511d76ded2ecb9
  | 7, 40 => 0x7b07d8a9fb089664c0335a41e5a4da409ed7fded369df3e0cc6d601781947d5087cc3385e3b784fd
  | 7, 41 => 0x3150c390147a62c6c9023795d0892b7d60e850fd1387d8acc57541e878c52583388d4f774337c5e4
  | 7, 42 => 0x530c53f5f682c962c52c39cc579a1376d2c2c43378cb9780221d0b608a3957608051f2575e13a43e
  | 7, 43 => 0x7702b0891186896300da1f55d809f9599d5421e20890b4c0de2d9e08399f0cd083fde808a2f79230
  | 7, 44 => 0x8003e40896079d40ae2c59822575b525a2b745e37c61d3a9e2789e9845e9051e97751d49a247ecb6
  | 7, 45 => 0x4687d088b98507d7e022444ff7a594259e90cd0b7c50278e17820e94d9f66414c576247c9f62da09
  | 7, 46 => 0x444c2789e01d1e45c214079e87d94c2e6040cd603bcc22e5e07aa03498d9408da2c5ff0ce2f7cded
  | 7, 47 => 0x499da40a0d789b52c474880da0f9d43bc3e4c2294d87825a3657514369d483a1b315df2590b854c2
  | 7, 48 => 0x8c82242cd38e4fc0cdf283c3358130409df3f4142c55d849303f5f0816246d4e42e5f91f5e2315ea
  | 7, 49 => 0x7dc3e2ee0378d12449ea564fd088b18123c42e04445e9838b9781f384ce353236574967c5f07c22f
  | 7, 50 => 0x7aa294451125a2b4c1b53bddd880b66bcea88d300890c300b14c21685c961d03342cd37fdfe0cdd1
  | 7, 51 => 0x8a0878990820ef881e33901e5c0f977c7d766138c21b84cf98f5dc7811083cb94b23b2c4f92e433
  | 7, 52 => 0x815d867dd8789117a1dc5747d3a4960f8b9748d3445264247425a174c1284ae0e2e4222d9db78d36
  | 7, 53 => 0x49a2b3f20f6784e4462b44a0330d0b44496752321f53608822775f146e081f502258b67edaf7a8c2
  | 7, 54 => 0x626123fd4c8b43e5995d48d087cc333bc227c822691ea811b53bdd81d1d28847d86d5d7c5d986e19
  | 7, 55 => 0x259e3751fa3f0148ae1b258bb8e21b599e3364ff2e5b22c5897a1e98be0583e0c408c57c1b57a8da
  | 7, 56 => 0x88333a4224994e76df1446052ed9f088b63e23b5302d83dd47c55d78dd46d5e98f8da3adb50cc7d
  | 7, 57 => 0x75111765ec77d11449ec781ea4c1022e43e749d37655d3bcfd315f65a5d683d30771df7742278234
  | 7, 58 => 0x8bcb676df8901ea2e63f4c201801d408a3953d907a4967d1f52d87d3f62d77c33379027502246908
  | 7, 59 => 0x6020983c3e078333e215829028bd1a258c0050b1475f6499ec422173087d7b5597b23208a286d566
  | 7, 60 => 0xad102c4b9744b9749117a43e0890247422078fc314c2765df799b575a17798ea1e1f28120e0f9ef
  | 7, 61 => 0x830e93143e3e0c37890f771e6640220cdf308935079d208a0136a03801747c4e97d8b1598b9635e2
  | 7, 62 => 0x7b62b345ff1f5f45761e13980780fd4a1a876c220cc96469dd46cda8110c8d9fb08896258e47dc33
  | 7, 63 => 0x5096841f5444224f1d33be156d4da0ce1e79dfa83cb94d822790964fd357f0744d8ef46dea83cb9
  | 7, 64 => 0x42cb61d0967a5090507d7b511259f83a5f54a1e88bce949a19088c57ee1c2d91175cb9258fd7dce3
  | 7, 65 => 0x796028f814801e77d909695b50f8333a5d40ccb6576150cc22498fc871e2408ef7b4f91d17408926
  | 7, 66 => 0x88a1b1d1022e4ef445e27d5f4812127509636a024459f391e81f5e91f6227903356614409303695d
  | 7, 67 => 0x89e357606775368855d2e5fb3ca02598b9879af499e22e5e81f5d71f54c445e23fcc54ad66820de
  | 7, 68 => 0x7850f2c5f64de13258b1849087ce02801df84cc2762064262b8d1e1089a37907d7f0b64b14c8d8c3
  | 7, 69 => 0x444e9499f157512088b1791d186de71f4fd4a2418220277cda364e90cde2870fd780968a0e90cd90
  | 7, 70 => 0x42d2b7f9367c22b7c822635f52e5df7502230a1208822781dd44600761fb83c2d0cdd97a22f1f5d7
  | 7, 71 => 0x2ec96828222c4ff25a145aa1b751e57516359970408b678d700f9f5088d9875e9408962c4747a5ec
  | 7, 72 => 0x4ade07802277cc57415d809e27ccb16bdf04441e1f62b908338509644612391e808a2f4220b444b9
  | 7, 73 => 0x84608531301f4fd3e4b14c130574147c86d1e1f279208641e888433751d1309ec764fc7c8eb0cd02
  | 7, 74 => 0x8a077fa1f8b1df75cc2745d8755b560189574654c0cc088337513f5819f761f8849ff7560e57570
  | 7, 75 => 0x85db642ddd2c4ea5746d0ce2b6d61b83daf75528751e68f9d14c1d42da135c14c3142108896408b9
  | 7, 76 => 0x3fdf0799e8369d65810b2e4ef650f8051e253dd97a4333c9146c9d52c5ea36a2b750ff85d2659a34
  | 7, 77 => 0x4759f53e2a345f67b9db85a170860a3a600804332c5f37b5903bd4f7c9668b23975616089f431566
  | 7, 78 => 0x4ad5d5762a2e4148f9e22d8223650c781e38a2147e9e37fa1b804fd6d4b97fa0182d144ad8925a14
  | 7, 79 => 0x1df1d0b63a60e1d07d7b0b678a1a59a323bcbb745d17a81e42c2287a0879135539ef
  | 8, 0 => 0xce4790e423f248919d408a4990de13f24557648916435324608a4791a451f6439107d90a3d90243
  | 8, 1 => 0x8a437e645532311d24d926402d9eb3f07d9342b089b593128751749323d3f23192e47786479164a
  | 8, 2 => 0x8c63c8f6481f54c7724d7e63c92a3c7b9e1900fc7acfc7ae48088229164293474931b57854c93242
  | 8, 3 => 0x9207d0ce4a9224c2c47d08a4f930fc786461f5ee910221f4229087d935e14464893e4a93a493f07d
  | 8, 4 => 0x91a4d8f4fc089ed5324d9364d08a476d649831df8f63191a447e47d3f1f9929e27b8961f47d6d422
  | 8, 5 => 0x7847d6964c089e18324e1f5d48324e7864708a4593d2808990089e1935e17ba4990e4e3f24e08a44
  | 8, 6 => 0x8f14c2e47d7887d7ae4d7adf991e401d23c7ae488c5e1925f97e4fc9364c9164f1f4fc9187d90e45
  | 8, 7 => 0x4464725896446481f5285d24c909b5930fc08974914fd1f52891e4a088224a1909124c785dc5d07d
  | 8, 8 => 0x922478f0743f07d942312da439307d3f23d9347d902489024d7ae319324c916478f24591c3391e50
  | 8, 9 => 0x8f24e7864c0cc2277e442c5743f242088fc751e11f5df91a45909d19364e9082291640089285324f
  | 8, 10 => 0x91e4d0ce50771f95324f088969347d6d6314a23d908fc9287d1f5ee1f64408a479224c751e192250
  | 8, 11 => 0x7ba4493a4a1f5ee916480fa4b8f0227854c921e11f64308a42911e17e47d92a4893a3d08a0c08a46
  | 8, 12 => 0x915e16d631931e193a4692a4d7ba3d1f4fc089f99264c9224d91cfc088227864d7523c446319287d
  | 8, 13 => 0x8307d92a4090dee3f1eb91c22940fd9224c3f24c25a44914221f644088fc936407b47d3f1eb91e43
  | 8, 14 => 0x1d247931289324c751e12e64f91e4d901d19424d08a479247d1f5f91f649576453f0fc91a4d91642
  | 8, 15 => 0x925e2771f93f2429263d088228f24f9164653250089e2922453f5e13f24c3f24e92640751eb908fc
  | 8, 16 => 0x1f5ee93c7d920fc9143e08822915e1640fc1f47d91e407acfc051d1935f991a4c8f63c77e4890245
  | 8, 17 => 0x3f240929ed7ad4c7b87d6d64c9223d7e4228f4338f022936481f43391d288c4b19424825a465324a
  | 8, 18 => 0x750fc575e1089f96d64e5324c785e177c229024208a4f7ae48941d17ba3c0894c92e4d2da4c9023d
  | 8, 19 => 0x78822925f91f64d3f0225d247936314a033940229364d25a488c64c8c64c9247d91022915e193c22
  | 8, 20 => 0x92cfd92a447b9e11f43e1f6449147d4a07d531b508a483f24c919e13f1ed935e13f07d93e4e91c7d
  | 8, 21 => 0x930fc832478f64791a4d9402291de11d0967e644088221f4b991c22916489423d7847d5764575242
  | 8, 22 => 0x7e5dc1f47d6424c
  | 9, 0 => 0x5d07d4a1285d128088fc4a1745d1741f5744a1284a0224a1283f1745d1744a0fc4a1744a0225d07d
  | 9, 1 => 0x4a0fc4a174
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 5 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 6 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 7 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 8 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 9 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 10 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 11 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 12 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 13 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 14 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 15 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 16 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 17 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 18 => checkCutEntry dom_49 roots_49 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 67 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 67 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 321 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 321 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 320 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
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
private theorem z8_80 : ∀ i, 80 ≤ i → i < 95 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 80 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 95 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 15 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (18446639211792229621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126502__k11_aux

theorem PEqualNP.Outside.V_meta_126502__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639211792229621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639211792229621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126502__k11_aux.upper, PEqualNP.Outside.V_meta_126502__k11_aux.lower⟩
