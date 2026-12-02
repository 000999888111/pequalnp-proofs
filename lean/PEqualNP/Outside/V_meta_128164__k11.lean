import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128164__k11_aux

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

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xf0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xcc00cc00aaaaaaaacc00cc00aaaaaaaacc00cc00aaaaaaaacc00cc00aaaaaaaa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa000a0aaaaaaaa00a000a0aaaaaaaa00a000a0aaaaaaaa00a000a0aaaaaaaa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa0a00f0faaaa0000a0a00f0faaaa0000a0a00f0faaaa0000a0a00f0faaaa
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc00cc00ffff0000cc00cc00ffff0000cc00cc00ffff0000cc00cc00ffff0000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xcca0cca0aaaaaaaacca0cca0aaaaaaaacca0cca0aaaaaaaacca0cca0aaaaaaaa
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xcc00cc00ffffaaaacc00cc00ffffaaaacc00cc00ffffaaaacc00cc00ffffaaaa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa00f0faaaa000000a00f0faaaa000000a00f0faaaa000000a00f0faaaa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xcc00cc000f0f0000cc00cc000f0f0000cc00cc000f0f0000cc00cc000f0f0000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcc00cca00f0faaaacc00cca00f0faaaacc00cca00f0faaaacc00cca00f0faaaa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_21
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (4, 5), (21, 5), (20, 16), (21, 17)]
def r1sG : List Nat := [0, 0, 4, 21, 20, 21]
def r2sG : List Nat := [1, 16, 5, 5, 16, 17]
def mpG : Nat := 0x3f
def pool6G : List Nat := [23180290883841]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000c000c220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38f28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3232d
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 4 := by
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

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (2, 3), (35, 3), (8, 9), (41, 9), (10, 11), (10, 42), (34, 42), (35, 43), (40, 42), (41, 43)]
def r1sG : List Nat := [0, 33, 2, 35, 8, 41, 10, 10, 34, 35, 40, 41]
def r2sG : List Nat := [1, 1, 3, 3, 9, 9, 11, 42, 42, 43, 42, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [38633818095873]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa58f7cc9
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00c0c00000c0cf0f00000000c0000000c00a0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf03ccf2a0c0a2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0fccf80fc0a7f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (4, 5), (8, 9), (41, 9), (12, 13), (45, 13), (33, 37), (36, 37), (45, 37)]
def r1sG : List Nat := [0, 33, 4, 8, 41, 12, 45, 33, 36, 45]
def r2sG : List Nat := [1, 1, 5, 9, 9, 13, 13, 37, 37, 37]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000000330000003300c0c00000c0c222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf4a78d92d2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0078f93ff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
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

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (33, 1), (4, 5), (21, 5), (20, 16), (48, 16), (21, 17), (49, 17), (33, 37), (36, 37), (53, 37)]
def r1sG : List Nat := [0, 0, 33, 4, 21, 20, 48, 21, 49, 33, 36, 53]
def r2sG : List Nat := [1, 16, 1, 5, 5, 16, 16, 17, 17, 37, 37, 37]
def mpG : Nat := 0xfff
def pool6G : List Nat := [58502638797057]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 37
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbba17ddea0d9de9e88d8ddce593b895db1bf41cd79a7042d6ebbf24cf1e7bb9cd200c19cc73faabcc341d23c729915fc3d1acaec3895e8fb5eb65c2b4259e4ab0a522ad9f0353f59736108a920bac4b898dd90f77ec0a57701ec6ec6d7445de6d3d539265d2767564bf80565d4368ca5a47bbdd48a5ed25447c45c440f5afb840d8a9ba3fdbe76022d1617b103d083802f8fc78
  | 5, 0 => 0xe28df28bd6ebbf24a7355e989f0353f59c09c6a78c308bbb8ae29d8277ec0a576f7e33ba64bf8056531db19e4e565e094b506e3348a5ed2543ca2f9142547b26327f83aa218c661015d5e500
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000110011001100110c000c000c000c0000000030003cc00cc00c000033000000330000c000c000c000c22002200220022
  | 0, 1 => 0xcc00cc00c000c33003000330030c0000000c000022000000220000cc008800cc00880000000330033c800c800c800ca0002000200020
  | 0, 2 => 0xcc00cc008000800001100000011cc004400cc004730022000000000c000c0000000000033000000330000880000008b2002200320022
  | 0, 3 => 0xcc00cc00cc00033003300220022c000c000c000030002000300020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3841240824a43ac32438831438a0147882047880847ac4143ac4143b9a043ac2c45882a4389284388c54104044188204
  | 4, 0, 1 => 0x7b8404388054100aa4b882043ac4543883643ac2d4384d243d44145d0414100b34788264388264104ca4386514784124
  | 4, 0, 2 => 0x380b2438b20478805438b0043ac584
  | 5, 0, 0 => 0x1c41321c416814eb1040a712420501c20926ce208140f10408038820479c4102804102900758829a38820538820929c410154ee1040a71040c5
  | 5, 0, 1 => 0x1c41019407100a87104085
  | 6, 0, 0 => 0x388204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf4446b347003ff49f0cb8b94
  | 0, 1 => 0xffcdf88b0990bf40bbfbc890
  | 0, 2 => 0xfd440bdfbb4434460f204bb4
  | 0, 3 => 0xff4fd4cb08b0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe000621e71e7e001e2e18f9d
  | 0, 1 => 0xe18ffa000180fff1fff9de18
  | 0, 2 => 0xe180001e2e00000e1de1df9d
  | 0, 3 => 0xfe2f9de00e18
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 28 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 28 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 28 then wireAt i else 0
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
  | 4 => 8
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc0632a3bb3399fb6828c9c25600260f0531db19e4b506e33305790c42f79f196
  | 5, 0 => 0xefae9e0cc718bdfca9f456be34e74be6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 37 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 37 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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

def isoMv_58 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (2, 3), (35, 3), (4, 5), (6, 7), (8, 9), (41, 9), (10, 11), (10, 42), (12, 13), (45, 13), (14, 15), (14, 46), (33, 37), (34, 42), (35, 39), (35, 43), (36, 37), (45, 37), (38, 39), (38, 46), (40, 42), (41, 43), (44, 46), (45, 47)]
def r1sG : List Nat := [0, 33, 2, 35, 4, 6, 8, 41, 10, 10, 12, 45, 14, 14, 33, 34, 35, 35, 36, 45, 38, 38, 40, 41, 44, 45]
def r2sG : List Nat := [1, 1, 3, 3, 5, 7, 9, 9, 11, 42, 13, 13, 15, 46, 37, 42, 39, 43, 37, 37, 39, 46, 42, 43, 46, 47]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 94
  | 6 => 28
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb79be5e2
  | 4, 0 => 0xbf9bb36cb51ed4da7b38a8006900fb615db9f277
  | 5, 0 => 0xa38149f7a352bff9a232864298fa57c191de7b0e8d56c5b38cfb623c8338758a8097b2997f7c32bb7c986e8c7c1ba1ea78fd1a207749853a773889187624b1bf72e8032d72c14d287167d63b7143cc4c6ce020e06c84bd69683a5af2675f6d726288791061a2ee505e5f51375e3e476a5a4dfb4a543b9add52d3673b49b4a8a74807f37a47baaf73463cb7eb4617139e43f6592041f11e6541de6b4440a7d96c3c2024113bc4c09a36cccfb132451a5631e9b6df2fbfb5e12deb890a28fe883827914ea722616193222227212156b495208ece931e8492181d9a71c61d3f0e4f1a02205019fcdcbd19a179460f49110e0cf9cc920af1ee9b058fe4650333322c
  | 5, 1 => 0xfd619f93f6d151d8f3b8b91fe14790c3de89143fddfd62dfda4f4c87d975ad84d91a4a0dd84b9f8dd4683e24c6c163ccc5d2f9e0c4efad0fc3f7eecac3e012bcc00361f4bdf12f0bbd1ea264bb9bf1d4b970fc94b7a806e4b2bccb01ae73dcb9ae3515a6add9b22fa99c7068a835d8cba3c02c39a3ae2370
  | 6, 0 => 0xef3886a8e9475e4de2354b11ddfd62dfd975ad84d91a4a0dd0d157b6cec1e1d5cb56f506bcaa8a54a7be4e76a2db35a49e01e506983672419426db4b8151f4be7f7c32bb7f3856a27bde9db26bca2ef067219c703c6da0a33c08d0233b576e7914f99a1c1016d69b058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc00aaaa0000aaaa00f0000000f0ff000000ff0000000000ffffff0000000000cccc0000cccca0a00000aaaa
  | 0, 1 => 0xeeee00000000f0f00000f0f0555500005555ffff0000aaaaa0a00000a0a00f0f00000000f0f00000ffffffff00000000
  | 0, 2 => 0xff000000cc0000ff0000ffff00ff000000fffff00000fff0000f0000000f3333000033330f0f00000f0faaaa00000000
  | 0, 3 => 0xff000000ffffff000000aa00cccc00000000ccc00000ccc0cccc0000fffff0f000000000ffaa00000000fff00000f0f0
  | 0, 4 => 0xfff000000000aa000000aa003333000000000a0a00000a0affaa0000aaaa00ff00000000ccff0000ccffffa00000ffa0
  | 0, 5 => 0xf5f50000f5f5ff000000f000faf00000faf0fc000000fc00fff00000ff00ffaa0000ffaa330000003300cc0000000000
  | 0, 6 => 0xfafa0000fafaeeee0000eeeeffff0000ccccffcc0000ffccffff0000f0f0ffff0000ff00aaa00000aaa0ee000000ee00
  | 0, 7 => 0xfcfc0000fcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x204040408118a4089046420718541010034
  | 5, 0, 0 => 0x2041c645485ce04652140465544241183520e046594838649555040460d4850204652040464d4438648352023864948106491508e046414438f0465204381354c20404b5
  | 5, 0, 1 => 0x204687195f381183521e381194810e352510e7464148504706510e6c60d480462d5510118b0d4808118b520e1c655443871835202387194811a192564438119486040465
  | 5, 0, 2 => 0x227101194811d18b520119155483871a651011910d48081191520404b354810e1a5520404691488c2381520438735483811a2520e84655485047465220101194850404d5
  | 5, 0, 3 => 0x204746454808e04d522c3811948101351521a046554468118352026811948109046522b10119485040465201195154e046543522a381994810e1a9508e0460d4808ea065
  | 5, 0, 4 => 0x20469d19488c43815214106494812f04d52040462948b8e0465204681354810e846520e746554812d046510e7460d4808e746521f3811948381355520439b19443813435
  | 5, 0, 5 => 0xcc2381194810718b5204bc1197208e046520418b4948381195520439d3544381183520238119485041c6530438141486020465204046c5483b00465
  | 6, 0, 0 => 0x810118b5204dce046600810e1c652043b604660085040465204381183600810e192530810e046622a10e0466d4810e046623410e046600810e0465204381190600810e746500810e04d5cc810e0466
  | 6, 0, 1 => 0x811a0465c8810e04662043811a660083811955004381183500808e046520438118d60081011915204e0e046621410e0466204381195620408e0466
  | 7, 0, 0 => 0x810e0465
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc028b488a0d000c3c83fc0000ddd7c808800ceccb2080800
  | 0, 1 => 0xaef222b3c3c305d2ddd7ffc88a8202000c3c08acf0fdd7ffc88a
  | 0, 2 => 0xf20ee0037f77f0df00fffc3ff000f003fcc4cd330f0f3e8b488a
  | 0, 3 => 0xf20ffd7c808800ce00203033200ceddf73c0800f2d222bfc3cb0
  | 0, 4 => 0xff02202880880f31220883408af2d222837c00a0dfccffc83fc0
  | 0, 5 => 0xdf2fdd7c83c80ef0f2c3083f00ff0ff03cb7fcaf203300000000
  | 0, 6 => 0xefdf2eabbfbaefffeebbfbbfecffff2ebffffcaa202202883b80
  | 0, 7 => 0x33fbf3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8acc029f5dff07500c3e2bfc000077ffe2a200fceccb21d5dff
  | 0, 1 => 0xfff88033d7c305828803ffffff87570c0c28200cf5f7ffffe200
  | 0, 2 => 0xf8acc001d5dff07500fffffff0000003c0c4cd330a0f3e9f4000
  | 0, 3 => 0xf8affffe2bfc0fce8803f3b320fceffff3d6000fff8803fffe30
  | 0, 4 => 0xfff8802821dc003100008201cfffffffc1d4000fffccfffffff0
  | 0, 5 => 0xdf7f8c3e2be00efdf7c3e2bf00fffff03ffffff0003303e2a200
  | 0, 6 => 0xefdf7fffffffffffccb3f3bfecffff8c3ffffc0a7d77c3e2bfc0
  | 0, 7 => 0x3ffff3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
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
  | 4 => 1
  | 5 => 34
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x28e59e5d
  | 5, 0 => 0xfdcf4d87fdcc5a23fa0b22b5ef3886a8e0c2ec00da976febd9f27a26d861d62bcfe76057cec1e1d5cd1415cfcc33711ecb17515ebc9aaea5a617fd359e01e50699d71d229496c9079426db4b7fec20777bde9db27b86ccb66e3dbf6c6b6a5fa7506e7f2e4d8164c54cf6d8ee42c4c1123b576e79339b710d2f9f757d246b0ba3137fdc2e1016d69b
  | 6, 0 => 0xec19ac9cdb303c9fd37ae575578aea253f42ac8c2c66de4114de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x184100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xa59655a8659a95a9
  | 5, 1 => 0x9
  | 6, 0 => 0x1959a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 94 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 94 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 28 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 28 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_58

theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330033003300, 37, 45)] (by decide +kernel) (by decide +kernel) low_53

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 16, 20)] (by decide +kernel) (by decide +kernel) low_58

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (33, 1), (2, 3), (2, 18), (35, 3), (4, 5), (21, 5), (6, 7), (23, 7), (8, 9), (8, 24), (41, 9), (10, 11), (10, 26), (10, 42), (12, 13), (29, 13), (45, 13), (14, 15), (14, 46), (31, 15), (20, 16), (48, 16), (21, 17), (49, 17), (22, 18), (50, 18), (23, 19), (51, 19), (28, 24), (56, 24), (29, 25), (57, 25), (30, 26), (31, 27), (30, 62), (31, 63), (33, 37), (34, 42), (35, 39), (35, 43), (36, 37), (45, 37), (53, 37), (38, 39), (38, 46), (55, 39), (40, 42), (41, 43), (44, 46), (45, 47), (50, 58), (51, 59), (54, 62), (55, 63), (56, 58), (57, 59), (60, 62), (61, 63)]
def r1sG : List Nat := [0, 0, 33, 2, 2, 35, 4, 21, 6, 23, 8, 8, 41, 10, 10, 10, 12, 29, 45, 14, 14, 31, 20, 48, 21, 49, 22, 50, 23, 51, 28, 56, 29, 57, 30, 31, 30, 31, 33, 34, 35, 35, 36, 45, 53, 38, 38, 55, 40, 41, 44, 45, 50, 51, 54, 55, 56, 57, 60, 61]
def r2sG : List Nat := [1, 16, 1, 3, 18, 3, 5, 5, 7, 7, 9, 24, 9, 11, 26, 42, 13, 13, 13, 15, 46, 15, 16, 16, 17, 17, 18, 18, 19, 19, 24, 24, 25, 25, 26, 27, 62, 63, 37, 42, 39, 43, 37, 37, 37, 39, 46, 39, 42, 43, 46, 47, 58, 59, 62, 63, 58, 59, 62, 63]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 81
  | 6 => 1515
  | 7 => 2252
  | 8 => 560
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe2189055
  | 5, 0 => 0xd11c0aa2cdde42f1c7e805d7c5c1a3aec45a3ee4c3d0ec75bc3ed511bc3d9fa1b4899752b16b5322aeaf2bd9aeaa164dae168914a798be06a6a691b9a68d770aa5f9e9d1a34ba6cfa08a055b9e89f27699bd0b2a98a8feca974bdbea933409548c2550a981e0f6257c243d8877b1227475a487376fdda1766ac6fcdf68d9328067c1023365ea5bd160ec1a1e5fff2ed6589b921b5566fcd554ab6a594da254604a721fb648857bd7457a8313457732e63dbd11843bf32ed93b03d4f6338ddaad2a5ec8c82643064225af790924fd80a622241b351d7c95011a3c328519b1f81f18bd5a6615a105ef0c79003f05995f810467430002fd0cd40279a496003ac65e
  | 5, 1 => 0xfec5d082fc155b74f6354a6ff134aacfecb95704ea4c3e42e7b0a6c2e776916be66532dde5d1a5a4e52d742de067d8c0def5ef8ede61ae49d3d746a3d2007e2bd16cf0f2
  | 6, 0 => 0xb8dbacc0b6e55100b368f5c0ab5578f0ab1918c0aab81690a7f4ee20a7316690a6c4d760a0d2c4809d8c03d0950fac808f25b4008c28215083cc377082f375707c9039906f786ca06de02a206b4504a06a2d648068abf03067426900673fb50066dd2f4064b4e8c061ec7a906071a810605ddd405b1888f05810d2f0566a6eb053adfc3051c9d0604d08f6604c64f8d047f9442046eaa6e045e998d045c671603a63389039aa1c103093f3002e354b5029100b60268c8e2020c753601f1388001e59be701ba06260178803001726dbe014ae29b013f55c6012dbfc200e6a79600bf18a700aad5430092458d0078181500598859002b8b6e00213b5c0021303e
  | 6, 1 => 0x182bc5e6181d4a6e1808efe017eb03f117d19d4917b8a2fa175fc0c41728dbcc16d86fab16b770901695d3cf166f413e16511411164d846f162840ac15409d031527d26f152137ad1425ebb813896d87132b9ded1327e2a6131fbddc12f6d8ba12c9702412b7be211280c22c126dfbbf1202e40811f4231b11757c481163ed8e115d3b111156809b11290f8c11274d2310e6ede010de114410cab8c41090585d1023cf940fa705a20f74d67a0f4a7b4f0ee187360e8cfc750e77ab240e6781aa0e54c2180e49ffdb0de41deb0d5b758b0d446dc30d372e780d0265730cde84390cd1ce260ccad1b70cbfa4d10c27ecde0c16fa7d0c1504c30c05a3890c00a3e7
  | 6, 2 => 0x210703cd20f51a8220b6cc3920b2722420a8fe64206cba9520618d49201c760d200865681ff3454b1fec0c171fac44b91f69a0f51f60f3191f5aed031f3ba55b1f32b6a61f159e9d1f149ae31e842b101e692f4f1e6218d31e3308ee1e1132711decec0e1de18a6b1d8ae6b71d4bb1b41d4a39ee1d48e0811d422f4b1d16e0951d122f441d0d71941ce17dde1cd06c621cbca1981c5113411c359df31bbda2e91baa54ae1b789a281b59c8011b3d7db21b2342701b1ee1621aef5afc1ae7f19b1adc02b01abd9dc01aace10f1a8fb5371a7678241a639cf81a5adf471a5a354a1a1953d61a077bf219af0e96197240c8191c1c5a18b743ee186a9a2a183e507f
  | 6, 3 => 0x2c171db32bfdad062bedc5d12beb577d2b7dae0a2b5a38982b2cbe0a2af018d62ae9cb932aa393332a9652ee2a5366712a24e02d2a1c3b2429f9425f29a07a1a29908a98293a3391292f2c2f28ea6c712884ead1284a6fc1282d00c627f7b97827c12acf27720d48273152b7271fd8b526ff6e5d26edde9b267ef10a2675e9362639657f260bdf7625e1affe25e02f8325b7e23025999f73257d2faa256e2f30255c355b2539b9c72536b4c0251444b3250a54b924f04b4e24e544e824daa1f7249a6d0a2491afcd246e43342427d3bb2417a42e22fc893722d816ba229012a62262149b22241b352213227c220e161921bf01dc2168edf521574c5a21412299
  | 6, 4 => 0x363e103d3624ea0a360b18ff35d1769d35bd9f7035ae71be3595e197358cead1357ea47c34fb811e34c7e0e03467f3e533f91c1e33ad394f33abba92338e3f7f336650fc3335cebf331dd150331c0539330786df32eafe2c32d8dd5b32c4f3e932b4abfd329d0117328278f03267de99325267343225f99e321884043209c3cc31b33f5a313b8def312ca72431192b2a30e1093330d36b0730bf0f11305d09a63030855a302988833007566a2feb89712f7d333a2f795b162f46d6c62f16d6662f08ce512ece18e22eafeec32e8369162e0e27082dabd7c82d7eac952d52d3082d5003d62d4ed0932d42f9ae2d0021542cfb26602cc47d302c6d27da2c178074
  | 6, 5 => 0x402947263fe41e243fddf5863fddda9a3fbe32343fb9c1a73f25fd303ec576513eac99653e926ff73e599f8a3d8229103d7c4ca93d6089e83d545d6a3d3ceb933d2989a73cee9bd73cd4bdc43cd207a03cc0d0313c6a02683c67601a3c36674c3c1f437f3c0794743be654c73bc1f3803b6d7f643b6c5d693b57fa833b353bd23b263f513b1e57c73af0e5d03ac8a48b3ac5ce0d3aa085ab3a576f143a55aaa63a507e513a43df113a1d1b253a18e10e3a0cf87239e7043a39e10db339c11df739be48cc39545f9c393ac29639273caf3920a1ed3909c69b382bf54d37e622b437da53f037b6bda6373472fd371e03d436d9cc6e36d19d7636a5431936a540f1
  | 6, 6 => 0x4b916a9b4b6882954b4d31944b21f2754b03b9554afed89d4af169d84aed48db4aced19b4aaba9b54a8b106d4a10db684a00eacc497f5cf5497e06634971b93a495571e84949b26f48facd0148ea792a48893a7a4859b77848168a04480d020447e7a2b847bb02be47b02abb47a70187473a50474701a2b446fbf37746f7ed04466cddad463f6c2945fe877545e0adf145d6ea3a457a8313456d4dbb456247554555ecb845407027452ce86c451e4d4944fd82e444b2ecb544b1dc6444ace2ee44a25bd44459c9ea43ef795143a8eab84393c1fa429024e9419dee68418b253041848634417a81cf4133cea64131d7db40e0e81e40dce6a1409f45b240572fb8
  | 6, 7 => 0x5511574954f4cd7154e0737354d625c754cb379854b30d8a54761e8b542fadc2541d378553d84dea53d03f5f53bc1b2253b2d12c53995ca5538b13035378c5565360ba0d533251a7531a03845304860152388862522c2f295221832b5203cf7e51c2f0d5514d3703512c6daa5113683950ff8b9450b9a9ca5050ae424fce46d74fc134884faa861b4f85d0be4f732a854f478d574f16f8e24f00b87a4ed1e0234ec582bf4e8e3c494e812cbd4e4f4fa34e244a6d4e156f194dfbbf184df8ac9f4dc98a5c4da15fee4d88d0384d7af3f24d7828cd4d6871724d59714c4cc5e4134c81c60d4c73adc54c3b2f7d4c2bdac54c0ba9e54bf0c2b24ba56c134b97468e
  | 6, 8 => 0x6204959761de89b161476f25609a3de5605add0760467c2b5fa1d5935f2e9d865f2e2efa5eecb0295e7128b05e5c21de5e5a29d45e17fa3f5dff2b7d5de6d6895d97cb4f5d78b3585d6b9e445d4ed7b75cfeddbf5ce704d55cb655b45c9d77f85c888a0e5c4b69aa5bd9682a5b9ce1395b74a6c15b62a2885b1d88185b0954005b01396d5af098be5ab5e2cb5a89fadf5a048eb659fa5b2859e1720659df37c559dc154459d4b24f5956b60158f3112758cc3ba957c6b28957b0af52576f327f575739bf5738c896572abc6f571d3b905719c6115706f11f56d564b756968b855641d77e5605ca1a55fba6e955ae96fc55a5dfd955a4e48255852e0a553af82f
  | 6, 9 => 0x6cca3e986c8d9df06c8a31a26c858d4e6c7bac006c470ea66c446d096c246f6c6be39d976b550d196b3b416a6b010e9b6ad999366acb73326abaf0986a7629926a6c47ed6a3d02ee69efeba769d9c54c699f3ea3694a86ea6930cedc69134e4268efad6668b2330768938c7168772401683fb8616811ecbb680e779967fbc19767f852f767d0eb4d676894d7676814ba6760fb6b67386987672fd05166fd5f9a66bf861a6653eca76628f7e565fcb67365fa126d65bc40d065a6514f6593fb34655aaeb264ff6e8564ef384764dcadf464d7174b64c5878964b8a07f6488e0e964749ccb63d9297a63b45f4863868920632f1ac8630999e362311351620c384c
  | 6, 10 => 0x7637f2a2762b9969762acbe27609915b75a15fbf758f51ad758e6694756e872f74d9112674d78dd674d433ae745170c37444009d74391d8f74297a2b7424a3e473c7f73e73af54147372d4d873687264733e9733732873ea730ddda972ae08b57279ae267249204d723ff342723853297223cd6c71e620ed71e07b3571d95ddc714d09d07144ef3d71345370711e9ae970f57a3e70ea460670e348d970cdb0af70bb608e70a0c637708163a7703bd372702b45057003b2d970000daf6ff02cf26fe9dcd06fe136766fd7dae96f86d5aa6f6813616f64937a6f3a75206edeb2bf6ece3bdb6e8fcc266e73deb26e1205af6dce3ec56d9a959f6d20b6cc6cd40942
  | 6, 11 => 0x8117405280fe47ff80c9db0f7ffe4cb27fea7edb7fc8d17a7f6abf797f698f707f45c8f47f30a7b17ee5f2057ecd52bf7e5dc07f7e3d63547dcbda247dcaccc77d91eb287d61f5f77d3f5a427d378fa27d3358217cfe5def7cb0de5c7ca1c9567c84406a7c686d067c2cfebf7be1f3a47bcc9cb17bb6c85f7b9971867b3832d67b198e4f7aec93267ad10ddd7ab6d2f37aa7cff97a6f5a907a51b4bc7a4f38517a3f090879e623e079cf110c79c117b07998aeff798f89fc79352cd379221f7d790498fc78f8fed278f437b17895d058788e92447889a8af786c39b47807376d77f038ed7773aa347760244d76ddf3b576d224b476c4582a76c084467674a179
  | 6, 12 => 0x8a19a66b8a0dfda98a0383b389dfbb2689a16a3389861932891e12278913672588feb17588fa4db988cd5fa388bcbace8874d7d5885c0db58839d26a8829d6bd8828aa0d87ddfdd8876329508755af51874b8e4287395de686e47c0786c2221886a629f1868dead2868a24cb866974688649bcb486290ae58610ae9385f980f785c1cc4a85b0364685a0ec8085691e1a85572c8c8514bc118502bdb284d94d4984c11460846fe4bc845d07168459466c8444869b843161b5841c789e84171517840ced0383f9f6dc83c7b91883c6c29383ba4cf3837725b183742a3d834bdeab832d87d582ae15be825b8c1e8231d9c6823172d882027b8d81d06d338133ad6a
  | 6, 13 => 0x934213bf92e9f82e92a9604392a6654892a4c2c192a0cfd99211358891dd275691ca5e1e91b9a4fc91addaca9184dbf7917110c99160b94391440b27912ac2899120210c90831a6b906880149043d7499029d9b090235712901031508fcf34678f237c098f01c5668ed248148ea927698e8fa2cc8e8da95f8e54373c8e1c90338dfa1c268dcff1a48db760048da6c10d8d9760db8d8f1b4a8d806d848d5ab1208d07ff868cc723e78cc3c9ae8c95ff338c864e638c4842408c4382808c14dfd68c0ec8838c0de1d98c0271fa8bdbf11e8bbf96208ba159108b7e11088b37f3058b254ccc8af1e17d8aabccfc8a8854588a87b66d8a34f76c8a33ff138a1fdd04
  | 6, 14 => 0x9e4115379df2e2899d90abf89d05d7e89ce9dfc19ce677719cc617cc9c723a899c6a4db39c5ceb779c4c602c9c2ffba09be37dac9be16f2d9b9687a79b612b639b5bad729b30a2c69ae4a5339ad686ad9ad38a959acffaf39ac3ed139abb8a289aa49e809a7d2f589a0c8c6999f10e9c99eb939699bd0b2a99b22f4099aa48f3998ebbed996a758a98a83f5998564c2197a7848897a020fb975af622973b6411973a34a5972d59409727de2a9715a3aa96b47c5a9693276096053d6d95ff9a2795ef041b95e1267495d7bec695ae754995865e039571b0349562efe794e12b2594c4d1d49499a5d6946dd4e8946ab379940bba7a93bb99a09363fdba9363b98e
  | 6, 15 => 0xa8d05c84a88a1d88a8711726a854eb58a8018c47a7dfc319a7cf13d7a79509f0a77effbba779f702a74c35e0a74398d8a6d6417da6b34128a6b330e2a6b00b9fa689dbf5a683fe8fa66f1e2ca65e8d11a62567ffa5a17c75a597d4cea587a8bba524746ea4c4d2eaa489ef70a467f5eda460700ba43dd1f6a40c4f3fa3e4fa6ca3cce2d2a3c40075a3aa8a42a33eb44ba31ad738a30ad9b7a2aedc33a2a59e51a24627caa22099e1a2121118a1f0748ea1ca3707a1995719a1776605a157f9aaa13ec482a0fab926a0b43e3ca067d7469fe520039fe0613e9fdc3e859fc9cf029f4014449f3e59a19f3cda9b9f3279569f0d0c359eb63d339ea6c2f29e7d883a
  | 6, 16 => 0xb5396a11b5165039b4bfd560b4b7f768b49266e8b42cf38db3b24457b3757e7bb3754e44b3326547b305df9ab2b87085b2b818fdb2a00218b29015fcb27fcfc3b24ffbdab222ca6db1ddbbb0b1d8ef65b1d27a5ab1136b13b0d9a06ab0b2c6f4b080238ab054c2c9afea7b56af6e03ccaf29440eaeb3583bae4cf411ae48495bae146348ae11317aae00026cadcff0b0adc1d603ad2e8621acb588eeac9ab39cac8eddc4ac89cffcac434ff7ac3c988dac0f3c28ac072663ac0012a3abca2bd7abb56604aba24f39ab6912edab591127ab1f5bdcaaf85fbaaaf6e492aa8e55faaa8b22c8aa1c15f7a9dbbaafa9692410a94dd30fa943c218a9142651a8f0b9b8
  | 6, 17 => 0xc1b00d4fc1aba33ec11e68bbc02f65e0bfd79e5abfa8b5d5bf7f9a22bf5e68cabf0cd019bef7eb0fbed2f4d5be3330c4be0dae65bda9b333bd8febb0bd8c3d1fbd08aeacbcf3c16fbce75020bcd666ffbcc96a90bcc96299bc63a85abc4c1ab8bbd4b934bb682a3ebb61a7a0bb170330bae3eb25bad346a6bac2e71fba8571c3ba787eadba4015f4ba170c41ba1098a2ba04a7adb9f1c52db99d485ab99d1b60b98d7b49b98347cab9711a74b8efba91b8eac0d8b8ba750fb855c6e8b83bc209b83aff04b7a047d4b79e0472b6ef8c31b6de4355b6ddf5dab69eb56db69afa88b63d8776b61a5f48b5c75404b5b9addbb5af490db5966a8ab54c4e37b541ac43
  | 6, 18 => 0xcbd04879cbcee040cbc7734fcb9fd89fcb7e69fbcb0439e8cafe44c4caf0b401cadfa874cadc2f4bca4f699fc9d8d55cc9c0c485c9b93930c9a0c3cdc99be3d5c988bd7cc90e01fec90659b4c8d68dc9c8555dd4c83a010cc82f71dbc82b613cc803c4fcc7f6f96fc790d436c771b867c76e4c2ec730334fc713efbdc703f850c6c76742c6999b9cc677c57cc60a7666c5fd0490c5efdecec5e4224cc5d85151c5693652c55dc72ec4d2fb64c4c5f5cec48b5088c460511ec440a8b8c4326895c411d2c4c3949cafc37bc330c37339adc32b8212c3131f63c3096eb4c2fd102ac2e679e9c2d1725cc2c66bb3c24adc33c232de7ac1f2a3d0c1dcf752c1d9caf5
  | 6, 19 => 0xd8972f38d876944ad8121609d800986ad7e33091d7c8208ad7939174d75854c6d71bb7dad6c95db9d6aea5add64c1ee4d5ecf0fad5beaeb0d58f49a2d5658df9d55efb82d53f9017d4e73ac4d4d1b38dd49a237dd483bf89d42f64bed406f206d3f250b1d3ca03dbd3af67b4d39bd785d3333df6d30d1869d2f6bc70d2e99fabd23d35acd2141501d1eae7f6d1cedd2bd1847a6bd12fc961d117bbaad0cfc935d0be52b1d0a1b4fed07256edd03d85a0d013e11fcfb4d044cfab364dcfa9f867cf814f21cf4dc8dbcf337061cf305aa8cf1bb415cf16e621cdfd02b4cdc8256ecd9e00bccd223904ccb67022cc7d1510cc63d5b2cc2be02acbfa82b9cbdfb6dc
  | 6, 20 => 0xe2b16f43e2951aa3e228a5abe2236240e21de20ae2146329e213fe49e1fa9857e1f3c6d8e1b747eee177c72ce1779be9e1743613e11fee7ce0ed0eb8e0b759ffe0a44614e05cfcd6e059817fe054a0c7e04f6a3ee04b61d6e0431105dfc7e7e0dfba6080dfb6e812df530dcbdf450daadecedbbadebbf901de5e8bc8ddce5438ddb5c4a4dd835a12dd82b20add30e3eddcef24d1dcea2b18dcbe414cdc56cd99dbe06c38dba17cfedb9fb214db36c28adb3699ebdb1f5f0fdae60b48dae0771bdad214c4daadeaafdaa33551da814efcda761e65da124b37da07a48ed9f757bfd9d83442d9b32ff5d987feffd938d451d92fdb0bd8f471c6d8e98a24d8b7746e
  | 6, 21 => 0xec90ee1dec7303baec595a59ec4d4ae6ec4475bcec38ea0aeb980256eb8e683deb7d972beb6db66eeb578341eb2eb7eeeb221e76eb10b85feb045f26eafd6f8deafaacaceae21cf6ea6529e0ea5557d8ea05bfe9e9df8d55e9c5154ce9c1dd80e9bc40f4e99029dbe94e7e81e90eaa8de8f8a103e8908a34e80fd085e7eebad4e7b234eae7a1f8e8e7796d93e772a3ede756925fe74469afe7137f05e6c30526e6b8cae6e6a49fa6e6a1ba59e68eaed0e6610035e60cdf95e5edae37e552d98fe4dd538be4c8f2afe4c774e7e46ff27ae4538cf9e42a72e4e3fdf77de3fa2272e3c99959e37a1297e3637c56e360fc2ae30baf4de304dfe1e2f72818e2de9862
  | 6, 22 => 0xf852928cf81093e1f805289ff7be38a9f7aaea6ef7a692e6f75a5dc1f73451dbf6f83266f6db9730f6c269c6f69dc5fff69d374ff641666ef62f0c47f6255975f5e29066f5d5c05cf5a0b63ef59588a4f58ee2c9f565bf5df4eb54b5f4be49f6f4b5af9ff46c5354f42c5ba6f414de57f3eb99b1f3e6a242f3b04063f3639162f3613bbcf332daa1f306458bf2e76623f2839d4ef1ee60d2f1d39cfff13b551ef11eb76bf10bf010f0e6eb21f079dccbf04b2456f034a019f0268178efa3a15eef71b244ef5f1dbdef382796ef022395eef05e54eedb998bee8b6725ee70be08ee5c3bd0eddf30b4edccfd6eedb5bad5ed83fb04ed2150faece0d81fecba3d91
  | 6, 23 => 0xffe48adcffc21017ff6542a5ff15ea4cfedd779bfeb5b439fe989c30fe87e893fde51666fdd944f0fd8cf2d8fd7b7556fd4df6affd45b7b7fd3b43b9fd06baf6fceeb038fcc2caf9fcb6deaefc7891a0fc08fb28fbf52170fbf257ecfbeca1d7fbe29ad1fbd410d4fbb3c4f7fb968f5ffb2037befaf717fdfae718ecfacfb439faae0fedfaad4266fa6aef2efa5b4ee5fa11c831f94f3a61f94acfaef919a835f8dc514af8bc2ba3f86197da
  | 7, 0 => 0x73325e0071ebcc606f8827406e0c14b06de02a206d1977a06b7bd3b06b64ee70694c235068338cf064d3412061ec7a9061848aa05eac08505a82a2b05a6943005810d2f0545f51c05406a460533fba605197825050cdc2204fa6d9d04d7a42704acdd0d049fa28c047724df0474d6a1043d33b904375bdb042404050408974203f7947d03afd081036514f1035dd96e030e9c2002db817802da52b102d338cd028ca67a025a493c024cd286024a1804023fab94022b66b50207ae4701f69ec001dd076b01c1c6fe01bcd516018d11ba01770a73015f4010013c182a01387c5e0101eabb00d4b60800be802c00bcc889009978f50056d6c500400e470010041b
  | 7, 1 => 0xf27162b0f232de10eeac9300eea78e80ee552260ed4fd100eabbbcd0e5684bd0e49ffdb0dffa0f40d91965d0d52fdb80d4b6ee40d48f5a40d37803a0d3162b10d152e4a0d14f5cd0cd48c5c0cb5ec770cab5d3b0ca3f3010c95bf850c4e5fdb0c33bbdf0bf1fbec0bce1c110baeb4de0ba8a9e60b8dbacc0b7776370b70e1e80b66943c0b2ee8bd0b1096c10a6f545e0a5667000a5133e10a4a18090a1c88f40a0d2c4809f0a3aa09d144ce09baeccb09a199420994f476097f4255095537f9090ca4c608d775d308c04d1d089d45b60895d5190893c4d708771c1c086df8bb08359101082cbfe40814753607cb813407c644650750f592074e33b20749dc20
  | 7, 2 => 0x15bf0bfb15b4f3c5156abd5e15613a26155737d0152b3c711517a711150a5ed514fb7a4414eee25d14b2ecca149a4ea11461fdec140ddc32140309e813f695b113df462c13ac2e7a138bc72e138177d51357233a135548db133bd655132f46dc1318a14112b7be2112500195123727b51227f09d1205153611fb202911abb53011a51dd61182c6e91158bc8d1157991f114486f0112bfec51111909d1100bba2110084d010fd7efd10ef39b010c7913810c52f5410b47c75109959ad1099544e108dfb001082e40b107db0951061016810425b501039159510073cdc1005cc740fe3bfab0fe2f5fd0fd8b3870fa5885c0f5e8c8c0f4449ac0f3c26be0f39231c
  | 7, 3 => 0x1dd645d51d8f9a941d64beba1d2cb1601d25289f1d1a31a91cfa04b71cd131811c90e9e21c86a4701c8242da1c6d03511c6686f61c54452b1bff47e41bf318101bb028501b9b06e31b88df591b5deaba1b5aa7ce1b59c8011b4f49211af5031e1af092dd1ac88afd1ac71a951ac4e12f1abd9dc01ab002d21a758b3e1a0a201f1a0397ba19d6e25419af0e9619814002197692e6196c97d4195e48381929eff6191d814218f4e10a18b98c2018b26e2218963f0b18836164186e7cf51840553e181b6ec8180cbd0517da74f317d58bc317b15448178afc101764400a170706f51703801c16b566be166d087c16541029162f6148161fa33915f036de15ef0086
  | 7, 4 => 0x2708e524268316fa267e08c42675e936264982442614edef2608ac4425fd7cc625ecd70125e93e2c25999f73257d279f255eaa50255dffbb25492096252f45e3252c37e225044d2724e01f0f24bc32c9247496ea2405f5cc23efb98523450ca42344efdc22fc893722e7a8d122e4e37422a39c5a223ec96b2228c590222383cc2207657121f5914321dc168d21c06e8b21a79f7921883b572176a61621701c682163aa032161cccc213b8299213aaf85213a669721155e4a2112506520e5768320dc8f2f20dc7ec920ce3f9320b45b6820b14afe20805a1c2014b8841fd8901f1f904b671f743aeb1ed593121e7075b41e4d154f1e282b9f1e2327cd1de93ccb
  | 7, 5 => 0x2e19d2062e00b9d02df7aa6c2ddbe4da2dd212e02dbf2a542dba570b2d7eac952d6e622a2d4ca52a2cfd4cb22cd48a3e2cbfb75d2cb917f12cb0be4c2ca409f32c81bcac2c7da6542c75f9d82c6bacde2c4e3a172c46bbda2c2c2a242c0d41422c002f4b2bd39e862bd14d9c2b410c012b3290202b18b8892ad101ba2aca669f2aa950482a8f35402a7f6c962a71985b2a7192fc2a5af2ea29ebd86a29e31ab929de0b2229c9501129c7eff629c07ba329a1d6a7295c57112920d6ee290c466228e13c0c28b9c5e428b7dffc28b43be1289f0ccc289b6973282ec36b282452c327f479c127d55db22773e4862755466d2732ef802730f4cd2715934c27105714
  | 7, 6 => 0x3582312935747c40356a9e69355a85df354c0f9d354adb583532e67c3526544434eea3f0349f5943348ee9a334824e4b345c48993451beab340e40b1340c055d33e033d933d3506433be317233b3dc6c33ad9d7f33536a97333fecef3326806b331d2fe73314e75132e9deb632e05b1e32ce36b232ca5a40328aacd0322e923b322a4df6321b134a31f242ee317c7878316e3c87314ffb3e31373757311656bb310ad06530e763cc30d94a7a30b6f38d309c568e308f3f3f308ce931302c87ea302a0ae3301ff871301c9a442fecbbef2fd90f922fcd86512fc59b482fba48b62f6d42392f03ee1d2eee210f2ee484172ede81082ed106232e80ed852e1f778a
  | 7, 7 => 0x3e3f28e83e209aba3e1638a33e098a5f3e066e433dd895033dac6b2d3d8f84d33d75fd263d5db2783d5754713d292cba3cfa499c3ceaa2313c98eb5e3c7bdb083c4e5e4d3c40a4bb3c0909523bfbc27a3bf742e43ba52a863b9f59253b5da4af3b27d3a13af510bc3aa0418d3a9a5db33a9480853a8ed4723a57310839f7320a39f5ae2a39e6a09e399254443963a4d1393fefff393e4cc338df448338a8a08a3899b8e1387cf532383ffab6382d8f773820348c37c41bdf379a023e372044ff371fff31371be0213711f5633709d18b3705812c36dc39d836c90eb036948cac3640709b362828663620a03035fccdd635f43c8c35bd9f703592eb57358f846f
  | 7, 8 => 0x469151e1467bce40465d31f046373f9e4634668346051701460468d245eb319d459ded53456621344561370c4557a464451526ee44cda9d34473e2b443e12dec43b78a8843a4a4f9439a4236436960f9435b070242fccdc142f9159c42e4851042a5c7fd42774b7a426fdff4426118cd42581b1b424d2f5b424c735b423d3c4e4224a1e641b76904419fa155415e285e4155dacd411f08394109dfad40e06b1a40b04b7940a4490c40a1669c4095f97040437f4a4026f8e84021c0f2400d5dbe400269673fddda9a3fd8ec833fbcee743faff2113faa646c3f73c4e33f6527fd3f4ff09c3f36e8fe3eb53c103e9af0b63e94301c3e69ee7b3e6808933e51fe3b
  | 7, 9 => 0x4d4c66a74d0de4ae4d0203e74cc68be54cc3be474cc2b43e4cb7f0c94c9ad3b34c80d1ce4c4e31b24c4b76954c45545b4c3ee3be4c2e2dab4c0ca2c24bf3e4014bf1bf454bf0c2b24bef9b8c4bc432324bafb81c4b71999a4b5abdb94b3259c04b0721694aee95694ae30f134acd49174a993d914a4cbebc4a48e4f94a058ddf4a04c6984a01e74249ffafd249f8371f49ee266749cc1a8349a5c4ff4988577f49693c0a49376d6f49313e4e4910e1cf4902b95548df894f489636af4887d5014879a9734861424c4819470e47ef23c547ec0ca047a969a6478d5981477bc1ae4746a0d8473a6d92471e1eb246fbf37746ba482546a6e05946a5aa934697f60b
  | 7, 10 => 0x546713a054671320545cd279543b7cb6542a9fec5428bcff5427e82453b9b2f65396465d538785705385f47e5385eb4f537a4e36535b431e531f29fd52ff7b5d52dfc42352d7832f52bc8da35271f78f52444baf522c2f295214eb3152084b2c52083abf51fbbbb351ccfdab51c4dc135174bdf3516ca5ba51682e7a5152a00250fcb6f250fc017750f4e59f50d58166509cfade5064c44050429db54fa75aa14f968dac4f5a6fd74f4a256c4f2cf1304f09552f4f0945814ec6e29e4eb698334eb0c7724ea27c0d4e99d6554e8393474e5542564e3b44e64e10be834e089b954defa2b84deb64974dddb80e4dbdc7b54da171e74d7d314a4d750e5c4d5c157f
  | 7, 11 => 0x5b45a6f85b212d615b1b4a615b115fa35b04eb6c5ad097475aca5d735ab8a9c85a96d7c95a79a54a5a63a30b5a46de9b5a1effc55a1bbdf85a091b6659d9b65859cb464e59a1e079598830bf592b5eae5916f36a58fd7ae258d6963f58bcfd2358b42fe058acce9758ab8d105896b7bc5874c9ef583f9659583c42135830b881580aba2258039e4a57db40a857d412c657d2ba83578258d05761bc1b57378c385710d068570cca1556cdf0e356c28bb956ba74a2568580535679d04356793cdc565a3d77562b742b5625f8ff55fd478b55f3a7e155852e0a556da6c7555d6b785539a68b5525eb5a54bb755d54b65dcd54b215105498b4a9549473ae5478803b
  | 7, 12 => 0x628c736e62670b9e6245d4796228a123621984a861f81b1561db2acb61c7627361546abb60eabbc760d4322560a3fb55609ba3ab609a40646098d66d605ea918605add07604975df60467c2b60431aed60222eeb6014076860060e935fdec53c5faf8db45faa2c4f5fa624535fa494c65f83829a5f77abee5f6459b65f4b38035f1e84675f04a3105ef79c135ede85a65e97fd325e88f3ec5e5c21de5e0e26fa5dfc82eb5de4ec325da62f275d9c625b5d97f1e35d8ff6bf5d3db7035d3345b05d2b433d5cff8ca15cf286dd5cea96295cb715065c90af7e5c6f0df45c481ea25c4617e25bde18315bb9c0fe5b9b5a345b996a2d5b791fcb5b6624905b55415f
  | 7, 13 => 0x6814c4b1681308dc680e0b5967fcab5667ea8fe267e20fe067d44f0c67b873c367adb0e367abe44a6793ee46678d779c6768cb396767de4a6739e7116739968e6724a555671a23aa671091ff66f87fdc66d4511166c0728d6698afdc6676ba206673126166704cbc666e9a36664606fd65df9c0165cc22af65a7990f655c4e5a6555e60365448388652e1b4b651f5e41650a986e64fa4e0364a6aa8e649563b0645e3d006453730a644c16fc64499c7663c0e71a63b8c42c63b60f3d63b1314c639fcb4f639d7a8163965c286366802663519a7e6336757d631a3e71630fac1d62e9c1c962d6318562cc084362bc2e5c62b7c7fd62b4f35b629faa9d629c8ec9
  | 7, 14 => 0x6ee6355d6e9fdaee6e8e9c7b6e7e52106e74eb9b6e6a09a76e49775d6e47cf636e0cd92a6da404a86d6e644f6d44eb276d430db96d3cc8396d23cf5c6cd59e8b6cc879026cbcf2ac6ca5bfe46c873f416c3d6c836c3bd3fd6c39278a6be1a7606bd21ab86bab642a6ba0ff156b9ca6a46b6888696b42d3556b1330b16b0d71dc6ae37d0c6ad9b6196ad5748f6ac5e7666aab1d2a6aa0135d6a7fa3786a7bb2e16a75398c6a6b9df46a6772746a6356dd6a61a2966a4628e06a44d0bb6a3e19af6a161b426a0c86246a05ecf069c1909169be6e3d69b46fdc69a27c50699d8126695cba3069548d2469208471691e0169689eda766868a6b7684fbf5968330072
  | 7, 15 => 0x75f3438475f001ec75bace9775a2edc7758eedd3758859847571a8db74fb6bb774f44fdf74d7696374aa61f17484cbd37482deb27480d2477440f1177440dbf174391d8f7415db457413256c73ff5c9c73f21cfd73efa20173ad63de736c3eab73609e9973372e1873241c6272daf29072d87a3472d612d27244ecfb723ff34271faf0d171f898b371e4136671da6b0e71ac95c3719992447196453371686d2e71541dde715349d8713c77d0712fe8577108289170f57a3e70ac39d17098f8c170827fab707fa669706728aa7060cb4f7050cc06703bd372701734246ff02cf26fec830e6fcbe68f6fabc8ea6fa9bfe86f987e2f6f4a1e5d6f2dc9df6eec8df1
  | 7, 16 => 0x7ec9c7b37eb814087ea0af847e9f37be7e5eb0787e2ed4767e1ad5ed7df47ec27de6525e7dbcf1097da917f67d74283c7d6f894a7d6e9ad67d5dd97a7d315dcf7d2d79607d1806e17d15484b7cc86c177c8d73057c5b00977c29bb4f7bf5a1917bde17317bb6c85f7bb4e2777b6d9c4b7b6d87f27b62a7bf7b6214587b36f6787b103aa87a9173177a5716df79f9c50d79f15f8f79c81d3079c53e60795b686a794fea9c793bc0137905fcc978ecff3a78db4aa878c8bc0078b94480789571ab788c2ff5786dfc59786c56f37862d68977af50a9776a2b5377670e0577496a0976b5dcd0768b9554764d3db57640f6b97630d8f8762b9969760d2229760b2776
  | 7, 17 => 0x85721f6a8569583985646c2b851f22be850e5d3d84e98fb684de92318488c06e843161b584278e49841371a883e19bc583bf71ac83b377ea838cae8a838b64088387f403837dc91a8363c3f6834e0e8c834c2324833dca22830ea44383079e2782dab29782c9e5be82b0af5c82771924825b8c1e8257e1c4823546b78232e66481f1b00c81f05b0081ef19fa81c08e9b81a8695b8167be34815127ac814109e78111d53c810ec5a780e4306780e20b5980cedf9e80c6784c80c37e9880c359488089deb0806943d180503bf48049a7a57ff0659e7fda735e7fcdd5817fbcb9d87f8e9d3a7f7747917f6971e87f48326a7f348d087f12f1e07f0d29497ef04ed3
  | 7, 18 => 0x8bc6b8af8b90331e8b793b1c8b67488a8b5455de8b2a91f28b277e8b8afca5e58ad52bb98ad3bb518a9730b78a962e7d8a6cee148a475d558a304b448a224c288a1656d28a0de2bd89fc41b189f119ae89eea81e89e4b0f489d4400189c7895789c7447a899d86de8997b8878931b317891559d089031c778898b694888b0dc68888a2cb8881cc97885da740884f57a2883d2e4d87f02f0b87e3d5d287e29fff87cdf41f87b698fb87a82a1f879112a48778745f87596f2b875780d2874ec126870c485c8700b65a86e1dd8786d84bc286bb989c869c0aee865f7def865a602686453eb986280b6385fa77a885dd836685d188c985c3ded685b1d8b38574e552
  | 7, 19 => 0x941f261e9413c8879400e2b093d19d9393a98caf93952875938b73e293751dbb934ff48a93384e8a92fb6e8992dc81ee92bb609592b684689296efa9927b06c792646ea3924771119231eb73920ca6d891f26bdb91a5ca2891674873913862fb91327d4191068cda90eb9e8f9095308d9094369190312b629003d8178ff3586c8fdfe3ad8f2f8aec8eff01518ef1cae28ed8dd848ed3aa658ecc8e8d8ec7b0ec8e9d47588e9106df8e6302838e5910f58e588eff8e4b49138e42f68a8e3d634f8e26e5f78dcf754a8db72a9c8d8b33df8d81b37d8d28b2708cf992a08cbb13f68c79a40d8c50b03d8c4f1d258c3afb688c2a93978c13567c8bfbe3e68be58ad6
  | 7, 20 => 0x9bdf16c59bda45ea9bd7494f9b9703f59b9258219b6f9ad19b6995939b2dce579b29ce359b2248019abae1599a43ff869a0c8c6999b2b20c99b22f409996391b9994f8869991c45c993636ee991a12f19909388398e8341898e4747098b3d0b598a206619897bb25985f075a985e39879837c2d69836ef26982a83cc980f33cf9804a48898042dec97e3684197d1cea797b291b3974fdb089747c8749736985896fc498996ed6b4b96ebe1b896d72ef996d01321967d96ad967c8c2e964ecda7964c72dd96444fef9643a1c0963c85e896305e1095d1f82695c7433b95bb406e957a19a99553881e954a07bc94e8795694e377ec94726a86946f1f6a94463319
  | 7, 21 => 0xa277a2b7a235e5eea1fc13b2a1c22db6a1b636a0a1987d1aa18ed7a9a1405bb5a122a967a1177121a10dc0fea104efe1a0eca533a0c6aa12a0ba2447a09e7462a093d74aa05583c1a039bc45a01eb416a010042ba00e5204a00b55dda0004a119fd92c0e9fd8af6e9fcd5d299fa9c7779f8a2bb69f75beff9f67cab99f62f4729f487e6f9f1dec7a9f0e36e39ed42a8b9ec582679eab00239ea6c2f29e99c5e79e56811f9e4ff7719dfc23f69deb9d439de50c1f9dbc6a389daa7bcd9da3ed7a9d8462029d78660b9d77d2899d4e037f9d3f16bb9d3df8079d1c0c8f9cdf6a7d9cd5fbe69c926e6c9c8ac0209c72a3fe9c6d66999c6bc1339c33cacc9bea9eb8
  | 7, 22 => 0xa98d929ba97bb3e2a9744f92a95b1408a9114592a8fecf04a8fc3611a8cc5a0fa8aba0e2a87ecf47a87db859a87daad0a8758606a850f147a84c5cd9a8498674a82101fba7ff4628a7cbc393a7c76660a78d74c2a7752a14a76b4f4da74ed718a7352dc1a72eb4baa721479da70aed3fa6d7c214a6be957da6b0199ca6ae84b7a6768364a61af77ea5f6f302a5efc540a5e62087a5c927e6a5669223a54714f0a53f8738a511c71ca4b7b929a4b754d6a4acb5aba4abf9ffa4a82a3ca4a64c0ea47479b5a4686f44a440ff2ba4374f60a42ac53aa4132b1aa3fa867aa3c7f93da3aa8a42a3731f65a333f748a315c869a2ebb8d5a2df922ca2d4e431a2931cc8
  | 7, 23 => 0xb1a7c4f6b1838f47b177f412b1200722b1136b13b10ed706b102d437b1001cd8b0fc2df8b0e9a2f8b0e0351cb0ce6252b0cb711fb0af902bb0790a9aafe57d61afc9b9bfafa392a4af78aea8af552038af4a1baeaf2bc6ccaf2ac75faf196d51aee5216faedd696eaedbeef0aeb8f7e5aea16477ae47e3bcae45eeb5ae256aacae1a8a93adcd7a96ad972f27ad9390d8ad818e10ad40cc1bad21d1fcad0bd023ad0806d3ac9c6f7cac875790ac803bb8ac3c988dac2a5629abfef63eabbf31c3aba7945fab6a456bab49c28aab28cf69ab0e0fa3aaf7e2b6aac45fc2aab8de38aa9b752eaa82d705aa6f4d85aa4ba25eaa2e0ea5a9f37281a9c34916a9925c3d
  | 7, 24 => 0xb87a7005b86b004fb86683b3b84f911cb82ebfcdb802dc33b7cbe7c9b7a8f6efb77e8dbab7665f37b763de43b758a4ccb748a5b1b737b8cab72f4b60b71794e5b6fad8c9b6d32294b6c51793b6b7a92bb6b2555ab6b24b4fb69bbe27b657f013b645a547b643ffe1b61a2cefb60b5b9db6043fc5b5ca4c10b582fa4bb57ac8adb57154edb5627960b55e2d92b554a760b541d441b528746bb51ecd12b4734b87b45fa2a1b4122ae2b4002008b3fa7eaeb3909252b366fa9bb34d471eb34c3be7b3156a73b2f700ebb2e2501cb2d6c33fb2b9b9e5b2a312aab2a00218b29c2d66b299699db2671e31b24ec2e3b23ccd8fb2367835b226fdd4b222cc95b2069b61
  | 7, 25 => 0xbf1f539ebf12365abf114b76bec16e29beab9042be302c54bdd12a92bdc4de85bdb84f0cbdad5056bd842415bd5c6ceabd2da677bd1b77e4bd197d31bd0b25b6bcfe4169bcf80b4bbcc7e982bcaf6157bca4c4f0bc9c91b5bc6f13e9bc5ead4ebc5e719abc29ef1dbbf07120bbd4b934bbb4f983bba6d0a2bb6edc1fbb6e382ebb61a7a0bb5a3989bb5675ffbaf14e5fbaefafcfbaecd58bbacdc140bab5d615bab4727aba9621a3ba8add51ba6ddb7aba3e134fba39fcc9ba32c58cba11faf3b9e777f7b9b16abcb9a8cac8b9a66f90b96cd53bb9653685b9645222b9238bb6b92347fcb91d8767b8f9db6bb8ba750fb8b4c543b89bc33ab88ffe7db881a6f5
  | 7, 26 => 0xc62abf24c6293331c61b87aac61b879dc614d73bc5f87b2fc5e2b15bc5d82793c5c197f6c5b0e1c9c5a7e8ddc57c39f0c532c1fdc529e424c528d73fc51c6308c4f17c22c4d489a9c4c73bebc47ed87dc473b3dcc46975e9c469207cc45e967bc45d83d5c45b15b3c458f613c44c184fc406c3f6c3e5b604c3e00f3fc368bb42c3583e79c3248b03c319e2a8c2f94b2ac2daf057c2d474bfc2c898d9c2a74c09c24efd74c240546fc22ee1b1c1f906ebc18ac36bc183ab10c1739970c16eae9ec1522c87c1438dfbc106f368c0ea6344c0df4715c0d37634c0cca9bec0c437dac0b000c2c091d8acbfe01b33bfc803eebfad2d85bf851e63bf4284d4bf41d191
  | 7, 27 => 0xcd7fbe86cd6cb131cd68728acd2585cccd197cd1cd08cd63ccffafb3ccdf73f7ccbf29a0ccb8af21cc91f893cc7d1510cc4309eccc231894cbffae46cbc9f054cbc145bdcb8e127bcb76685acb4f5e73cb349801cae7dc61cabe2c2bca7e41f6ca7074eeca546425ca4f699fca466c84c9f3d846c9e8e892c9d34933c9c45eccc9bc0c62c928a34fc91fbe5dc91ee96ac90c165fc90933c3c900de10c8fd6fb5c8e2cba9c8da031cc8c688e1c8b6bf16c89278b3c87d6749c84f3e70c8457236c8144c74c7a0b93ec78a2c3ec770db74c76e4c2ec76aca4fc7552e9fc7049024c6da919fc6b414d7c6af14d6c69f7bf1c677c7a3c673f56fc66ef354c65854a2
  | 7, 28 => 0xd4e3be7bd4dfb9a3d4c51439d47d5a83d4468e80d43a869fd4138bfad4105bced40806fed3b30147d3af67b4d39eec29d35043ffd30f0835d2e4209ed2d8a8ffd2b65212d2a6e32cd28c47b6d28173c2d257e8b9d24b7a5fd2167cc0d20b4d0fd1e84d7ad1cce4d6d1c7e360d1c45b80d18f4277d18042d5d17ad107d1793065d17926fdd16ca0bed1452ac2d1345627d130e37ad10ff778d1072e93d0a665b9d09d5641d01c1dd3cff4101ecfea2560cfddb129cfad373ecfa6467bcf73c5f6cf5db29bcf16e621cf00b319ced3b44dceacdb4cce978d00ce95b829ce7d04d9ce766a17ce6b0b63ce16ae03ce0a5812cdfbffc3cded2489cdebb28ecdc18071
  | 7, 29 => 0xdbebde8cdbd14599dbca283cdbaaaeb5dba270bddb77fe59db73afb5db6dff49db43c94ddb3dab48db0ee384daf3b57ddad3f438daa86f83da868036da36c061da2fc246da1a3f7eda07a48ed9fde2d5d9c9b650d9b89b17d96e296dd95ef62fd93d87e6d8df48fdd8bdf33ad89c90c3d8918cc4d88dcbbed857b85ad852b343d825c4b2d809fbf4d7fb9027d7de06fad7dd9946d7809739d76f21ded75ba1add759f9b3d7473aaed73f0427d734ab98d70437add6f3b692d6e7a459d6e1497fd6de9e40d6c6c233d69eb6ddd698d3ddd69761b5d68cd170d670aa74d6637804d636b048d5e6dcbdd5b41e40d5a576d8d57fac65d557c3d7d51f7162d4f171c4
  | 7, 30 => 0xe2dcb27ae2d5ae63e2cbffe1e2a3a791e29557f5e287ab1be27b5cc0e263acd8e25821fce2547f24e24c29f7e2435519e200ad7de1d5d790e1c39079e1b9431ae1acba96e17a3a08e16004fee14d27b3e09835b3e077ba9fe054a0c7e0431105e02abc3be023d4e0dffb111edfd0b776df99d6a4df954e93df56b2f6df4f26fbdf3b2c89df0fbfd0df0bc77bdef95fb1deeb28eddecd5889de9849e3de92f440de91cd35de8ede08de579bb4de4dbcd2de3e5131ddea6151dd56d418dd4c907edd22f5f6dd10cae8dd06e3d7dcf7f3d9dcc898cddcbfe345dc8f68bddc8e32f7dc79da45dc5f3d6ddc56894adc4190f6dc350b94dc1426dadc0b8b92dbff3966
  | 7, 31 => 0xe9f6b717e9f1eafae9eb6b25e9cd159ce9c558dfe99a86a9e97f9331e95e1494e928e2c0e8e13f4fe8cf8ba4e8ce8d80e85a7ff3e85192bee843adcfe816f84de8081150e807bb1ee7bd6f55e7780bf7e77177a8e75621b1e74ae463e7091277e6ed781be6e489dbe6e10c11e6d3c175e65553bee6527f1ce61c5f1fe5f3b30ee5f2c308e5e3417ae5ba8c6ae54e6e14e542f83be52b27bee529538ce50cd6afe4db98e8e4c8f2afe4c7cb89e4c367d9e4af6b02e4ae5858e4a90531e4966ad9e46f7636e42fdaa0e40d1f0ae3f8c59de3b089eee3ac285ae38f2d78e38d9811e38b94d5e37a1297e3518b52e34e74c9e3042079e2f73a11e2e0d701e2de9862
  | 7, 32 => 0xf10bf010f100029ef0fc1004f0da96b2f0d31038f0a4ef4bf09b91cef065101ef04f03a7f03f82fff00fbc35eff24528efc95a94efa703a7efa360c0efa2a6e3ef9e2f1eef7db586ef502352ef3f2384eec09033eebc63c2eebc20afee803053ee769129ee2e8df6ee2ae944ee28865dee04b134ee0296c1edf34286ede9b39eedc3c90ced7b3b92ed35b18eed302c67ed13ceafecf958cceceb1d3becd30ed8ecb91f5fecb46044ec9c2465ec99ef6dec7303baec59b270ec1d97a3ec066234eba52384eb94bda0eb813c55eb6db66eeb5983d4eb584f55eb295266eb222eefeb045f26eae06abceac36ef1ea90c059ea5edef2ea363b9dea00f266e9fc7aaa
  | 7, 33 => 0xf6b5bc52f670f085f67021e0f667a76bf66671a5f654bea4f6386451f62cdb18f6071419f5f0060ff5ece40cf5d4c644f5c74da0f5bc9284f58eacb7f58549d4f57ec026f5471d38f545a6acf53d07daf533c067f51725eaf4eb32edf4d2a7daf4b303e2f49b5184f48e01d5f4211c37f3f82decf3a28d70f39a89e8f390d9c5f38d8efef38807c7f37abb24f378519af3733036f36f07c6f36dc269f2f55546f2d31e8df2cbede1f2c6f385f2c6d5c1f2afb1f4f29802e9f278c164f2751edcf26e0304f25261f5f233664cf21939acf1fe0360f1e868f8f1ce1097f1bbb429f1aec63cf18c155df16b38adf1529954f13b551ef136cbbdf1338859f1167821
  | 7, 34 => 0xfedd3cb7fe935de6fe347e57fe24198cfe1f5591fdfd4d15fde47742fdbf5418fdaefc54fdab2932fd93ab53fd87d69ffd676c26fd3ce5b2fd366cfdfd25f2d7fd1e8df5fc57229afc47648bfc2c86cefbfcc571fb945e59fb88fb78fb84f944fb824577fb7bd62efb7615a3fb618a39fb50f6a5fb3fb836fb3e6e67fb31eed1fb2abd33fb16a3affb00d120faf320d2fae848f5fad69d61facfb439fab0dfb1fa739070fa5536affa546e3bfa350ebbf9c44b15f9b38880f983ac7ef9611aa0f93a5051f90e8f31f8ec3765f8d9e37ef8a762a8f8a6c318f85b0967f83c89b3f82e5cddf7c43d1bf7813a1af76b0da0f73451dbf7153a95f6fb34a4f6edace1
  | 7, 35 => 0xfffea3a6ffc21017ffbcdb8bffaeeb31ffac810effaa18f5ff949e93ff945926ff86098aff46578cff454294ff3d1588
  | 8, 0 => 0x1b7dd38d1b2750f31ae554351a51558f1a3039c41a28899f196939d2196926bf18ed5c0818b98c20180f157b17b15448179ba5681723715416ed244d15303b881512820214755aa7141f8fdd140ddc3213ec0a3313b478a212d88d17126ac74e122bc8a911c9fc5911b6e00f10dfc44d109989db108cbea2108a262d106602d20feca8e60f1c517e0ecd7e060e9187990de1f81f0d4c5b2b0cf6d6570cda57470cd4669f0cd29d6b0c11c00d0bedd9ed0b8161930b5d6d290af1fed60a9f6c030a5133e10a4a180909d69a7109c8d28f0907828d08cb2a3507a3890606940e5505c078cc0545f51c0544cdf602f5fddb01dd076b01737d880122554d00f26ece
  | 8, 1 => 0x3a9cdd1a3a2919be3a1aa6c2392a12193889bf72387f886f36fa74a836aa1577366d394b358f846f352ef43834bd92e333dbc03533ac4949335495453265f799323532a731c32ec331c1895d30797d6f3069bd2d30452eee2f6254932db401b12d2b64b72c9d909e2c8c60822c8995d12ad2a9b42aa950482a5066c52900b4f728a5bcb427a4a9782781934226c74c06268e2ccc265c55042595651925029ba324f1d90e24c639ab249d63ef248349f223f30f8223d4986c23937e8522f2b3902232fccd21f40ce020bd10b42085ba6f204508b52029837b1f28e87e1eb180c41db36f6a1d291e511d0c61251c8b4a7a1c3bd1d81c1a73291c1160c61b9b06e3
  | 8, 2 => 0x560409b255e7a0d655da71805514da2a54bb116253fc1e2653fb90b35325690852b235145271400e526f455b52652dd5516466395123e019509cfade50429db54fc5f4ae4f85907a4f4e6d214f1c75a54ed13bb34e31041e4cfebf194cae6cf64c8d80f44c50a0f34c1adfbd4bba97004b43cfa04a7e3c954a258bc548a30f48480f820f47c09368479295b94716cec646f3f1d646d9577145d1eda14541e84844aae8624433319843cb0728438a01154307780a41e4c453417604ab40fd5c89409f8ab43ff13d583fd89f2f3f1911403eca17bc3e51fe3b3d88f5423d084ce73cc117773c8ae61d3c847ce43c5cd0913c2d8a3e3c05e1c63bcc4b8e3b458d6a
  | 8, 3 => 0x752fd48174e1c74f73e927a173be14ec73ba132f73a4843a7278be2071e530e771e3fb2171cfa26f71801e4470227bd6700149d46f1f7e7a6f0e63416ef5db166ea16f056d7b8cdc6cd46e566cb455396bf5ec266bee9c076be2999a6afb3f026a75398c6a20792e699990036952e2d96941528868f8c50e684ad96a67d73bec679b211f6722ad00664b1a336640f86d64ede01564d6e24c644d152063e020e463d8096f625e958d619f6a4560c081b7608a602b60364b42602cf47e6013f4555fecffb25f938c875e5337df5e0c87405c6c86d75c5597f65bf5441b5bcd8fcd5b8a9b545b1760205a0f56b159bf3e1358bcfd23583d6cc1574ecf1556713ef9
  | 8, 4 => 0x9048e8fc8f95124e8f8b65ae8f0950aa8ed4acb68e349d828e3118c78dbf9f568d8425078d452c7b8d29a2818c27a7848c0b847c8b607f798b1d15ca8ae474e18ac1d3288a89889188c8f86088c3fb858828e6b7881c49d687a84624877f470c8726336286ac8c488646d6de851f22be8513d73f84fccbd184d2c17584135e9583b31a7d83490ab08319913682fc9636824f20f6816c4ed881127705810644fc80c37e9880b185228077f719801c3ae380067e947ff4ae5b7f2d59fd7db0481d7c3a52057af98ef17ae964887ac3e1087a98c0657a5ac6337a076bf27a05332c78e4f5a278ba6f2e779b444e770282c07670aa4e764d3db57596bf2d759045d8
  | 8, 5 => 0xaaea7c7eaa6baa8baa51426ea99d0106a906a98fa8fc3611a8aceb64a7cbc393a77db8c7a64e8b36a5ef21d7a5ef1c78a57263d1a55b949ea558841ea4c92733a3bd12ada3ac4ce7a38fee89a2729855a1a94993a0cd3e61a0c6aa12a0bdc985a08ce91fa039bc459ee8568d9deb9d439ddb52d89dc6e8679d717a869ca6bdbc9c33cacc9c31e4e49c0a3ca09bea8a5f9bce994c9b0e758499cced0999ca9ecb99661cd897e4107297de4ccf9790a9e096ccd29d9660873495cb9afe95546bd094ffe11f94ea215094dbd1b4949b0abe9492ddb29437159c938a46819353153f923c767591aceac4919d2cb590dec3a2909701199094369190761323906c6bd9
  | 8, 6 => 0xca86cefdca5896e9ca446c1aca1e5d15c9d81675c98e47ffc8fabac6c87c4895c8357a45c7abb727c66c1ee5c660988fc634e73dc5ca4838c5825014c575c09bc52d073fc5234e7bc3753fb4c33bcbb0c3101f35c2d474bfc2c42a54c2157f87c18ac36bc182a07dc181f24ec169a7a0c11b76cfc088584ac026c9e4bfd6d0e9bfb0bb14be769f18be620e8cbdf9dc12bdf4d4f6bd880469bb9f4a6ebb553d6fbab4727aba11faf3b9a45e1db96ac126b9653685b93140c9b8db3bf4b806c79fb7f96484b7794bf6b3c7f7b0b3bd8432b399a266b1f1f8aeb19e29acb1838f47b141b29ab0b06ff8b01ce2bfafe37ca7af8e44b8ae08364cad7136f2aba7945f
  | 8, 7 => 0xe5f2c308e5685c65e4ee680be45de151e3412cc1e2760958e2182b15e1f09bdde1edd638e183f5d5e149ac2be08821eae042b81ddfcb65f5df3e7096df1b03fddeae0fc1de8d3599de53bb01de355179de1a1845ddce86eedd44ebefdc51bba1db4ac3addb27b5cbdae1e332dab6ff36da2371fdda067d68da025fd3d963f390d8b0cf2cd80e38fad7c5a81ed7c3a15ed7a6873cd676da41d6494dafd6363344d5f72ec6d5994774d505ba3bd43a869fd4034cd6d3f99519d3bd1fd5d35f5289d358ca24d304bc80d2cbc550d2b37aa2d0ab1f49cff609b7cfe49c9cceca0d03ce63f497cdef810bcddc3d11cd95c2e0cca5cfb7cad7f953ca965058ca93785d
  | 8, 8 => 0xfffdfc59ff0a3806fee14d72febb539efe971ab2fe96364ffdf4a2a0fcbe9363fc8f5eb8fc4e4806fab21684fa359d84f9eb2bdaf9d0f0ddf8ec2452f87f3071f8350b36f7a272fef75ba0adf6b22f67f63e7977f542c7dcf4fa5cf0f4cd7418f42e45c1f2937f2df28c5bebf0ef3257f071128bf06727cdf05ab396f029aa86ef6fa679eecba126ee12c54deb7d2b56eb49700beac36ef1ea0c25f7e95ac8b5e90f7b20e8c274a3e7baf5ffe7311744e6c3db03e6527f1ce62388c3e5f93c5d
  | 9, 0 => 0xfe971ab2f92dd199f61649e1f582bca8ee12c54de5f2c308d43a869fc02871debc1d1430ba47a138b749d50ab40748eeb03b1c5fa42346309437159c8f8b65ae77cbd18269904ec95d017f514e31041e49134c5c46d957713ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf154a76850bc67278
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00a0a0a0a0a5a5a5a5ffffaaaaffffaaaaffff0f0ff0f00000ff00ff0000000000cccccccccccccccc
  | 0, 1 => 0xaaaaaaaa555555550f0f0f0f0f0f0f0fffffffff00005555ffff5555ffff5555f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccccc0000000000000000ffffaaaa
  | 0, 2 => 0xff00ff00f000f000f0f0f0f00f0f0f0fffffff55ffff00005555555555555555ffffff0f0f0f0f0faaaaaaaaaaaaaaaacc00cc00cc00cc00a5a5a5a5a5a5a5a5
  | 0, 3 => 0xfffffffff0f0f0f0ffff0a0affff0a0accccccccc0c0c0c0f0f05050f0f05050ffff5050ffff505000f000f0ffffffff00ff00ff00ff00fff0f0f5f5f0f0f5f5
  | 0, 4 => 0xff00ff000f0f0f0ff0f0f0f0ffffffffffffff0fffff0000ffff5555ffff000055555555aaaaaaaa0000ffff0000ffffffffffffffff0000ffffff0000000000
  | 0, 5 => 0xffafffafaaaaaaaaf0f0a5a5f0f0a5a5ff0fff0f000000005a5a5a5a5a5a5a5a3333333333333333ff00ff00ff55ff55ff00ff00aa00aa005f5f5f5f5a5a5a5a
  | 0, 6 => 0xffff0f0fffff0f0fffffaaaa00005555f0f0a0a0ffffaaaa00000000ffffffffcccccccccfcfcfcfcccccccc88888888a0a0a0a0aaaaaaaa000000000f0f0f0f
  | 0, 7 => 0x5555ffffaaaaf0f0f0f0f0f00000fffff0f0fffff0f0ccccccccdddddddd000000000000fffff0f0f0f0f0f0ffff0f0f0f0f0f0f0000ff00ff00ff0fff0f
  | 0, 8 => 0xafaf0000afaf0000ccccccccffffffffaaaaaaaa000000000000000055555555f0f0f0f000000000ffffffffaaaaaaaaf0f0f0a0f0f0f0a0ffffff5555555555
  | 0, 9 => 0xcc00cc00ccc0ccc0ffffffaaffffffaaaaaaaa00aaaaaa00ffffaaaa00000000ff11ff11ff11ff11ff00ff00ffffffffccccccccfcfcfcfccc00cc00ffffffff
  | 0, 10 => 0xf0f0f0f0f00ff00ff00000000ffffffffa0a0a0a0ffffeeee00000000f0f0e0e0f0f0e0e00f0f0f0ff0f0f0f0fffffafaf0f0f0f0ff00ff00fff0fff0
  | 0, 11 => 0xfc00fc00fcfcfcfccc00cc00eeaaeeaaffffff00ffffff00ff00ff00ff00aa0033333333303030303333333333332222f5f50000f5f50000fffffffa00000000
  | 0, 12 => 0xccccccccffffeeeefafafafafafafafaf5f5f5f5f0f0f0f0fffffffffafafafaaaaaaaaaa0a0a0a0f0f0f0f0f0f0a0a0cccccccccccc0000ccccccccccccccff
  | 0, 13 => 0xff00ff00f000f0ccccccccc0c0808000ff00ff00a000a0a0a0a0a0a0a0a0a0ffff0f0fffff0000ccccccccccccffffcc00cc00fcf0fcf0ff00ff00fa00fa00
  | 0, 14 => 0xcccccccceeeeeeeeccccccccfffffcfccc88cc88ffaaffaaf000f000f0f0f0f0cc00cc00cccccccc0000f0f00000ffffff0aff0aff0aff0a0000555500005555
  | 0, 15 => 0xf0f0f0f0f0f0c0c3333333300000000afafafafafafafaf0a0a0a0a0a0a0a0af0f00000ffff0000cc00cc00cc00ffffccffccffccfcccfca0a0a0a0f0f0f0f0
  | 1, 0 => 0x3333333333330000f0f0a0a0f0f00000ff00ff00ff00ff5500000000fff0fff0ffffafafaaaaaaaa0f0f0a0a0f0f0a0a00001111ffffffffff55ff55ff55ff55
  | 1, 1 => 0xff00ff00ff000000afafafafafafaaaa00ff00ff00550055ff00ff0055005500ccffccffcccccccc0f0f0f0f0f0fffff5f5f5f5f5555555500000000ffaaffaa
  | 1, 2 => 0xaa00aa00aaaaaaaaff00ff00ffaaffaaff00ff00ff00ffff00000000ff0fff0fffffa0a0ffffaaaaffffffffffffaaaa3333333311111111ff00ff00ff33ff33
  | 1, 3 => 0xaaaaaaaaffffffff00000000aaaaaaaa0f0f5f5f0f0f5f5fafafafafaaaaaaaaf0f0f000f0f0f000cccfcccfcccfcccff0f0f0f5f0f0f0f5ffff555500000000
  | 1, 4 => 0x555500000000ffff0f0fffff0a0affffffaa000000000f0f0f0f0f0f0f000000000005050505ccccccccc8c8c8c8ffffffff555555550000000000005555
  | 1, 5 => 0xccccccddccccccddeeeeeeeeeeeeeeee88888888aaaaaaaaff00ff00fffafffacccccccc40404040cccccccccccc8888ff00ff00f000a000ff03ff03ff03ff03
  | 1, 6 => 0xffffffff0f0f0f0fcc00cc00cc0ccc0cff00ff00ff5fff5fff00ff0050005000ccccccccdfdfdfdffffff0f0ffff00005f5f5f5f5f5f5f5f00000000ffffeeee
  | 1, 7 => 0xf5f5f5f5f5f5f5f55555555550505050ff00ff00aaaaaaaafffffff0fffffff00f0f0f0f00000000ff00ff00ff03ff03afafafaf00000000ccddccddccddccdd
  | 1, 8 => 0xff00ff00a000a000ffaaffaa00000000000000ff000000ffccccccccccffccff00ff00ff000f000fcccccc00ffffff00aaaa0000ffff0000ccccccccccccc0c0
  | 1, 9 => 0xccccccccffffffccff00ff000000ffff00000000fcfcfcfcff00ff00ffff0000fffffafafffffafa000000f0000000f0ff00ff11ff00ff11ff00ff00ffffffaa
  | 1, 10 => 0x55555555ffffffff000000005f5f5f5f00000000f0f0f0f0ffffffaaffffaaaacccccccc0c0c0c0c0f0f0e0e0f0f0e0eccffccffccffcccc00ff00ff00ff0000
  | 1, 11 => 0xcccccccc44444444ffff1111ffff11110f0f0f0a0f0f0f0accccccccffeeffee05050505050505050a0a0a0a0f0f0f0f00005555ffffffff0000afaf0000afaf
  | 1, 12 => 0xffffaaaaffffffff000000aa000000aa000050500000505000ff00ff00ff00aa5f5f5f5f0f0f0f0fff55ff5500000000333333332222222200ff00ff00aa00aa
  | 1, 13 => 0xf0f0f0f0f0f0f000ffffafafffffaaaa3333333303030303cccccccc80808080f0f0f0f0fafafafaff00ff00ff00ff33cccccccc55555555ff00ff00f0f0f0f0
  | 1, 14 => 0xf0f0f0f0a0a0a0accccccccf0f0f0f0ff00ff03ff00ff03ff00ff00ff05ff05ffffffaaaaaaaaaaffff0303ffff0303fffff5f5f0f0f0f03333333333333030
  | 1, 15 => 0xf5f50000f5f55050505055555555ff00ff55ff00ff55ff00ff00ff00f000ffffaaaaf0f0a0a0ccc0ccc0fff0fff0ffff0f0f00000000fffffafa00000000
  | 2, 0 => 0xccccccccecececec0f0f0f0f0f0f0a0a5555555500000000fff0fff000000000ffaaffaaffaaffaaaaaaaaaafafafafaff55ff55ff00ff00ff00ff00ffffffcc
  | 2, 1 => 0xffff0000ffff5555fafafa00fafafa000f0f0a0a0f0f00000000aaaa0000ffffff00ff0055555555ee00ee00eeeeeeeeff0fff0fff0fff0ffffffffffffffafa
  | 2, 2 => 0xff00ff00ff00ff0fccccccccaaaaaaaaff00ff00ffeeffeecccdcccdcccdcccdcc00cc00cc00ccccfffffffff0f0a0a0cc00cc00cc88cc88ff00ff00fffcfffc
  | 2, 3 => 0xffffccccffffff55ffffff55f0f0f0f0f0f0c0c0ffffffff50505050ccccccccfefefefe0f0f0f0ffffffffffffffffffafaaaaaccccccccfffcfffc
  | 2, 4 => 0xf0f0f5f5f0f0ffffccccccccffff0000ff50ff50ff50ff50ff01ff01ff01ff01f0f0f0f0f0f0f0fffffffffffffff0f0cccccccc00004444f0f000f0f0f00000
  | 2, 5 => 0xf0f00000f0fffff0055ffff0055ccdfccdfccdfccdfff00ff00ff00fa00ff00ff000f000f005050505050505050f0f0f0f0f0f0f5f5ccccccffccccccff
  | 2, 6 => 0xff00ff00fa00faffff0000ffff0f0ff0f0f5f5f0f0f0f05555555555550000cccccccccccccfcfcccccccfcccccccffffff0f000000000fffffff0f0f0f0f0
  | 2, 7 => 0xff00ff00fffffff0000005050000050500000000eeeeeeeef0f0f1f1f0f0f1f1cccccccccccfcccfffffffff00000055cccccccccdcdcdcdffffa0a0ffffa0a0
  | 2, 8 => 0xccccccccccddccddf0f0a0a0f0f0f0f0cc00ccffcc00ccff000f000f000f000f00000000ffffff00ccccccccccccdddd00000055ffffffffffffffff00001111
  | 2, 9 => 0xff00ff00ff11ff11cccccccc0f0f0f0ffff5fff5f0f0f0f0ffff5555ffff5050ffffff00f0f0f00000ff00ff00ff00f0ffffffffffffff00f5f5f5f500000000
  | 2, 10 => 0xff0fff0fff00ff003333333320202020ffffaaaaffff0000ff00ff0000005500a0a0a0a0a0a0aaaa555555ff555555ff00000000ffffffaaff00ff000a000a00
  | 2, 11 => 0xfcfcfcfcfcfcfcfcc0c0c0c0f0f0f0f0cc00cc00dd55dd5500000000fafafafa0000005555555555cc00cc00cc44cc44ff13ff13ff13ff13aaaaa0a0aaaaa0a0
  | 2, 12 => 0xfffffefe00000000ff00ff00ffa0ffa0cc00cc00cf0fcf0fffff000fffff000fcccccccc0000fffffff0fff0fff0fff0ccffccffcceecceef0f0f0f0a0a0a0a0
  | 2, 13 => 0xfafafafaaaaaaaaafffffcfcf0f0f0f0ffffffffffffffaa01010101010101013333333332323232ffffff00aaaaaa00cccccccc08080808f0f0f0f0f0f0f3f3
  | 2, 14 => 0xfffffffffcfcfcfcffffeeeeffffeeee0055005500550055ffffffffffffccccf0f0f0f0f5f5f5f5ddddddddddddddddffffffffcccccccc5555550055555500
  | 2, 15 => 0xfefefefef0f0f0f00000000033333333ffaaffaaf0a0f0a0ffaaffaaffaa0000ffffffffeeeeeeeeeeeeeeee00000000ffffffffff00ff00eeeeeeeecccccccc
  | 3, 0 => 0xababababababababffff0000ffffffffffffffffffaaffaaececececececececfffafffafffafffaaaa0aaa0aaa0aaa01111111111111111ffffaaa0ffffaaa0
  | 3, 1 => 0xfffffffff0a0f0a0ffffffaaffffff00fefefefeeeeeeeee00000000000000ff0303030303030303fcfcececfcfcececfcfca8a8fcfca8a8fffffffffff0fff0
  | 3, 2 => 0xf0f00000f0f0f0f0fffffafaaaaaaaaafff0ffa0fff0ffa0fffffffff0f0f000fff0fff0aaa0aaa0fffffafaffffaaaafefefefefefefefefafafafaf0f0f0f0
  | 3, 3 => 0x5555555544444444fffffefefffffefefffffffffffffff0aaaaaaaaaaaa0000ffffcccc00000000ffffccccffffccccfafafafa00000000a8a8a8a8a8a8a8a8
  | 3, 4 => 0x333300003333fffffffffffafffaffffffffececececccccddddccccddddffffeeeeffffccccfffffcfcfffffcfc0f0f0f000f0f0f00cfcfcfcfcfcfcfcf
  | 3, 5 => 0xdddddddd00000000ffff0000ffffaaaa00000000000f000fffff0000fffff0f00000000000003333ffaaffaaff00ff00005f005f005f005ffefefefefcfcfcfc
  | 3, 6 => 0xffffffff0a0a0a0afcfcfcfcccccccccdcdcdcdcdcdcdcdccececececececece5555505055555050ffa0ffa0ffa0ffa0cfcfcfcfccccccccf0a0f0a0f0a0f0a0
  | 3, 7 => 0xf0f0f0fff0f0f0fffffffcfcffffcccc0000005500000055aaaa8888aaaa8888aaaaaaaaaaaafffff1f1f1f1f1f1f1f1aaaaaaaa888888880f0a0f0a0f0a0f0a
  | 3, 8 => 0xf0f0c0c0f0f0c0c0aaafaaafaaafaaaf0f0f0f0f0c0c0c0cfffffff0ffff00000000111100001111eeeeeeeee0e0e0e00000000000ff00fffff0fff0ff00ff00
  | 3, 9 => 0xffffeeeeffff0000ffffffffaaaa8888ffffeeeeaaaaaaaa0000000003030303fcfcfcfc00000000e0e0e0e0e0e0e0e00e0e0e0e0e0e0e0effff00ffffff0000
  | 3, 10 => 0xffffffa0ffffffa000000000fffff0f0fffffcfcffff0000aaaaaaffaaaaaaffcfcfcfcf00000000545454545454545400000000111111110f0f0c0c0f0f0c0c
  | 3, 11 => 0xffffeeeecccccccc0000000f0000000fffaaffa0ffaaffa0fffafffaf0f0f0f0fcfcfcfcfcfcccccffffaaaaffff8888aaaaaaaaaa00aa00ffffffff11111111
  | 3, 12 => 0xffffffffaaaaaa00ffffffffffa0ffa0fffafffaffaaffaaffaaffaaffa0ffa0fffffffff0f0c0c0fcfcfcfcececececffffffaaff00ff00fcfcfcfca8a8a8a8
  | 3, 13 => 0xaaffaaffaaaaaaaaeeeeeeeeececececffffffffaaaaa0a0ffffffff00550055aaaa0000aaaaaaaaffffececffffececffffffffe0e0e0e05550555055505550
  | 3, 14 => 0xf0ffff0aaa0fff0aaa0eeeeeeeeeeeeccccffffffffaaa0aaa0fffffffafffffffaffff3333ffff0000ffaaffaaffaaff00ffffaaaaffffa0a0
  | 3, 15 => 0xbbbbbbbbaaaaaaaaffffffff03030303f0f5f0f5f0f5f0f5ffffaaaacccc88880f0f0f0f0f000f00f3f3f3f3f0f0f0f0ffffffaaffff0000ffffffffffffa0a0
  | 4, 0 => 0x5555444455554444ffffffff000000fffffafffaaaaaaaaaddddddddccccccccfffffff0ffffff00fefefefeaaaaaaaa0000000000550055fff0fff0ffa0ffa0
  | 4, 1 => 0x5000500050005ffffffff000f000f1313131313131313ffffaaaaff00aa00ffffffffffffeeeefff0fff0fff0ff00fffffafaffff0000ffffaaaaffffaa00
  | 4, 2 => 0xfffafffafff0fff0aaaaaaaaafafafafffffa8a8ffffa8a8fffffffffffffcfcfffffffffefefefe0000030300000303fffffafafffff0f05555555555005500
  | 4, 3 => 0xfcfcfcfcfcfc0000000055550000fffff0fff0fff0f0f0f0fff0fff0fff00000eeeeeeeeeeee000000000000a0a0a0a0ffffffffa8a8a8a8eeeeececeeeeecec
  | 4, 4 => 0xf0f0f0f0c0c0c0c0a0a0a0a000000000f0f0f0f0f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x18110480e06940602c0003c1950180502c0903d4030180505800501c0c0141800140605c1600012501805058000514070540b044145018010280002140704c06044125034060040a00140701805044105018050000f03940d0300102c005018050280902140701805000045
  | 5, 0, 1 => 0x1c060142c0ad4060a80b0000f50182902c0003d407018050002850182709800049407094110480e5034240140b00140502c0008c225084200441203941f0780100012501805058000494060140b0440f5018050581d0494060040b0000f501c050601c00140706c05060005
  | 5, 0, 2 => 0x1c06014090b14060040b0d400501c0500010089406014000b03450180502c0003d40700c020140050180505833049406014160482b501416000120894060140b0c80f501801000310c14060bc2d0440e501c060142e001407030050602b50942d0441203940201801000125
  | 5, 0, 3 => 0x800b044120ed4070300506011501c0c0143a001407018050442c501c0c00418001407030050003950183805800049407018010002c50842002c1105141f00c370040050d8060140b0014070301800019501c0c01418025407018050402b503005060000d1407018000b0195
  | 5, 0, 4 => 0x1c060040004140d01805028095018050581104940d0300502c0950180502c000fd406004160001250180502c0f0ad4070180004019501c06014090414210803e0441250140b0000f08941f0f40c00400501805000100d14060140b0f00f5018160001206540601416024125
  | 5, 0, 5 => 0x71000602c115
  | 6, 0, 0 => 0x1c1e014110480e60185002c4f04834601c4e0180b0444d6130060040b0001460184b02c0004834601c061280b04414601c060040b12412601c030180502c486018430001206430601c0102c0011c12601c0102c4604822600c06028000643460180502c450ac4460180510c0904830601c030dc0502c1161080701805104006
  | 6, 0, 1 => 0x1c030185c02800601c030180502c5b601c060140b0485a601c5902c00048196160030180502c00601c060140004857601c0c0180b00056615406004000480e601c061280b118146150030180514c00601c050c812038226000060140004852501c06004180001260840c0140b00034601c0502c33048226144060040b000126
  | 6, 0, 2 => 0x1c061a0000480e6000060140b000235018051181203834600c060140b19c34601c030184a02800601c06014660281160f40c0140b00034601c06014650502b6190060040b00063601c060146218412601c060143a00012601c060140b18012601c0617c0b00012601c060140b17812601c060a40b0001460845d02c11048346
  | 6, 0, 3 => 0x1c0602c000486f601c03018050286e607c06014430cc12601c0602c000486d601c051986c0ac2260184a0f80004834601c060a80b000146034030180502c096084070300b00019601c6b014000480e6084070300502c09601c060146a0480e60180502c690483461080706c0502c00600c0602c4606434601c060140a074126
  | 6, 0, 4 => 0x1c060143c0480e60180502c7704834601c3d0300502c09601c37014000483960180502c7604834601c060140b1d412601c0602c741cc1260140b000121c834600c060145300034601c030dc050ac0e605c0b0001208834601c061c40b04412601c060140b0c870601c060141804412601c0c0180519400601c030184a02c116
  | 6, 0, 5 => 0x1085d0180b04445600c060140b00081601c8002c1105022601c06014000487f601c060143e0487e601c060147d0ac7c60140b1ec0005034601805120120383460185002c0904834601c060140b1e812601c0602c790486f601c06014001e044601c061181203819601c0c0140b0ac70601c3d0300b00019601c030184a02c466
  | 6, 0, 6 => 0x1c4a02c120ac2261080502c3211422601c0622c1203856601c06004000488a60180102c4605034601c0507412038226018050000e1c03460180502c002243460184a02c0004888601c060140b04887601c06014860482b601c030188502c0060184a198001b03460184a02c0004884601c83018050000e601c0600400048826
  | 6, 0, 7 => 0x108060a4001140e601c060143e04887601c060140a0ac70601c06240000480e601c0609c0b00012601c0623c0b1a812601c06014002380e60180b0001223434601c0511c120ac0e600c060140b02408601c8c02c000482260180110c0004830601c4a02c7304822601c0602c7704819600c060040a00034601c030182a02c006
  | 6, 0, 8 => 0x840c2600502c00601c060141800070607c0610c0005019601c060140903870601c011640b0001260180b0441225c3460845d0800b0441262580b0001208834607c060144302414600007018050002c501c062540b0001260180502c0004894624c060140b0003462484c0180518800601c060140b05091601c06014661b07e6
  | 6, 0, 9 => 0x1c060140a000a0601c06014110488a60140b0c81208834601c240140b0502b60189602c0027c9e601c06014120ac9d601c060140b07470601c06000140385660184a044120383462484c018050000e601c06014002700e601c0602c9b04414601c060000e06470601c060140b26814601c030180526400601c0601411048826
  | 6, 0, 10 => 0x1c06014620482b6294060140a00012601c062543e00012607c060143e02412601ca60140b000126294060144100012601c0601400048a460184a1181203834600c060040b11834601c060a80b0c812601c06014001b0a3601c06014a20480e60180500045038446284070900502c006014000487808834601c060143e118126
  | 6, 0, 11 => 0x1c200180b0441460180a00012064346034030180102c0061280b00014088346248070900502c006108060140b0f04560180502809048346084070300102c00601801098000480e60180510c11048306018290001203834600c060140a04434601c020180500012601c03018a902800601c062a00b000146034060140b000a76
  | 6, 0, 12 => 0x19007018680006c601c06004460480e601c06014661186c601c3d0300102c006150060145300012601c0b000121582260180502cae2b4346018ac02c0004834601c0c0900502c006000070300506000500c060140a11834601c0623c000500e61084c018050280060189602c120ac34601c060140b2ac14600c4c0180502caa6
  | 6, 0, 13 => 0x1c060143e2a812601c06014330480e601c062d00b00014601c030180502c9a601c061700a00012601c060140b0485b60184a02c7704834607c030184300019601c060140b2cc12607c0600400048b161740602c4804834607cb2018050241261900701805000b1600c060140b000b0601c030180502caf607c030180510c096
  | 6, 0, 14 => 0x1c060140020870601c150140b0001460188c02c000503460184a02c730503462dc0601426000126018050f8610483460180502c3c04834601c060e00b2d81260184a02c140ac34601c062d40b0001260180502c6704834601c061280a00012601c3802c0004822601c0502c141f822601c030180003856601c060140b0c8146
  | 6, 0, 15 => 0x1cbc0189b04412601c060040b1dc126000120381908834601c060140a1b812601c0c01400038706014090480e08834601c0602c6a048196034060140b0241261ac0100012038bb601c051940004822601c062e80b00012610806014002e40e60140b1241208834601c03018a802c00601c0502cb8048226084070300502c116
  | 6, 1, 0 => 0x15003018050000e601805198002c434601c030189602c00601c060140b30812601c060e00b0482b601c3d0300502c1160180500014038346030061280b00034601c0502c003041460180514c0004834601c060140b3001460140b0741208834600c060040b000086248070300502c00601c06014bf000be6018bd02c00048346
  | 6, 1, 1 => 0x108060040b000636108c60140b00022600c4c0182902c00601c0604412038c560040b0001208830601c0600400038706018170001203834607c060044300014601c0602c3c04819607c060e04300012601c060140b3101460185002c1104834601c0600012038c360140b0003108834601c370140b0007060180502c0027c086
  | 6, 1, 2 => 0x2dc6b01400048bb600c063200b00034601c0502c46050226294060140b00070601cc702c0004822601c062140b00012601c060b4110480e60840702c9b04412601c06014000c430600c060140027434600c061280b0ac34601c060140a0502b60185002c4604834601c060e00b0cc12601c4a000120382260180502c0003c446
  | 6, 1, 3 => 0x1c0601466024b1601c060a43e00012601ccb018050282b601c0602c11048ca601c060a80b00012601c03078050000e60180b00014158346248070180510400600c06014620003460180b000191c034607c060043e0001260180502c091c034601c03018c902c00601c030300502c2b600c061280b1cc34601c0c0180502c7e6
  | 6, 1, 4 => 0x1c061700b00070601c063380b00012601c1e0140b0482b601c06128120ac0e610806014321140e601c0602c7304897607c370180100012607c01000121b022601c6b0140004839619007014001b02260180502c090480860180502c46048cd601c060146104839601c06198002c41960180102800048346018cc02c00048346
  | 6, 1, 5 => 0x1c061280b00070607c030180110c00601c060143a18412601c030180502cc4601c0602cd1048d0601c030180027419601c060141103870601c1b0140b0502b601c06128730480e601c5d0184104412619007018052886c60180502ccf04834601c03018050249d601805000120381a607c060144304414601c24014000500e6
  | 6, 1, 6 => 0x185009800048d5601c030180518809601cd40180502c0060180534c120383462484c0180502c09601c0301805000d2601c8002c11048226018010009c038bb607c06004660006c60180102c330483060188f02c00050346004000480e2ec22607c0609c0b00012601c060149900012607cb20180100012601c060143a1a8126
  | 6, 1, 7 => 0x1805028110483460180502c3304834601c062a40a00012601c030180506000601c0c0180502c4660180502c0035c4460180b0004506444619007018051b02b60180102c00048d660180502c09114446018960001203834601c030186200019601c060a4660006c601c050502b0382262484c0180b0001960180519400050346
  | 6, 1, 8 => 0x7c030180510c11601c050006c36c22601c060140005082601c060140b04891600c37014000383460180502846048346004000480e0883460180500012368346248060140b000d96014660006c088346034060040b000126018050f8120ac346018050c81203834601c060040b1a812601c0502c00050d8600c0602c00158346
  | 6, 1, 9 => 0x1c0b0001238022601c0502cdf05022601c033780502c00601c060040b0f012601c0301805000dd600006014160001250180502c00048b0601c060140b2bc1260300502c001c034601c061940005019601c060140023839601c060140b37012601c0602c00050d062dc0601400270bb60184a0001403834601c0601465024146
  | 6, 1, 10 => 0x180b0001230c34601805218000483460180510c0005030601c05198091b0226018051986c0ac34601c0601418000e5601c030180b000e46018050001238c34601c0602c3304819601400048c1038346130060140b000446018050007d1f034601c063880b04414601c060140b050e1601c060001203856601c0605c3e000126
  | 6, 1, 11 => 0x1c063a00b00012601c060146c0acdb62dc06014120acbb6014110480e08834601c030dc050240e601c060e0000480e60180b0441231434601c06014141f80e607c0102c000502260180102c001c034601c0623c6200012639c060140b00008601c0c018050ac0e601c240146500014601c660006c06422601c0602c11048e66
  | 6, 1, 12 => 0x7c0510c120ac2260140011c12038346014460480e088346294060140b0001460180102c0004808601c061400b0482b601c0c02c0006470601c0c0140b02470601c0600466000b1601c063a80b0001260181710c0004830601c2902c00050226248070185c0280061280b0001208834601c060140b3a412601c030dc00038196
  | 6, 1, 13 => 0x1c06014120ac39601c060007d1f019615006014000480e600c061280003834601c060140b048ed601c06014091f47c60188002c1105034601805028001c034601c062540b1a812610807018050282b601c062540b18412601c0605c660006c6018051241203834601c060140b3b0146018053ac001b034601c06014b80480e6
  | 6, 1, 14 => 0x1c4a02c0904822601c030180118800601805000122743462484c0180102c00601c0b000121bc22601c0502c121f822600c4c0180502c32601c060140b048f0601c030180502ce1601c062180004819601c6b014002700e601c5d018ef044126018050741203834601c060148602412601c03018010009d601cee0180502c006
  | 6, 1, 15 => 0x1c05024470480e60140b1dc1208834601801000120383060180102c0011444601cf31740602c11601c033c80502c00601c063240b0001260180502c111c034601c061700b00014601c060143a0482b601805028000d008600c0601443000306018c802c000483460900502c0005034601cf1018050001460180500031038346
  | 6, 2, 0 => 0x180502c7727c9e60140b0502b0883462484c0180502800601c06014460500e601c060143e0c812601c0631c000480e601c06028000647060180502c461c034601c060140a02470601c0601466044b16018051880004834601c03018051f80e6084071740b04414601c0011c1203819601c061280b00014610806318050000e6
  | 6, 2, 1 => 0x3e0030180502c09601c060046500014601c06014001f4f7601c06014090489d601c030dc0500082608420014000480e60180502cf6048346000070180500010501c060140b0d400601c03018050449d601c063d40b0001260185002c0005034601c0c0182902c00601c6b014120ac0e601c063d00b00012607c0c0180102c006
  | 6, 2, 2 => 0x1c060040b0cc12601c063f00b00014601c060146202412600cfb0180102c00601c1702c0005022601c0601400048d2601c030180518811601c060140b3e81262484c0180502c11601c030184b02c00601805028000d09e601c2402c000501963e406004000480e607c0610c000486f601c060001227419601c240140b024146
  | 6, 2, 3 => 0x1c050009c03822601c03018051180e601c030dc010000e600c4c018050240e601c060141800012601c030184a02c0060189602c090483460180102c00050bb601c01198001b022601c063f40b04470601c06014660c86c601c0502c460482260180502c1111444601c06044121340e601c061880004819601c060143e300126
  | 6, 2, 4 => 0x1c06004001f47c601c24014000480e601c25014000480e601805001021b03460183802c000483460180502c141f834601c064040b0441460190002c0004834601c0601465044146030060140b0ac34600c061400b00034601c0500012038ff601c060145300070601c0c0040b00070601c030180a00056601c060140b000fe6
  | 6, 2, 5 => 0x180502d070483460180502cb804834601c062540b0482b601c0602c000508d601c030180500106601c060143e07412601c0c0140a00070601c06004860001262840502c0041422601c0601400048dd607c0605c4300014601904014000483060184a02c09050346108060140b0000f60190302c0025c34601c1b0140b0482b6
  | 6, 2, 6 => 0x1c0600012038e060190902c1104834600c060040b000bb601c0602c7404412601c0c0181702c00601c030180502c776018050280005034601c060149c0ac0e6420070180502800601c05198111b022601c0602c00048e4601c06014180ac70601c0301805188aa62484c0180502caa601c0502c4804822607c0700c37014006
  | 6, 2, 7 => 0x1c06014000490d601c0c0140b0447060188f0f80004834601c060040a0007060180510c1d04830601c060e00b02412601c0502c1216c2260140b0001243034601c0642c0b00012601c01000470480e60180b4280004834601c03018052a80e601c060a40b0f012601c030dc050440e6150030180502800600c0c0140b000346
  | 6, 2, 8 => 0x1c064400b00012607c200180b04412601c060a80b0f012600c060140b1f8346000060b40b04412502c460481908834601c0c0140b0003b601c06014111f47c607c06004000500e601c06014660746c6154060040b00014601c0343c0502c006284060140b4142b601c064380b04412601c0502c3205022632c060140a000346
  | 6, 2, 9 => 0x1c240040b0001463e0030180102c00601c060280005019606c0502c000503460180502c4605034607c030181710c00601c062580b44412601c06004000489d600c061280b02434601c060140a02414601c060148604412601c0602c00048d0601c060a4000500e60780502c000483460180b124120643460184a00012038346
  | 6, 2, 10 => 0x7c060144300070601c06004620001260180502d1604834601c060140b1a814600c060144100034601c4a02c110482260191502c0004834601c060140b45012601c030300b00019601c062540b44c12601c060140b048e1601c5d02c110483b6448030180102800601c030300502c09601c061a00b00014601c060bc050000e6
  | 6, 2, 11 => 0x1c06000120386f601c06014121f80e601c061280b12412601c060140a04470601c060f800048d0601c4a02c4604822619006014001b034607c06014430485b601c05044470480e601ccb0180a0001960180502c000480f601c0645c0b00012601ccb018050280960180510c00048306014000500e08834601c6b0140b000146
  | 6, 2, 12 => 0x1c03018a902c00601c0602c46050196018051dc120383460180502d1b04834601c1b0140b02414601c060143e18414601c060140b0f014601c1e02c000481960180b0441213434601c1e0140b02412601c06128090480e600c4c018010000e601c061c4110480e60180500012468306464070180502800601c060140b460126
  | 6, 2, 13 => 0x1c0623c0004839601c03018290000e601c240140b0441461080502c450ac2260180502c48050346018054740004834601c06014110489d60942d014000480e60188002c11048346470060140b0241460182902c0011444601c0c0180502c3260185002c4904834607c03018010000e6154030180102c00601c1b02c00050196
  | 6, 2, 14 => 0x19007018001b019601c060141221c0e601c0502c1d05022601c061400b13c12601c060146204412619007018050246c6018050580004830601c030186802c0061080602c00114e0601c2a02c0004822601c000500e06422601d1e0180b0441260180509800050d5600c060140b11834601c0502414038226018050502b038346
  | 6, 2, 15 => 0x13006014090480e601c0605c000500e603006014000383460183e0001206434607c064100500014600c4c0185c02c006018050f8090483460189602c1104834607c060140004852601c0623c3a00012601c031ac0502c0060182a02c001144460180502c0003c45601c0602c8b0505663ec060040b0001260140b0009f0889e6
  | 6, 3, 0 => 0x1c03018fd02c11624807018050282b61740604412038346018010980004830601c030180b11819601c060a80b0482b60180502c460491f608407030050f800601c030180502c3c601c060280004856601c06014460480e601c030180502c676018050006c36c34601c062400b0001460189602c4604834607c060040b0cc126
  | 6, 3, 1 => 0x184a02c110503460180102c4904834601cee1ac0502c00600c060140b120346108060140a0003460040b1181208834601c060140b48470600c060140b2a834601c061703e00012601c060140b1a412601c064800004856601c06254000480e60180b000123803460185002c0004834601805000120389460180502cdf050346
  | 6, 3, 2 => 0x184a02c4605034601c060140004906601c060140b288146018660006c064346488070300502c0060182f0b4050000e601c060040a00014601805198091b034600c060140b024d9600c0601426000d5601805000120e434607c0601443074146084071743e04412601c061283e00012601c06014663b06c600c060142b038346
  | 6, 3, 3 => 0x2dc06000122ec19601c064940b0441460182902c0005034601c0c0180502c1d601c06014091b0db62dc0601409048bb601c064900b00012601ca6014000480e601c030180b22c56601c060140027470601c0c0180003819601c06014622a812601c060152300012601c0502c0004872601c0c018050240e601c030300102c006
  | 6, 3, 4 => 0x1c060e00b04412601c06014480480e607c0510c0904822601c060146200070601c03018170000e601c061400b02412601c06014aa0480e6150060140a00012600c061280a00034601c0c0141802c00607c03019040140060185f02c0004834601ccb0180102800601c060006c36c1960180502c5e048346018010980b000146
  | 6, 3, 5 => 0x1c060140904839601c03018054a400601c1e0040b00012601c000480e15822601c03018050602b6018051841203834601c06128660006c6108070180a00019601c0502c9a048226108070180502809601c030189002c00607c430001206422601c06015280480e601c0502c7b00014601c06015270001260180502d26048346
  | 6, 3, 6 => 0x1c06014320500e600c061280b04434601c060140a04414601c060141216c0e6470060040b00014601c060140b0cc1460180b000121bc34601c030192c02c0060192b02c000483060182a02c0005034601c1b0040b00014601c060040b1181461ac050001203834601c06000120e419601c052fc004a822601c063f03e000126
  | 6, 3, 7 => 0x19007018010006c600c061280b118346284060140b0009f601c0602c000488d601c060e800048196448060040a00012601c060143a02412601c010001403822601c0601400050da60180502c7504834601c030300502c1160180b1d07304834601c060143e0502b601c03018050287e601ca802c0004822607c030180510c1d6
  | 6, 3, 8 => 0x1c060140b4b412601c0602c1104897601c9602c00048226018010f80004834607c070f40c0140060140b0241408834601c06014bf4a82b600c060042602c00600c060a40b00034601c930180502c00601c060141802800601cf3018050000e601ccb018050281160180510400048346018460480e06434601c0605c0b0cc126
  | 6, 3, 9 => 0x1c06128460480e601c030180102c46601c060a46200012601c1b0140b0441461080500045038226130060140b000a0613006004000480e601c1e0140b0441260180502c1221c34607c06004000492f601c06128110480e601c034b80502c00601c0602c0015870601c6b0001203819602c000501908834601c6b014090480e6
  | 6, 3, 10 => 0x1c060140b4c812601c0602c11050c5601c030180502c3360181702c000503461280b1cc120883460180b1dc120643460180502c3211444601c051640b0502b64c40601400048306284060146500105607c06004000480e601c370140003870601d3001805000146000060140b0000f5154060040b0001261280b0482b088346
  | 6, 3, 11 => 0x1c060141600012601c060153500070601c030180502846601801198001b034600c060040b000d9601c062580b0482b619007018050446c60180509849048d5601c03018050ac82606c0502c0004834600c4c0180502809601c4a02c0005022601c0c0140b00134601c03018050c80e601c060140b4cc12601c0504414038226
  | 6, 3, 12 => 0x1c060141d0500e601c061280b1dc12601c5d0180b12012601c060a8000480e601c06004001b0db60192b00012038346018050009c0383462dc0600400048bb601805060001c0346150060140b00070601c034d80502c006018050f811048346248a50180502c00610806014450ac0e601c060140b1a812601c0c018010000e6
  | 6, 3, 13 => 0x1c1b0140b0241262945d0180b04412601c060140b0f012601c061280b0502b601c5d2c80b044126108070180102800601c060140b19c1260300602c0006434607c0110c0004822601c030dc0502c2b6030060140b02434601c0502cc4048226018050009f0389e6018050f84604834601c0602c0004937601c5d018660446c6
  | 6, 3, 14 => 0x1805198111b034601c060140b4e412615406004660006c60180502d2804834601c06014610488a601c062540b02412600c0605c0b000346084f9014000480e6470060140b02412607d380180100012601c063f40b04412601c061280b1cc14601c1b02c0004819601c060040004839601c060143e1a812601c1e014120ac0e6
  | 6, 3, 15 => 0x1c0c0184a02c00601c06014660282b60189602c0005034601c060043a00012601c0c018050440e601c060009c03819601c060140b4ec12601c062f40b00012602c00048560883464e8030180502c00601c06014092700e601c060600006470601cf1030060140060147b0001203834601c0301805028aa601c0601418024706
  | 6, 4, 0 => 0x40b000140883460184a0280004834601c061400b044126018050007805034601c06014661846c60180502c3205034601c0502c000c4226018050cc12038346018053bc000483460180502c1216c34601c061a0660006c601c06014111b0db62dc0601411048bb601c03018054f0006018011181203834601805198461b0346
  | 6, 4, 1 => 0x1c06014180482b601c060140a0013e601c030184a02c2b601c061400b11812601c06014110483960180502c460493d601c060140b0008e62840602c00414196108070180502811607c06004bf00014601c6b004000480e601c0605c000480e601801000121b0306284060140b02505601c03018050740e607c0510c11048226
  | 6, 4, 2 => 0xc060140b00141601c063300b00012601c060140a0487e601c060143a0441260140b000c105034601c0602c00050566284240140b001056500030180502c0060180102c770483460193f02c0004834601c06014180006c601c030188c02c00601c030184a02c73601c03018c802c00601c06015290001260180502c16000126
  | 6, 4, 3 => 0x140b0441408834601c060e00b0001462dc071ac0500012601c240140b00070607d31018050001460182d02c000494460184a02c0004943607c06004000487c601c030180502d42600c062580b0003460180502cc2048346084070300502c6160840702c11048c560180502c0011444600c4c01801028006108060a80b000456
  | 6, 4, 4 => 0x19007018290006c60140b1181408834601c0c0141800070601c20018110480e6018c60140b0004461901f018010006c601c0301829028006128000480e08834601c062543a00012600c06014001e034601c6b014110480e600c060140b0c8346108070180521800601c060140b33c12601c064940b04412607c0301801028006
  | 6, 4, 5 => 0x1cee018050000e60182a02c000483461080502c0035c22601c1b0040b000126018000500e06434601c06014123b40e6150060140b00014601c06014620c8126034070300502c0061080b0004506422601805024140383461080502c0911422601c0502c1238422601c0601465000146030060040b0003460180502c49050346
  | 6, 4, 6 => 0x1c0601400048da601c060041800070601c06014120ac82601c050487e03822601c0623c3e000146130060140a02412601c0502c000510c601c060140b51c12601c030180b000566470060040b00012601c060140b0cc1260180502c1d050346014430001208830600c0601546000346248060140a00034601c5d0180b514126
  | 6, 4, 7 => 0x1c060a80b02412600c060140a0ac34601c0631c0b00014601c06128000500e601c030183802c0060184a02c001c034610807018050009d601c06014662886c601c06014120ac8a60180102c000503060184a1cc1203834607c060154800014601c060140a1181260184a0482b03834601c06004002700e60180b1cc1225c346
  | 6, 4, 8 => 0x84200140b00014601c1b0140b04412601c030180519400601c4b02c0004822601c06014c00480e601c03018054d4006034070180502800600c060140b12434629403018050000e601c030180502cb86248070180a000196284060040b00105624807018050280960180510c120ac30607c0601416000126030060140b044346
  | 6, 4, 9 => 0x1c030185c1880062484c0185c02c00601c06014180447060180510c3304830607c06004001b014601c06014c40480e601c060140b1f870600c060140b07434601c062540b04412601805024b90480e601c0602c00048c3600c060000e064346524200180b04412600c0601418000346030060140b11834600c0601409038346
  | 6, 4, 10 => 0x1c030185c0000e619007018170006c601c051181203822601d4c0140b00014601d4b0180b044126018050f80005034601c0602c111341460180502c1224434610807018290280064e8060140b000126084980140b00014601c030181702800601c4a02c0004822601c060140a2a812601c06014112700e601c0602c000494a6
  | 6, 4, 11 => 0x1c0301805060096284060140b045056448030180102c006084070300502c2b6018000480e15834601c030780502c0060180b26c1104834601c030184a0000e60180502c9a0483461400b0001208834601c060140a0007060180100014038bb601c060153c00012600c060040b0003060180502cdc04834601c0601441000706
  | 6, 4, 12 => 0x18380001203834601c060140a0000861080102c0011422601c063200b000126018a802c0004834601c240140b00014601c0653c0b00012601c060140b53812601c0502c00050ff601c060140a00044601c06014003f80e601c060141d0480e601c0301818000196018052fc004a834601c065340500014601c03018c702c006
  | 6, 4, 13 => 0x1c1b0140b00070601c060140b1187060185002c120ac3460188f000120383460145902c00050346500060140b0001260040b000122ec226130060140b02470607c03018010006c601c030780500082601c0502c7704822601c060f800050196018e802c00048346018010001403834601c3d0300502c2b601c060143e024146
  | 6, 4, 14 => 0x1c060140b3d812601c030188002c116019090441203834607c0510c0005022600c0600400038bb601c0602c00050e0601c062fc004a819601c5d018110500e601c060140b5081260180502c123b43460189602c0004834601c06014bf0252a600c0601400208346130060040a000126108060140b00023601c06540000480e6
  | 6, 4, 15 => 0x1c060e00b074126248070180102800607c1710c000482260f406004000483061280b0241208834607c06004bf00012601c030180502832601c065500b00070601c060a40a00012601c06014000503960140b0487e08834601c060143a00153601c0602c1104952607c060040a000126190070180502800600c060140b001516
  | 6, 5, 0 => 0x1c060140b049566078050001203834601c0301805024826018050584300012600c0600400038346000060b4110480e50184a02c0005034601c5d5540b04412601c030900502c00601c0502c1c00070601c5902c00050196018050441403834619007018050c86c601c051640b02414600c370140b0003461080502c11114226
  | 6, 5, 1 => 0x7c060040004958607c060040b118126108060004503819601c0655c110480e610806014091140e601c06014123840e601c030300506000601c060142b03870607c06014430502b601801000b90480e6018051181403834601c030180020819601c060140b2a870601c062580b02412601c0600012038d0601c060143a000146
  | 6, 5, 2 => 0x800502c000483b61540102c0004822601c030dc0502c09601c060e00b00012601c0602c000506f601c060140b0015b601c060140b0507e6000210800b04412501c060a80b5681260840702c110484d6018051980a00034601c030180b000e0601c6b014000500e601c065640b0001260180502c3500034601c06014610500e6
  | 6, 5, 3 => 0x1c1e0001203819601c060140b57412601805028120ac34607c42018010006c601c1e014090480e601c290001203822601c03018010600062480701805028116018050006c0d15c601c060f80004856601c060a80b04412601c061280b024146144030180102c0060180502cfa04834601c030dc0b00019607c0100012038226
  | 6, 5, 4 => 0x18050600004834600c061280b00034601c0602d61048e0607c5d0184304412601c030180502c5a607c060056000012601c06014ec0480e600c060141103834601c6802c000482260180502c4904834629406014000480e600c061700b0003460180502c770503460180557d5e0483460140b000470483460140b11812088346
  | 6, 5, 5 => 0x1c03018050281d601c0502c000490c601c060140b05087601c0612c000480e601c061980a00019601c0617062000126130060040b00070601c060146602809601c0602d0a000126108070188002c11607c030180510c2b60180502c003f834600c06014460383461084c018050000e601c060043e000146034060140b024706
  | 6, 5, 6 => 0x1c0b0004704819601c0b1181206422601c0623c000488a601c0502c3c04822601c06170000480e601c06004bf0012a607c060040b00070601c035900502c00601c060140b58c12601c031ac050000e619007018050746c601c06198001b0566108070180502832608407030050000e6019621d00004834601c0605c0a000126
  | 6, 5, 7 => 0x140b1201208834601c060140b11814601c0602d45048c5601c0601418024126448060040b00012601c030184a02c09601c030180506011608407174110480e601c0602c4904819601c06128000480e601c8c02c00050226130060140b02414601c060a40b00070601c030180b0006f601c030180502c7e60183810c00048306
  | 6, 5, 8 => 0x1c060143e04414601c0623c660006c601c011640b000146108060140b114e1601c060140b458126018500001203834601c064540b00012601c062540b0001460180b1d0110483461740602c1105034600c060140b1dc3460142600012088d562480701805028aa6014120ac0e08834601c06060000481960180502c3c114446
  | 6, 5, 9 => 0x1c063f0000480e610806004001140e601c050001203872601c170001203822601c060140b0000f607c3d0180100014607d040140004822607c06004000486c601c1e0140004882619007018050006c601c03018010008260196602c0004834601cee1ac050000e601d301740604412601c0b22c1215822601c060140b594126
  | 6, 5, 10 => 0x180502c00049516018050001222834601c060156800012601c060140b2a814659c030180502c0060189602d1104834624807018050009d60180b00012340346084200143e0001260191002c000483461082902c0011422601d4c0140b00012601c9002c000482260189602c77048346018050001220834601c06014bf0452a6
  | 6, 5, 11 => 0x7c0510c1d04822601c060140a0c812601c06014662c42b601c0b000141582261280b044120883460180502c6105034601c0502c0027022601c030180502c466084070308f02c00601c06015690480e60180502c1238434601c060140b4a014601c030dc0102c0060182702c000483060180502c2b1c034601c060140b120146
  | 6, 5, 12 => 0x34060040b00070601c06014090488260180502d1804834601c062580b04412601805198001b0346018050487e0383460184a02c4904834601c030180504482601c060140b0505b61280b1181208834607c07019090441260140b0004508844601c0631c660006c601c0502c00048ff601c051640b04414601c1e004000480e6
  | 6, 5, 13 => 0x180b1181406434601c062580b11812601c06014090488a601c0c0141800012601c06004660280060180502c3c0503460145902c0004834610806014111140e601c030195402c0060042602c0004822601c0605c0b00070601c0c0140b0012f60a40b000120883460184a0241203834601c03018050ac9d601c0600012208196
  | 6, 5, 14 => 0xc060140a02434601c0602c00048e0601c051940005022607c070780500012601c060140b0496b601c03018051882b629403018050280062484c0180502c2b6294030180510400601c060001222819601d6a0180b044126
  | 7, 0, 0 => 0x1c060140b00012111c9201c030180502caa7108070182a02c00049c070180502c320481470000700c060142b03981f01c0502c0005022701c060140b000700d1c075b8060140b00012701c5d0180b04412315c0010807018050280065b40700c060140b001c420140b0001208834701c060140b000125b1c0001c030180502caa601c030180b0006c065c0007c0510c00048226
  | 7, 0, 1 => 0x1c030180502c0a045c060140b5c80005034701c060154802c00051d7101c060140a00012701c0640c0502c00279c070180502c0005170707c060040b00012039c0001c06198001b0196190070180502c1d049c07019030156f02c00701c061980b00012159c070040b000120502270000701805198091b18070180502c110487c70000701805000120e58061280b000120d0d57
  | 7, 0, 2 => 0x70182902c000518000184a02c0004834601c0602c0a00012065c060140b0001256034707c07018fc02c00049c070140b000125d42275d0060140b000120d1c073cc060140b00012701c060140b02809049c1f01c1702c0004822700006014110480e0d180700c06014ae0000e701c060157302c00049c070182902c000480e70001f0180102c000518070180502c00048087
  | 7, 0, 3 => 0x1280502c00048220d1c0007c06014430482b601c0602c000486c159c070180b000124a819700006014460480e0d19030140b000120883470180502c46048ad0d1c07018052fc0b02412701c06014121142b039c07018011980b00014701c060140b024124a9c0001c060143a00012610807554060140b001c070180557c660006c701d760180514c00049c071ac060140b000127
  | 7, 0, 4 => 0x7018051841203981f01c06424050001271080702c0004819089c070188f1980b00012701805000120500e0d1c070180502c0011470701c060040b00012355c1f01c060140b0502b70140b00012038220d1c4201c0502c090482271080502c0004845089c420180502c120ac34701c05000120387c089c07018055e0000480e75dc1f0180510c00049c07018bf02c00048197
  | 7, 0, 5 => 0x1c060140b00045111c070180102c001b0147108070180502c001f5c07018960140b00012701c060140b12400049c4201c060140b000147190070180502c00049c1f0180510cae000127000071ac050001203982101c0623c0b000147284070180102c00049c070140b11800048227108060140b0006c0d1c9201c4c0180502c0070000502c00050220d1806014001f412038347
  | 7, 0, 6 => 0x1d6a0180502c00049c07138060140b0007075d0070180547400049c0001c061280b02412607c060040b000120d1c070180502c0904958701c060140b0f861049c0700c060140b0c812700003130060040b00182107c060144300012701c0502c1104814089c070196201400048d570180502d60000120d1c0001c0602c000486f601c060044300012039c070180500012038307
  | 7, 0, 7 => 0x1c0502c0027c12089c420180502c121142b701c060140b000144bdc07030060040b0001270001f00c060040b001807018050482b0387c701c065f00502c00049d7101c0500012038227000060140b1dc120d181f01c0c0180502c007108070181702c00049d7b0180502d7a0001275e4060140b000140d1c070188f02c000486c701c0602c0004958065c9201c060040b000127
  | 7, 0, 8 => 0x60140b0502b0d18070140b000120897e701c03130060140b0adc070184a57c0b0001270000700c060a40b00180702c000480e06422701c060146602c11051c0701805024120500e701c065f40502c00049c1f0196201400048347018050980b00012355c070140b02412038227524070180502c00051c060140b0482b03834708407018050f8120adc0001c0601441000126
  | 7, 0, 9 => 0x108070180b0006c065c0001c0b0001406422601c060007d0480e065c9201c060140a00012701c03018011980b001c0001c060043e000126108070180502c091b1c07138060140b0004d701d800180502c00049c1f01c5d0180b044127000070140b024140898070184a0140b00014701c06014091f412039c07018055fc0b00012701c06000120500e065c075d803018050000e7
  | 7, 0, 10 => 0x1c033ec060140b001c070180b580000481970180502cae000140d1c065884a02c0004834700c06014000480e0d1ca101c060140b044127488070180502c120adc1f01c030180502c2b701c060140b58009049c0001c060140b04887607c070180500012609c060140b0009f0489e701c060140004981039c073e406014000480e701c060140b04412355c070180502c1d048147
  | 7, 0, 11 => 0x1c060140b000142edc060140b1195e04834701c03018051980a001c210180502c000503474881f0180510c00049c07019830140b0018270184a02c74000120d1c070181702c000480e701c060144304412039c211740502c0004834701c060140b0446c051c070155f02c0005022701c060140b11812355c060146602c0004834707c060040b00012115c1f019040140b000127
  | 7, 0, 12 => 0x1c06014000480e0edd7900c060140b0003470000706c0502c000498060140b61000048347000070180502c460498070183802c000483075c4070180502c001c1c6401c06014660006c701c0631c0b000121b1c9201c060140b0441270004c0180502c0904980001c0605c0b00014607c060140b044120d1c00030060140b00034601c030180102c001b1c070180502c122c42b7
  | 7, 0, 13 => 0x1c0502c4300014089d880180502c00048347000070189502c0004981f01c061a00b00012701c0502c09048220d1c3d0180502c000503470140b00012114220d1c070180502c0061c1270005d0180b044120d19860180502c000503470180502c000486c0d1d8501c06014000480e707c060140b118120d1c0001c06004660006c601c0c0180502c11049c0700c060140a0482b7
  | 7, 0, 14 => 0x1c061c40502c00049c070180502c0005034701c030184a0140b001c0001c064ac000480e601c03018000480e065c0001c06014002700e6000030180502c2b0d180700c060141800012701c060040b02800049c0700c060146602c11701c030180502412039c1f01c060140b1841270000701805060001c180001c060143e04412607c060140b10c1d049c0702c0004819088347
  | 7, 0, 15 => 0x1d2e0180502c00049c0001c0c0180502c096084070180b00014065c0007c3d0180100012601c5400c060140b001c0602c00048190d09e701c06004bf02c00049c2101c060140b02414701c060040b000124a9c060140b024120d09e701d380180502c00051c0700c060140b0741270180502c000498b0d1c060140b1180005034701c060158a02800049c07018056240b000127
  | 7, 1, 0 => 0x1c3d0180502c09051c0701805644660006c701c0502c0904845089c060159002c0004834701c800140b00014089c0700c060140b000bb7000a10180502c0041598f01c060140b00012701d8e0180502c00049c0700c060140b0446c701c060158d02c00049c4201c0102c0004822700c060140b2b8000d1c07019620140a000127000070300602c000658070180502c000498c7
  | 7, 1, 1 => 0x701805198111b18070140b0001235c227000070180502d280498060140b0009f05034701d9200c060140b001c07018051940b00014707c070f406014120adc070f40602c00050197000070180502c4804980702c00048450642275b4070180502c00049c07030060155f02c0075d85400c060140b001c0001c030181702c00601c060140b10c140adc42174060140b000457
  | 7, 1, 2 => 0x1c060140b0c812039c5501c060140b00014707c070140b07412089c42018050001203834701c060140b02811049c2101c060146200012701c051980b0482b089c07019930140b00012701c061280b00012279c0001c0b0001215822601c060040b00012561c000180502c6104834601cbc0180500012039c9201c060140b2a812701c03018050000e209d7701c06014000480e7
  | 7, 1, 3 => 0x1c06004001f412039c070188f02c000483b701c06014bf02c11049c0001c060140b0c814601c060040004814039c070180502c110492a700007018053bc000498074d8060140b00012701c065880502c46049c070040b00012038227000070180502c1216d8070180502c3e0482b707c070180500014039c9201c060140b0007070180502c00048340c1d9401c060140b000127
  | 7, 1, 4 => 0x1c370180502c120adc000180b1181206434601c066400b00012065d1201c030180502800707c070181700012039c070140b0486c0ac2275c40502c00048220d1c07018056400b024127108070140b04412089c073e0030180502c00701c4e0180502c00051c4201c060040b0006c7000070040b00014089807018c60140b00014700c060140b118000d1c0700c066540502c007
  | 7, 1, 5 => 0x1c060140b00014415c07658060140b00012701c064240b00012511c0602c00048140643475d8030180502c000d1c0761806014000480e70180502c00048970d1c21174200140b0001270180502c09048140d1c0732c06014660006c701c030180500012209c0001cf30180502c00601c5d0180b10c11049c070180102d6000012701d62014000480e089c070180500012039757
  | 7, 1, 6 => 0xc060140b0009f0d1c0001c061280b04412601c062580b000120d1c070180502c1104958707c06014000486c0d1c0700c060140b0ac707108070180502412039c072c8060140b0482b70180502c00049810d1c0700c060140b10c2b70180557c0b118120d1c061286602c000483470184a014000480e0d1c060140b65c0004834701903014000480e0d1d85108060140b000457
  | 7, 1, 7 => 0x1c060140b000125c1c071740602c110484d701d300180502c00049c070159902c00048227108070180502c1d049c2101c0c0140b00014701c060144600012039c00018050001403834601c031300601400039c070180b00012064307000420140b00045089807018051980b1b02b710807018000480e065c070180502c090483070004c0180102c000498070140b00012660227
  | 7, 1, 8 => 0x180500012038bb0d1c1f01c03018050000e7248070180502c00671c061280b000121b034701c0660c0502c00051c0701805044120500e71540700c060140b001c070040b0001208834701c0502c110480e089c1f01c060140b2881270180502d72000120d1c0001c061280b118126084070180b00012159c070180502c0005144701d9b0180502c00051d9a0180500012038347
  | 7, 1, 9 => 0x248070182902c00049c2101c37014000480e701c03018c60140b001c07018051980b0487e70140b0001208834355c0700c060140b000a070000700c060140b0c98075d806014000480e701c030180100012039c0700c06014660006c7108070180502c111b1c0001c0502c1105022601c061280b00012051c07080060140b00014701c06014111f412039d2201c06014000480e7
  | 7, 1, 10 => 0x1c060140b000142f9c0001c0c0180102c00607c0701805024121b1c070180502c000519f701d9e00c060140b001ca500c060140b000127674070180502c00049c07018050009f0480e701c060140b028001c1c2101c060040b00014701c3d0180b00012159c070180502d6004412701c061280b000140d1c060040b000120d09e7614060140b000120d1c07019620140b000707
  | 7, 1, 11 => 0x7018000500e0658b701c060140b0482b701c030180502c00415c07090060140b0001475ec070180502c00051c070180502c1d0480e700c0602c00048190d1c070180502c770001270000701805024140398030180502c090483470180502c0035c140d1c0701805000120397e701cfb0180502c00049c1f01c06000121b019701c980180502c00051c00108060140b1142b6
  | 7, 1, 12 => 0x60140b0009f2798050980b0001208834701c0102c0004845089c420180502cae00045701d040140b00012089c070180502c9a04944701c060140b0001228dc0001c060140b0741460009201c060140a0018070180502c121b07e701805680000480e0d1c4200c4c0180502c00701c030180502c001f1c0001c060a80b000126150060140b2b800049c4201c060140b000127
  | 7, 1, 13 => 0x1c030185c02c00049d7901c030180502800701c030180502c00511c070180502c090483b701c06014000480e685c070140b04412088347084420180502c00115c4201d380180502c00701c060155f00014039c060140b0482b0d0d5700003018050000e0d1807018000480e2ec19701c060140b2e0125d5c1f01c060140b0cc12701c06014090480e2edc070f4060040b000147
  | 7, 1, 14 => 0x180502c1104834279c070180502c490483470000502c7b000120d19770180502c0004834701c060140b0f012111c070140b1181208834701cbc0180526c00049c0700c061280b00012701da30180502c00049c4201c060143e00012701da20180500012039c0700c0660c0502c007084070188f0f800049c0700c06014110480e701c0601426000120c1c070180b000120643b7
  | 7, 1, 15 => 0x108070180502c12385d85018c60140b00012701c060140b690001c1c07018000480e06434701c0502c0004863089c6401c061a00b00012701c060146602c46049c0700c061280b00034701c06014090480e0d1c06014000484503834700007030060140b04580001c03018050282b601c060140b5c812605c420f4060140b000457084070180502c11051cbc0180502c00048347
  | 7, 2, 0 => 0x52407018050f800049c0001c0301805060006174061280b000120d1c9201c060140b0001470000700c06014090399a601c060140b000127018500140b000120d1c060140b000121e0347694070180502c00049c1f0180502c000503470180502c4604834279c070180502c610499c7488070188f02c00049c000180102c4604834601c060059002c00049c0001c060140b000146
  | 7, 2, 1 => 0x1d920180502c00049d76150060140b00012701c065880564000049c4e294030180502c0070000700c060140b0758061280b0001225c34701c0640c050f800049c07014660001203822701c060142602c00051c070f4060140b04414701c06014000480e315c070140b044121142270000700c060000e06580700c060140a2b80070180102c00048140d1d7b01c030180502c007
  | 7, 2, 2 => 0x7018050f800051807018056a00b00012710807138060140b001c4201c2902c0004822701c030180557c00039c070180102c000483075880502c00048220d1c060140b000125d434701c06014000480e209c1f0181702c00048347108070180100012039c070182d014000480e701c060140b118121b1c2101c0502c9b0001271080701805198001b1c070180502c00051a77
  | 7, 2, 3 => 0x1c066a80502c00051c0001c0602c9b044126000070180502c9a0498070180502c00049a9701c0658805000120c1c21018050f800048347108060140b024120d1c0007c0610c0004819601805000120387c0d1c070140b0001260822701c06000121140e065c0007c060144302412601c060140b048630adc0701805024121140e701c5d0180b04412051c070180502d7a000147
  | 7, 2, 4 => 0x84070180547400049c0701903014660006c701c060140b000126adc0701805198120ac0e701c060159002c11049c0001c06014bf0012a601c066540502c00049ce700c060140b00034700c4c0180502c000d1c1f01c0602c000501972840700c060140b001c0001c0600012038566470070180502c00051c1f01c060140b02414701c030180502c140adc420180b00012064347
  | 7, 2, 5 => 0x488060140b000120d1c1f01c06004000486c701c060143a000120edc1f00c060140b00034701c060146602c001c1c0717406014410001270180502c11048140d1c070180502daf00014701dae0180502c00049c0700c0601400038707448070180502800049c070180502c00049ad707c060155f10c00049c1f01c060141d0480e76b0060140b000120d1c070140b00012088447
  | 7, 2, 6 => 0x1c060140b000146cdc001280b0001208834601c800140b00012089c07019b20140b00014701d9a01805198001b1c0700c060142602c007108070185c02c00049c0001c06004000500e601c06015b100012039d760180502c0004834700c060040b000120d1ca5019030140b00012700007018a802c000498060140b6c00004834701ccb00c060140b0adc070180502c6a000127
  | 7, 2, 7 => 0x70188f0001203980701805024120387c7000070145902c00051807018051940b00012701c060140b0482b1c1c4201c061280b0001270180502c00048b10d1c07018050486c0ac0e701c060140b044120c1c4201c060a40b0006c701d7600c060140a001c0001c200180b04412601c060143e000120d1d7101805000120383470180502c46048140d1c4201c06014110480e7
  | 7, 2, 8 => 0x700c060140020980700c060140b5e800701c060140b0006c1c1c0701983015b000012701c060a40b58000049c070180502c610481470180b00012038190d1c2101c060f8000481971080602c0004845065c0713006014000480e701c06004000480e2edc1f01c06014000492f701c06000120387c065c060140b0241203834708407018050f809049c420180502c09048457
  | 7, 2, 9 => 0x42018050004503984201c0502c00050227190070140b00012089c070188f02c3e00012707c070180500012039c0001c06424110480e6154070180502c00049c070180102c000483b701c060140b0482b111c000180b0001406434601c031300602c00065c0001c062580b00012601c060140b0f000049c030180502800048347000060140b024140d180700c4c0180502c097
  | 7, 2, 10 => 0x1c1b0180502c00051c07019031280b00012701c0502c0004822279c060155f02c0005034701c5d0180502c46049c0001c0502c121f82260000701805000121e192201c0602c0004819701c055bc0b00012089c1f01c030180b00019701c060140b00012281c07078060140b000127488070180502c09049c070180502c001b044707c0700c060140b025c0700c066a80502c007
  | 7, 2, 11 => 0x700c370140b0018030180502c1104834701c060140b00012221c070184a02c000480e701d9e0180502c00049c000184a02c7304834601c060140b024122c5c07018010001203834701c06014660006c0d1c070180502c0004884701c060140b6d000049c1f01c06014110486c701c030180502c00365c6401c060140b288127248070180502c32049c000184a02c120ac346
  | 7, 2, 12 => 0x2dc0701805000122edc0001c1e014000480e601d9a0184a02c00049c061280b2b8000483470000700c060040003980001c061280b000146018050001203834355c1f018011980b0001275d0070180502c00051c0700c060158a02c00701c0602c00048b1065c0001c06014110500e601c060140b6d400051c07019620140b2681270840701805000120e5da20180502c00048347
  | 7, 2, 13 => 0x108070180502c140adc6401c060140b0482b70180502c43000140d1c070180502c000493d7084061280b000120d1c070180502c126702b701c06014110480e2edc07015b602c0004822701d030140b00014089c0700c060280004819700c060140b118120d1c07018e20140b00014701c060a46602c00049c0700c066c80502c0071084c0180502c00049c0700c060140a024127
  | 7, 2, 14 => 0x1c060140b0482b279c070180502c00049b87000030180502c090d18070180502c110483b701c060156f02c120adc2101c0c0140b00012707c070144300012089c00018050001203834607c070180b00012159c070180500012038f7708407018050e800049c060140b000122b434701c0502c000500e089c1f0f40601400048347000a500c060140b0019b701c060140b000127
  | 7, 2, 15 => 0x70180502cc40498060140b000140d044701805098000480e0d1c0701801000121140e701c064100500012039c0001c060146602800601c056440b00012089c051980b0001208834701c0502c00049b9089c060140b000123143475e4070180502800049c0700c06014bf02c0071901f0180510c00049c0000c0602c0006434607c060040b000121b1c6401c060140b0006c7
  | 7, 3, 0 => 0x1dbe0180502c00049c5501c06014660006c701c030180502c006f5c1f01c060040b00014707c070183802c00049c060140b000126f034701c5d0180502d28049c420180102c000483470180502c3e000120d1c3d0184a02c0004834701c060140b001bb049c0007c0600443000126084070180518412039c07018056e80b00012701c060a40b000121b1c1f01d3801805000127
  | 7, 3, 1 => 0x1c060140b000122f9c1f01c0623c0b000127000070180502c4904980001c030185c02c00628407019030140b001c062000502c00050347000070140b1181208982101c060140b0487e701c06015bf02c00049c060040b00012038bb70000701805028120ad84201c0c0180502c00701c0502c00048db089c070189502c000483b701c06014110480e0d1c030180557c0b000347
  | 7, 3, 2 => 0x7018050600004989201c030185c02c0070000700c061280b00181f01c3d0180004819707c070196201400051c070140b00012089c17154070180502cec049c070180b10c0005019707c070f40601409049c370180502c0004834701c067000502c00051c07018051181203834701c060140b0502b039c0001c03018050440e60140b000121b0220d1c070180502c43024147
  | 7, 3, 3 => 0x1c06014000480e715d7101c060143e00012701c0502c00050220d1c070146602c0904822701c3d0180502c121f9c9201c0640c0502c007138a50180502c00049c060146602c120ac34701dc40180502c00049c0700c060140b001c370000602c00048560d180701805028ae00012701c5d018053bc00049c4201c5d0180b04412701c240180502c00049c070180502dc2000127
  | 7, 3, 4 => 0x108060040b00012115c060146602c001b034701c030180500014039c0700c060145300012701c06004000480e1f1c0700c060140b69000707c07018052fc00051c030180502c001c034701d550180502c120adcb20180502c000483471080700c060140b0adc071980b0001206422707c060140b074120d1c1f108060140b00045701c06014000486c0c1c030180502c43000347
  | 7, 3, 5 => 0x180502c0005034279c2101c060140b048877084071740502c00051c0007c0601443044126000060040b000140d180700c4c0180102c00701c060140b0482b36dc0701805044121140e7108070140b0c812089c073cc5d0180502c007000070180502c000c58070180b0f8000481970180102c000480e0d1c2101c060043e00012701c060140b0f809049c070300640c0502c007
  | 7, 3, 6 => 0x623c0b000120d18070dc060140b02412701c060140b1dc120d1c06588050001203834701c0502c090486c089c070180502c3300012707c060040b000120c1c077200602c000485670180502c121b02b0d1c060140b71c0004834707c070180502c11051c060140b000120d0cd701c060140b001c6049c420180502c11048347524071740602c11049d7901c0500012038227
  | 7, 3, 7 => 0x1c060140b61000051c071740602c110480e700c060140b00034021c070180502c00049c9710807019b20140b001c070180502c7d0482b701c0660c05198001b1d2201c060040b00012701c370180b00012065c1f01c030180102c0070180502c00578120d1c07018171980b000127108070182900012039c0702c000486c064227018053ac0b000120d1c0732c03018050000e7
  | 7, 3, 8 => 0x620070180502c00051c0700c060140b10c09707c0701805000121f1c070180572c0b0001475c40701805198001b1c070180500012038707108070180502c0a001c070140b00045050227000071740602c110518070180502c140ac34701c03130060140a001c4201c061a00b00012700007014120ac0e0898070180502cae11812707c070180572800049c420180502c46048347
  | 7, 3, 9 => 0x7c0700c0658805001c072c80602c0004819701c060140b000120e5c0732c060140b0482b701dcd0180502c00049c0700c0602c4300019701c030180502c091c1c060140b0001266034707c060140b000120d1c070180102c00048b1701c03019c00140b001c070180502c00049cc7108070180502c61049c072c8060140b02412701c030180502c2b039c2101c060140b118127
  | 7, 3, 10 => 0x1d760180502800049c0700c060040a00012701c060140b0001462dc0701805000120384472dc060140b000120d1c2101c062540b00012701c0605c0b000121b1dce01c060140b00012707c0700c060140a001c2107c060140b02412701c061980b0006c065c07014ae0001203822724803130060140b001c4201c060140b0012a701c030180b000191c1c07018051980b0246c7
  | 7, 3, 11 => 0x1c0c0180502c000d1c070180500012039d07000060140b044140d180700c4c0180502c11701c063f40502c001c1d7901c060140b00070701c3d0180502c46049c0640c0502c4604834701dcf0180502c00049c1f01c06014000494471901f01c06014001b1c060140b04412038347108070180502c321b1c2101c060143e044127108060140b04412115c0701805044120387c7
  | 7, 3, 12 => 0x1d640180502c00049d7901c06014ef00012701d550180521800049c9201c060143e00012701c6b0180500012039c0001c0602c00048d0600c060140b00034279c000184a0001203834607c060140b10c120adc0000c060040b0003460180502c460480e0d1c4201c060140b0f012701c060140b00012745c070180502d600c8127000070180500012209807018050e80b000127
  | 7, 3, 13 => 0x1c060140b001d4049d1c01c060140b00012701c5d0180b044120d1c070180502c610480e7000070180502c2b1c184201c060140b001587668060140b118120d1c070180502d7800014701c0502c0005105089c0001c06014000488a6488070180502c11049c1f01c030180502c11701c06015d300012039c000180502c4605034601c060140b114140adc070180502c00051d27
  | 7, 3, 14 => 0x601443000120c180700c060140b0ac34701dd50180502c00049c1f00c06014430001270000301805028000d18070180502c11048b172dc070180502c09049c00108060140b000d76084070180502caa049c4201d030140b000227000070180502c610518071ac0502c000480e7000420180b0004506580700c060140b610007000420180502c0911580001c060140b048e16
  | 7, 3, 15 => 0x7c070f40600400049c420180557c0b00045710807018050007d039c07018056280b00012701c060040b10c00051c070180502c00050307084060140b184120d1c4201c06014000500e7190070180500012039d8801c030180502c00701c060140b2b8001c1c9201c060140b00045701c030180572c0b001c2101c06014120ac0e72dc070180b00012065c07019010140b000147
  | 7, 4, 0 => 0x1c3d018050482b039d7101c0502c0005022701c011980b00012089c070180502c144142b701c060146602c32049c0001c2902c0004822601c030180502c0062dc0602c00048190d0d570180502c0904834355c060140b000120d1d670000701805198001b180700c060140a0441270189602c0004834279c0001c06014121f80e60001f0040b0001208981f018c60140b000127
  | 7, 4, 1 => 0x1c0640c0500014039c0700c060140b001d9707c070140b0482b089c070180102c3e000127760070180502c00049c060140b000120d1437019090140b000120d1c0775c060140b000127000030180502c110d18071740602c1104845724807138060140b001c07018a802c000498b7284070180502c00415c070181702c00048307000a50180502c0004982101c06014ef000127
  | 7, 4, 2 => 0x4200700c060140b001c070040b000121b022701dda0180502c00049c0001c0612c0b00012607c07018050006c051c070180502c320486c701c030180502d78001c0001c030180a0001960180502c00048630d1c0000c060140b11834601c03018056400b001c0700c0c0140b00070701c030180502c450adc001084c0180502c0060000700c060140a025807018056d8000480e7
  | 7, 4, 3 => 0x1c060159100012039c060146600012038347108070180502ca2049c420180502c0011444701d9a0180500014039c0766806014530001270180502c00408120d1c07030060140b0010570002101c0c0140b0018071385d0180b04412701c06015db02c00049c070184a02c00048d5701c060140b000126f5c030180502c0005034701c370180102c00049c07019620143e000127
  | 7, 4, 4 => 0x1cb20180102c00049c070180500014038bb701c030180102c43001c0700c060140b00030701c060140b6d400049c0755406014000480e707c0701817000121b1c4201c03018050000e701c067700502c00049c1f01c3d0180504412707c200180502c00049c070180502c001c0a775e40502c00048220d1c070180502c4304414701c030180557c0a001c000182d0140b000126
  | 7, 4, 5 => 0x70f40c0140b0018070146602c110482270841f0180102c00049c071740502c000483b707c061280b000120d1c070180502c00049c3701c060046602c001b1c420182902c0004834732c030180502c000d1c071740602c9b0441270002101c5d02c110498061400b000120d0d5701d760180502c001c1c9201c061700b000127000070184a02c0004980700c060040b000707
  | 7, 4, 6 => 0x1c067740502c00049c070180502c3e04412701805000121b00e0d1c070180502c09048637084070182902c00049c060140b0001260834701c06015db0f800049ca101c0502c0005022701c0623c0b00012671d8501c060140b00014701c4a0140b00012089c000140b0482b08834600007018051181203991201c030180502c00701c060140b118122b5c070180502c000503b7
  | 7, 4, 7 => 0x1c030180b00014065c070180502c00049de707c420180510c00049c4201c060140b0006c75c407030060140b001c0700c060140a00070701c030180502c09051c0701962014660006c7000061400b000120d18070180502c002700e701c06014000480e705c070180b0001218c19701c066c805198001b1c070180502da40001270180502c00048700d1c07018050600b000707
  | 7, 4, 8 => 0x190420180502c00115c0700c060140b00181701c370180502c11049c07174200180b04412701c06198000480e065c070140b044121b02270180502c0004834111c0701871014000480e701c06014000500e0d1c0701805198090480e707c3d0180102c00049d7401c060143e00012701c030190301400039c4201c0502c0011422701c060140b0009f111c0502cae00012088347
  | 7, 4, 9 => 0x420180102c0011580732c030180502c09710807018050c812039c0001c030180514c0060000705c0b0001208981f01c0602c000486f707c070180502c121f9c070180502c120ad2f701c060146602c1d049c0732c06014000480e701c0502c00048bb089c0640c0502c000d09e70180502c000484d0d1c07030980180502c00701c3d0182902c00049c1f01c03018050006c7
  | 7, 4, 10 => 0x284070180502c140adc072c8060140b04412701c3d0180564000049cb701c060040b00012701c030180502d72001c07784030180502c00701c030180502c43045c0001c060140b1dc126018800140b000120d1c07130060140a00012701c06015e002c00049c0700c06014000489d701ccb00c0602c00065c0777c030180502c007108060a40b00012115c060140b000120d0087
  | 7, 4, 11 => 0x1c060140b0009c049c070180b0001206470707c0640c0510c00049c07018000486c0381974881f0180102c00049c0700c0601400038bb701c067900502c00049c070180502c0904870701c060146602c111b1c0701805024121b00e707c07019b201400049de301c060140b000127000060040b000122ed80700c060140b04470701c06015e202c00049d770180572c0b000127
  | 7, 4, 12 => 0x1f0180510c000518070180502c090484470180502c0004845111d8501c030180502c00779c070180502c00049cb701c06588050001270180102c0004834355c072f0060140b00014701c060140b074121b1de601c060140b00012707c070180502800049d7701c060140b00014701c0602c0004814159c0700c060146200012701c067940502c00049c92130060140b000127
  | 7, 4, 13 => 0x18055bc0b000120d1c07030060140b0502b701c065884a02c00049c062580502c000483470180502c49000120d1c420180502c00050347190060140b000120d1c1f668060144300012700007018050000e1c18070f4060140004830701c0602c0004819111c210180502c120ac34707c07018052fc00049c060140b0001267034701c060140b4a012315c0502c4600012088347
  | 7, 4, 14 => 0xf4060140b0482b0d1de901c060140b00012701c06014002e412039c00108060140b044456109550180502c00115c0001c03018010280060001f0181710c000498000184a02c0904834601c060140b1195e049c0700c060140003834701c060140b000147a1c070184a02c740001270180502c0004834279c0658805000120d0d57000060140b0487e0d1806014000480e0d0307
  | 7, 4, 15 => 0x84070181702c00049c1f01c060140b1181277b0070180502c00049c0701805194000481470140b0009f048220d1c0700c063f40502c00701c37018050482b039cb701c060140b04412717406014000480e0d1c075880502c0005022701c0502c430482b089c060140b000127ac34707c060140b5e800049c1f01c0605c0b00014701dea0180502c00049c070188f02c00048147
  | 7, 5, 0 => 0x180502c000500e0d1c2101c060143e000147108070180502c09051c6401c060140b02412701c052fc0b00014089c2101c5d0143e00012701c0502c000512a089c070180502c090499c701d380180502c120adc0701805000144140e70184a0140b000140d1c0640c0502c000503470184a57c0b000120d1c07618060140b000147000060140a000120d181f01c0601400049587
  | 7, 5, 1 => 0x1c5100c060140b001c070180502c090489e701c065bc0b00012065c070180502c460001477b4070180502c00049c07018055bc0b02412707c07014000480e089c4201c0640c050000e75dc0700c060140b001c5501c0502c0004822701c030180b00012159c4201c0602c00050197190070180b00012065c060140b044120d0d5701c060159172800049c070180b00012670197
  | 7, 5, 2 => 0x108030180502c000d1c070180102c0004863701c060140b7b800049c073180502c0004822701c060140b074120c1c0007c030180510c0060180502c4604834355c1f10807018050006c7018056440b000120d1c070180b000120649e7000070140b0c81208980700c06014001140e72480700c060140b0add9a0180502c0005034701c3d0181702c00049c0701466000121b0227
  | 7, 5, 3 => 0x701805028090498077c0060140b00012701c060140b00012749c07018380140b00012701c0602c007bc12159c060140b0001236c3470000701829000120398075d8060140b0001470000700c060140a04580700c060040b00014707c070180558000049d2201c060140b0001470001f01801000120399550180502c00048347000550180102c00049807019250140b000147
  | 7, 5, 4 => 0x488070181702c00049c4201c060146200012707c0700c0605c0b001c076180502c000483b701c06014bf02c140adc070180502c0027c14701c0502c000487c089c0713803018050000e701c060140b0512a0adc070140b0001241422701c067c40502c00049c0001c06028000481965c4070180500014039c0701801198000480e7000060140b118120d18070300502c00048707
  | 7, 5, 5 => 0x1c030180502800051c0701805198121b02b7248070180502c0a001c070188002c0004975701ccb00c060040b001c060140b0007d048347000070180502c6a0498070180502c000517e707c07018050482b039c070180b00014038197154070180502c120adc060140b0001205034701c030180502c005d5c070180502c090500e7420070180502c00049c07130060140b000707
  | 7, 5, 6 => 0x186602c00048190d1c1f01c060140b000707108070180500012039cb701c06014120ac0e701c0601466610001b1c1f01c060141d0486c700c061280502c000d1c060146602c09048347084070188f00012039c07030065880502c007248070180502c61049c03019030140b00034701c060155f02800049c5400c060140b0001270000500012038220d180001c6b0140b000126
  | 7, 5, 7 => 0x1df20180502c121f9c420180502c3204834707c070180502c1216dc0760c0502c0004822701d550180b00012065c4201c030180b00019732c060140b000120d1c070180102c0004870701d550180502c09049c0701801000121b00e700c060140b0000e0d1c4201c030180502c097108030180502c00115c070180502c0004830701c0502c0004944089c0700c06014000387c7
  | 7, 5, 8 => 0x1df300c060140b001c0700c060140b000a77084070180502c32049c0001c0602c4604819601c060140b0482b1f1c070180102c0004844701c060140b3b0121b1c0001c060143e184126000070180502c3c0498070180b0001236c1975e406014000480e0d1c070180502c1104863701ccb00c060140a001c070180502c09048db7448070180502c00049c0700c060140b118007
  | 7, 5, 9 => 0x6014120ac0e0d18070180502c091f412701c030180502c0a0adc0701805198110480e7000060140b120120d18070180502df500012701c060140a000121c1d4901c06014000480e70180b000121b0190d1c07018051940005105701da20180502c00051c071280b00012088347000070188c02c000518060140b024121b03477d0070180502c00049c0700c060140b044147
  | 7, 5, 10 => 0x1c0602c00050190d1c0700c060140b0009f707c0701805000121b1c061280b000120d09e701c060140b024140d1c060140b000450503470000700012038190898070180557c0b1181275ec070140b00012089d7101c03018050000e7284060140b00012111c000180509800048d5600007014090480e0898070184a1980b00012701c061280500012039c070180b0007d048197
  | 7, 5, 11 => 0x108060140b0c812115c0001c0602c8b048566018052b8000480e0d1c0700c060140b0017e701c030180b0000e065c0732c060140b02412700007018050001403980001c060145300012601c03018050600b001c1f01c3d0180500014701c030180502c09039c0001c0502c1d048226000060140b000700d184201c0602c0004856701c3d0180502c32049c0732c030180502c117
  | 7, 5, 12 => 0x1c06014000480e2edc070184a02c000486c708406014000480e0d1c0007c0641005000126084070180502cc0049c070146602c0005022701c060140b044121c1c070180502c00050c5701c06014110486c039c070155f00012038227019620140b118120d1c0001c0601466000b1601c240140b00012051c0700c067d80502c007108070180500045039c0732c0602c00048197
  | 7, 5, 13 => 0x700c06014002758070140b048140ac22701c060140b04412111c07018015bc0b000127000420182902c0011580001c062400b00012607c070182902c00049c077e4060140b0001277e0070180502c00049c06014000486c0d0d57108070180102c00051c6401c060040b0001270000701817000120398070180502c00049f7701c060040b00012671c1f01c3d01817000127
  | 7, 5, 14 => 0x1c0602c000480e159c070140b0006c05022701c0602c0011414065c3d0180500012038347108070180502c005d5c060140b0001441434701c06015fa02c121f9c070f4060140b30012701c060140b02445051d86018050001203834701c060140b000144d1c1f0180b10c00048197108070188f02c00049c070180102c000489e7284070140b00012089c1f0180502c43024127
  | 7, 5, 15 => 0x1f0180510c1d049807018050001203834701c037f0060140b001c1f0140b00012088347000070180b00014159842019030140b00034701ca500c060140b001c000184a02c110483460000700c06014620018070180500012039fb701c5d01805198001b1c002484c0180502c0060180502c7704834279c0001c060140b0009c6000070180b000191c180001c060140b024706
  | 7, 6, 0 => 0x1cb20180502c00051c1f01c060140b07414701c030180b000190d1c07018050f8000483b7084070180502412039c07174b20140b000127000060140b000451118060140b000120d11f701c050980b00012089c9201c030180518800701c030180502c090d1c06014460001203834700c060140b000450d1c0d01c060140b000707000070180102800049807018051980b0502b7
  | 7, 6, 1 => 0x1c060159102c00661c07019030140b2e0127000060042602c000498a101c060140b0482b7000060a40b000120d189201c03018050000e70184a02c00048140d1d2201c060140b300127084070180502c1d049c07018fd0140b00012701c060040b00014039c070180502c120acd5701c060155f02c001c1c000184a02c4604834608407018000480e065ca5174060140b000127
  | 7, 6, 2 => 0x1c06014430482b039c070180502dff0487e701c3d0180502412039c4e00c060140b000347108070180502db0001c070180502c6c0502b701c060140b02414415dfe01c060140b0001275c4060140b000140d1c060046602c0004834701c0623c0b00012039c4201c060140b044147190070180502c11049c070140b5e80004822701c060140b04412671c07018057f40b000127
  | 7, 6, 3 => 0x1daa0140b00012089c070f4060140b0741271080640c0502c00115c0001c06014d30480e607c060140b0482b0d1c07130060140b00014701c060140b04412279c060140027c1203834701c030180502c00209c07554060040b000127000070188f02c000518070f406000120381971080700c060040b001c0701962014000500e701c0602c0005105065c07018055bc0b044127
  | 7, 6, 4 => 0x70180102c460498210188f02c000483470180502c77000120d1c0700c060140b0244575e407018050f800049c0007c060144300012607c065890401400049c1f01c0b0001206422701c060040b0001236dc4201c060140b000b1701c060140b10c001c1c0001c0601465000146248070180502c120adc1f0180572c0b00012707c070140b02412089c07144060140b000127
  | 7, 6, 5 => 0x70180502c330498070180502c120507e701c5d0184a02c00049c07018500140b0001270180102c000486c0d1c5501c06014000480e701c030180502c0035dc070184b02c0004981707c070180502c00051c07174061980b044127248070180502c001b1c07030060140b0482b71519a0180502c00049c0700c0602c0011419701c060140b11812279c420180502c00048347
  | 7, 6, 6 => 0x190070180502c0018dc0001c05198001b022601c03018051980b0adc0001c060143e0482b61080640cc60140b001c070184a02c0004897701c1e0180500012039c070180102c001f412700007018050c8120398070180502c00049e870001f018050001246980001c030180b0005661099a0180502c00115c0001c060140a0441261080700c060140a001c070900502c00051057
  | 7, 6, 7 => 0x524060140b000120d1c6401c06015600001270000700c370140003980700c060040b0000e70180502c000492f0d1c07018056d0000480e701c060040b000140d1d2201c060140b07412707c0700c060140b075c076c80502c0004822701c060140b04414039c0713806014000480e707c060040b0001218dc0001c010001203822601c063180500012039c6410807018050006c7
  | 7, 6, 8 => 0x1c068000502c00049c0002c00048190883465c4030180502c000d1c07554060140b044127284060140b000140d1c0001c0c0140b0007061080700c060140b045d7901c06014660006c70000502c09048220d180701805000124140e700c061280b000120d1c060146602c1104834701c060143e2b800049c060140b000140d0d5701ccb0180102c00049c071740602c110486c7
  | 7, 6, 9 => 0x620064100502c00049c0001c06014001f47c601c061a06602c00049c0739c030180502c0076dc070180500012039c000180502c00050346084070180b00012341c070180502c11048db701c030180502c004f9c2101c0502c00048c57018051980b118120d1c0700c06588050000e70180502c000480e0d1c0700c0640c0502800701c030180502c6c0adc07014bf02c00048227
  | 7, 6, 10 => 0x1df30180502c00049c07019250140b0001270000701805218000498070180502c0004a0170180502c110486c0d1c0766c06014000480e707c060040b10c00049c00150030180502c00601c060146602c61049c0557c0b00012088347154060040b000121b1c070180500012039b8700007018051986c0ad8060140b000120c4347084070180500012229c0732c060140a000127
  | 7, 6, 11 => 0x2dc060140b000120c1c0001c060040b00070601c030180502c121f9c070180502c090492f70000605c0b000120d180c0180502c0005034701c060140b0447d049c070140b5c80005022701c0660c0500012039c2101c060140b184147108063180502c00049c0700c060140b001987018050980b000140d1c0001d300180500012601c060040b00045051c07019040140b000147
  | 7, 6, 12 => 0x1c060140b0492a0adc1f019620144300012701c060140b11812051c2101c370140b000127000071280b0001208980780c060140b00012701c060140b044140d1c0701805198ae0006c70180502c460486c0d1c0700c060159902c00701c0602c00048194bdc0001c050441203822601c200180500012039c070180502c0a0482b7000070180b04412315807018058080b000127
  | 7, 6, 13 => 0x1c060140b118140d1c07018050600b00012701c068140502c00049c0001c05000470480e601c060a40b00012111c070180502c610486c701c060140b81000051c2101c06004000480e7284070180b00014065c2101c06014660006c701ccb0180502c11049c070184a0001203834701c030180102c000d1c07018052fc0b0482b7284070180502c09051c0700c060140b0440e7
  | 7, 6, 14 => 0x108070180b00012381c1f01cbc018050001270180502da0000120d1c07668060151d0001275ec070180500012039d2201c060143e00012701c05000120500e089c0001c062000b04414601c067d80502c00049c3701805000120383470000701805028001c18030180502c000d0d57108070140b0482b089c070180502da00498b701c030180510400049c0502c4300012088347
  | 7, 6, 15 => 0x1c0612c0b2b800049c0700c066540502800701c0c0180502c09051c210180b00012064347818070180502c00049c070f406004000480e701c0601443000120c1c070180102c0005105701cde0180502c00049c0700c060140a000347084060140b024120d1c0001c060141d0480e64e0060140b000120d1c6401c06014000486c707c070f4060141d049c4201c0502c001b0227
  | 7, 7, 0 => 0x1c0605c0b0001218dc0001c240140b000146248030180502c000d1c1f01c0102c0004822701c060140b04445051c0001c06014000489d601c060140b00012685c0001c061280b0482b6000420180502c321158070180502c125602b707c070180502c32049c070182a02c0004844701c0c0180b00014065c1f0180502c430441276b8060140b000120d1c070180502c00052077
  | 7, 7, 1 => 0x190070182902c00049c070140b0482b038227108061280b000120d1c070140b10c090482270f40602c00048190d1c065880502c0005034700c4c0180502c09049c07820060140b0001270f4060140b024120d1c6407c060040b00012700c060142602c000d1c0700c060040b00045701c03019040140b001c0001c060140b044706000070184a02c7304997901c0502c00050227
  | 7, 7, 2 => 0x70140b0502b0898070180500012039c9701c060147d0482b039c2101c06014110480e701c37018000480e065c0700c060140b11812701c030180502c110d1c1f01d6201400048227084070185c02c00049c0701805048140ac0e701c0b10c0004819089c070dc06014090480e701dc00140b00012089c4201c060a40b00014701c061280b2b800049c0001c0601462000126
  | 7, 7, 3 => 0x7c070180502cc0049c070180502d600482b7154060140b000120d1c0700c060140b11834701d380180b00012065c0001c06014000480e6524200180502c00049c0700c060140a000457018052fc0b000140d1c074e0060140b024127000062580b000120d18060140b000144a8347084070184a02c00049c5501c0631c0b000127248070180518800049c4201c060140b1b02b7
  | 7, 7, 4 => 0x1c030180502c0018dc5d0180502c4604834701c060140b00014111c0701805098000480e70000601400048780d18070f406014110480e72480700c060140b025c070180502c11051057000060140b0c8120d180601466000121b034701c0502cae00014089c9201c06014000480e701c06014000480e0e5c0700c060141800070707c06014000480e0d1c07018950140b000127
  | 7, 7, 5 => 0x1c06014000480e69dc060140b000120d084701c060140b00012209c07138030180510400701d4b0180502c00049c4201c060140b0487e701ccb0180502c001c1c070f4061280b000127019031280b000120d1c0d01c030180502c0070140b0001208834279c4e0180502c000483472480700c0602c00065c000040b000120883462dc06014000480e0d1c4201c060140b001987
  | 7, 7, 6 => 0x1c068280502c00049c070180502c00049347000061280b000140d18070140b6100004822701c060157a00012039c0700c06014660000e701c030180502c11115c1f01c06015b00001270180502dca000120d1c060140b000120d08870184a02c000480e0d1c07018051980b28812701c4e00c060140a001c3d01805000120d0d5707c070140b04412089c07824060140b000127
  | 7, 7, 7 => 0x108070180502800049c03019620140b00034707c0701805000122c5c07015cb02c0004822701c0602c000512a065c07018052fc0b02414701cf20180502c00049c0700c060140b2a812708407018fc02c00049c070140b0482b08834701c060140b024144a9c060140b000121f034782c0700c060140b001d9a0184a02c000483470180502c9b000120d1c07018a857c0b000127
  | 7, 7, 8 => 0x7c07018000480e065c000140b000123043460180502c43000120c1c070185002c00048347154070180b00012065c030180502c0a00034707c070180502412039c0700c06014120ac0e701c066a80500012039c070180102c000492f70180502c00048344f5c4201c030182902c007154070180502c09049d7901c0c0180502c00701c062fc0b00014065d8801c0502c00048227
  | 7, 7, 9 => 0x7c060040b00012051c070180502c0004a0d7190070180502c00051c070180502c121f80e72dc07018000480e065c0700e0c0180502c007084070180502c140adca101c060040b0001470180502c00049440d1c070140b0001262c2272dc070180502412039c060140b0482b0d09e701c030180502c00609c0701866000121b019701c0601466024121b1d7b108060140b000457
  | 7, 7, 10 => 0x1c066c80500012039c071ac0500012038bb701c030180502c00111c07019030144100012701c060a40b00012051c000140b04412088346000070183802c0004980001c060140b0507e60180502c4904834355c060140b0006c0d09e7838070180502c00049c0007d3101805000126019830140b000120d1c0701a0a0143e00012700007030060140b0ad8070f4063f00b000127
  | 7, 7, 11 => 0x1c056400b00012089c210180102c0004834701c060140b000124f9c070f4060140b0502b701c0502c121142b089c070180502c6a0483b701c060140b00014841c070180502c090487c7108060140b5e800049c07030060140b2b8007190070181702c00049c070180502c610483b701c0640c0502800049c070180502c0004a0f701c060140b00012335c070140b00012764227
  | 7, 7, 12 => 0x1909014000480e0d1c0700c060140b028097248070188f02c00049c0001c0601465000126108070180502c46049c07030060040b00014701c5d0180500014039c07844060140b00012701c030180502c00021c000180502c4904834601c0502d7800012089c0001c060140b2e012601cbc1740602c11049c070180b000121f01975c40700c060140a001c000140b11812088346
  | 7, 7, 13 => 0x7c070180502c00049c070180502c110492f7000070190902c11049807018056d80b0001470000600012038190d18075d8030180514c0076201f0180510c00049d7b0180502c00048347000540180502c0004980000c061280b00034601c03018800140b001c0700c0602c0a00019700006014090480e0d180001c060140a00014648807018fc02c00049c0502c0004814088347
  | 7, 7, 14 => 0x1c370180100012039c0001c0623c3e000126248420180502c00115c070040b10c0004822701c0502c00048220c1e1401c060140b00012700c4c0180102c00049c070180502c001c0e5707c070180510c00051c4201c05000120382270f4060040b000120d1e1301c060140b000127000060140b074120d1800108060140b00045601c060140b00012849c0001c030300502c006
  | 7, 7, 15 => 0x1d380180102c00049c07554060140b00014701c060159002c120adc6401c030180502c00701c0640c0502c46049c000182d014000480e601c5d5540502c00049d7101c060151d00012701e150180502c00049c07018056440b000147018051980b000140d1c000180502c000c43460180557c000480e0d1c0001ccb01805028006108070180502c0018dca101c060140b044147
  | 7, 8, 0 => 0x180502c120502b0d1c0700c060140b0009e7000070780502c0004980001c06128000480e601c030182902c00049c1f01c060143e00012701c060140b11812039d7401c06014000480e70000700c060140b1f980700c060156f02c0070180502c0004834355c00108063180502c00601c060140b00216049c000180102c0004830601c060140b0c812111c1f00c060040b000127
  | 7, 8, 1 => 0x180510c000480e0d1c060140b0006c05034701c060140a000120d1c07030060140b04414701d9a0180502c46049c0740c05000120382270180502cae118120d1c4201c060140b2a812701c0655c0500012039c9201c030180102c0070000706c0502c0005180702c0004814064227000070180502c460518210180502c11048347284060140b000120d1c070140b02412050227
  | 7, 8, 2 => 0x1c060140b0741218dc920180502c00048347000210800502c0004982101c0502c000484d7084060140b118120d1c1f01c37018050001270000700c06014410018070180502c120ac30707c07014000486c089c070180502e1800012701c060140b00014705c070140b0001260422701c0685c0502c00049c070180502c00048f7710807018050482b039c07019950140a000127
  | 7, 8, 3 => 0x6401c06014001b18070182a0140b00012701c0502c4304412089c9201c030180502800701c061980b00014065c060140b000120d21a707c0601443000120c1c3d0180502c1104834701805000124680e0d1c07018051980b02414701c03018056d80b001c4201c060140b00070710807018050006c039c0001c0500014038226108070180502c00609e1901c060140b000127
  | 7, 8, 4 => 0x190070180502c32049c07014000480e2ec22701c060140b02412355c070180502e1b0001270180502c00049a70d1c1f01cb20180500012701ccb0180502c00051c07018012fc0b00014707c0700c0601443001c070dc06014110480e701c0605c0b00012051c070180102c000512a70001f01801000121b180c0180502c00048347084070180502c6a049c070140b5c800048227
  | 7, 8, 5 => 0x284070180502c09049c0701a1d02c0004856701d380180502c11049c00018050f8000483465e4070180500014039c0700c060140b001b97000070180b0441213580701a1c0140b00012707c070180100012039c3d0180502c4604834701c0602c0004819355c07018050009c038bb707c0701805198001b1c070180502c33048307154070180102c00049c4201c060140b0c8147
  | 7, 8, 6 => 0x1c0602c001b014065c070180502c0004a1e701c060140b0001250dc070180502c00048d6701c060144302412039c000180100012038bb601c060140b0246c051c0743c060140b000127614070140b00012089cb701c06004000480e7108065880502c00115ca101c0602c0004819707c5d0180510c00049c0700c060159102c00701c0600466000121b1c03018051980b000347
  | 7, 8, 7 => 0x7018050502b039807018050009c0480e701c030180502c0036dc1f0180502c0904834700c060140b0482b0d1c2101c060143e1841272480700c060140b045c4201c062000502c00701c0640c0502c001c1c0000c4c0180502c096000070180547400049807018050600004870701c0610c000480e065c0001c062000b04412601c067000500012039c1f01c06014121b02b7
  | 7, 8, 8 => 0x1c0c0180b00012065c07138060140a00012701c030180502c00705c07019030140b00044701c060040b000121f1c07030060140b02412701c4e0180510400049c030180502c001b034701c0500012038220d1c0d01c060140b000127248070180b00012065c070180502c000387070000700c060140b11994901c06014ef00012707c0602c00048190d1c9201c060140b024127
  | 7, 8, 9 => 0x1c060140b0482b0edc2101c5d014000480e701c03018051980b025c00018010001203834600007018050f8090498070180502c110512a700006014660006c0d184201c060140b0019c701c030180102c0a001c0001c240140b000126488070180502c61049c1f0181702c4300012701d310180502c00051c07018052b8000500e701c06014532b800049c07018050482b038bb7
  | 7, 8, 10 => 0x1c0601466044121b1c1f01c06014110480e700007030060140003980700c0605c0b000127154070180502c11049c0700c061980b000197084070180500014039c066c80502c0004834701c03018056280a001c0001c060f80004819601c03018056240b001c1f108060040b00012782c070180502c00049c07018052fc0b044147018050001203834279c060140b000120d15c7
  | 7, 8, 11 => 0x180502c000492a0d1c070180557c3e0001275e40700c0601400039d7701c0502c000482272dc070180504412039c0701805610000480e70180502c74000120d1c1f0180502c0904845700007018050006c36d80700c0658805028007000b701805000122ed8070180587c0b000127174060140b000140d1c060140b028000483471080700c060140b0c9c1f01c061280b000127
  | 7, 8, 12 => 0x620070180500012039c0001c0602c00048e0601d301740601400049c0001c061400b00012601c030180502c091b1c070180572c000480e7000070180502cdf0518070f406014000500e701c05000121140e089c06014bf02c00048347000071740604412039807018050482b038347
  | 8, 0, 0 => 0x4201c060140b0001470006401c060140b0001270002101c060140b0482b7000070180502c000499c7108070180502c000480e801c030180502c0004845810807019030140b0001280857901c060140b00012801c060140b00012051058000000184a02c0004834600007018800140b000127000070180502c000484d7000070180502c0004844701c030180502c00048348000070180502c000491a7000070140b2b800048227
  | 8, 0, 1 => 0x1c060140a00012601c0640c0502c000480e80000717406014000480e701cbc0f4060140b000128000070f4060140b0482b701c4e00c060140b00012801c065880502c000498285c4070180502c00048148084070180502cae00012801c065880502c43000128000070180502c000489e707c07018051980b0001280000001c060140b0487e600007018055bc0b00012710807668060140b0001285e4070f4060140b000128
  | 8, 0, 2 => 0x4201c030180502c00701c060140b00012038bb800007018056440b000127000060146602c00048347000070180502c00049b9700007668060140b000147108070180502c0004834801d9a0180502c000480e80001f01c0601443000127000070180502c000500e76201f01c060140b00012801c3d0180502cae00012807c070180502c000486c800007018056d80b00012701c5d0180502c00048c5800007019030140b000147
  | 8, 0, 3 => 0x7018051980b0241270000700c0640c0502c0070000001c050001203822601c060140b00012038348108070180502c00048458000070180502c001f4127000070180502c00049c17000070180502c0004814701c0640c0502c00048348000060140b000121b03474882101c060140b0001280000001c060140b1181265c40700c060140b00012801d760180502cae000128000070180502c00048db700007554060140b000127
  | 8, 0, 4 => 0x1f0180502c430001270000001c06014120ac0e6000070180b000121b019707c07174060140b00012801c0640c0502c00048458000070180502c090486c701c060155f1980b0001280017901c06014000480e70004201c060140b0c812707c070180502c000483080000732c060140b0001270000700c060140b0000e701d9a0180502c00048348488070f4060140b000128000070186602c00048197000070180502c00050347
  | 8, 0, 5 => 0x5d0180502c0004834701c065880502c0004814801c060155f02c000498b80002101c06014000480e701da20f4060140b0001280000700c060140b0003472480700c060140b000128000074c4060140b00012700007018052b8000480e701c4e019030140b00012801c060155f72c0b00012801c0640cc60140b0001280000001c060140b00070601c060155f02c000486c801d9a0180502c00048458000070180502c00114147
  | 8, 0, 6 => 0x7138030180502c0070017101c060140b00014700007018011980b0001275c4070180502c000480e85e41f01c060140b00012819007018051980b0001280000007c060040b0001260000700c060140b00045701c0660d030140b0001280001f01c0502c000482270004201c0640c0502c0075ec4201c060140b000128000070f406014000480e7000070180502c00051057084070180502c3e0001285c44201c060140b000128
  | 8, 0, 7 => 0x14901c060140b000127000070180502c000492f701c06015911980b00012801c5d0180502c43000128001790180502c000483470841f01c060140b0001282484201c060140b00012807c070180502cae000128000070180102c000486c70004201c060140b0001270002101c0623c0b000127000000140b000120883465dc1f01c060140b0001280001f01c060140b0482b701c030180502c0a00012801c03019620140b000128
  | 8, 0, 8 => 0x210180502c00048347000070180502c110486c7000070155f02c000482270004201c060140b000457000060140b2b8000483470000001c060140b00014601c5d0180502c000484d8000070180502c000480e70000001c0b0001206422607c070f4060140b0001280017101c030180502c007000a101c060140b0001470000001c0502c09048226000070184a0140b000127000000180502c120ac34600007018051980b044127
  | 8, 0, 9 => 0x2101c060140b024127000074e0060140b000127000060140b118000483475dc070180557c0b000128000070180502da0000127000070180502c00048347000070dc06014000480e7000070140b10c000482270003d0180502c00048347001860180502c0004834710807019620140b00012801c060140b000120d0d5801ccb018051980b0001284881f01c060140b00012800007030060140b000147000070180502c00048bb7
  | 8, 0, 10 => 0x1c3d0180557c0b00012800007018052fc0b00014701c060140b10cae000128000070180502c000512a701c030180502c000486c8000070180502c00048457000060140b0009f048347000070f40602c0004819700007019620140b000147000070180502c430482b7000070f4060140b024127084070180557c0b00012801c065880502c000480e80009201c030180502c00701c03018051980b0001280002101c0602c00048197
  | 8, 0, 11 => 0x70180502c9b000127000070180502c000490575d007668060140b00012801c065880502c00048348000070180502dca00012701c5d0180502c000481485ed7101c060140b000128108070180502d6000012800007138060140b0001270000001c0102c0004822600007018c60140b000127000b701c06014000480e70000701805198000486c7084070180502c430001280001f01c06014000480e70005501c060140b000127
  | 8, 0, 12 => 0x701909014000480e701da20180557c0b0001280002101c060040b000127000070184a02c0004834701c065880502c00048458084070180502c000499c80000001c0502c1104822600007080060140b00012710807018051980b00012800007019830140b000127000070180502c000494470000766c060140b0001270000001805000120383460000700c060140b0280070000700c065880502c007000070180502c000487c7
  | 8, 0, 13 => 0xa101c060140b000127000070180502c120502b701c0640c0502c000486c8000070180502c00048d5701d9a018051980b00012801c060159102cae00012800007018051980b0001475e4070180502c00048148000070180557c000480e7000070f4060040b00012701c0640c051980b0001280000001c06000120381960017b01c060140b000127108070180502c000486c80000001c06014090480e6000070140b00012050227
  | 8, 0, 14 => 0x5e40700c060140b000128000070180502c00049a7701c060146602c0004834800007030060140b000127084070180502c0004814800007018050980b000127000070f4060140b0441270009201c060140b0001270001f0180502c0004834701c060140b2b80004814801d9a0180502c000486c801c0660d620140b000128000070180510c000480e7000070180502c001b014701c065880502c000494480002101c060140b044127
  | 8, 0, 15 => 0x52407174060140b00012801c030180502cae0001285d17101c060140b00012807c070180502c000486380000700c060140b0006c701ccb0f4060140b0001280001f01c0602c000481970001f01c060140b0241270000700c060140b0482b700007019aa0140b00012701c060140b000121b034810807174060140b00012801c3d0180502c00048148000070180502d7a0001270000700c060146602c0070000001c060143e000126
  | 8, 1, 0 => 0x4201c0502c0004822707c070180502c43000128154070180502c000486c800007018052fc0b000127000000180b00012064346000070180502c000492a76144201c060140b000128000000180502c0904834600007174060140b000147000070180502c0a00012701c5d0180502c000480e800007019b20140b0001270000001c06004000480e60000001c06014660006c601c060155f02c0004998807c070180557c0b000128
  | 8, 1, 1 => 0x70140b000120382270004201c060140b0482b7000060140b10c000483475c407018051980b0001280000740c0502c0004822701c5d0180502c0004834801c0660c051980b00012801d7600c060140b0001280000001c061280b000126000070180502c000495870017401c060140b00012761407019030140b0001285e44201c060140b0001280000001c06014110480e6000070180502d72000147000060155f02c00048347
  | 8, 1, 2 => 0x70180502c120ac0e7000070180502c430241270017901c060140b00014701c5d0180502c000484580001f01c060040b0001270844201c060140b0001285c4070180502c000486c85e4070180502c000480e8000070180502d600001271901f01c060140b000128108070180502cae0001280004201c060140b0006c75257901c060140b0001280000001c0502c0005022600007018050007d0480e70000701805000120500e7
  | 8, 1, 3 => 0x180102c00048346084070180502c000480e800007018051980b000127000070180502cae0001470000700c06014000480e701c060155f02c4300012808407019030140b00012801c060140b2b8000480e8000070140b0001208834701c4e174060140b0001285242101c060140b000128108070f4060140b0001280000001c060140b0502b60001f01c0658805000127000070180b10c0004819700007019c00140b000127
  | 8, 1, 4 => 0x70180572c0b000127000070f4060140b000147000070140b000121142270000001c5d0180b044126000070180502c120ac347000070180502c000486c70017901c030180502c007000070180502d8400012701c3d019030140b0001280001f01c060140b0441270000001c0c0180502c0060002101c060140b00014701c5d0180502c9b000128000060140b000120d09e701c0640c0502c000497580002101c5d0140b000127
  | 8, 1, 5 => 0x180502c4604834600007018056400b000127000070180502e20000127000070180502c121142b701d76668060140b000128000070180502c00049d97000000180502c110483460000700c060140b2b8007084070180502c00048348000070180502c000498b701c0640c0502db000012801c060140b2b8000483480000001c030180502c2b601c5d080060140b00012807c070180502c000481480018801c060140b000127
  | 8, 1, 6 => 0x1c060159157c0b0001280017101c0502c0004822762007019620140b00012801c065880502c000486c801c066c80502c000486c8000070180102c43000127000070180502c00048307084070180502c0004845807c0700c060140b0001280004201c06014000480e701c060140b2b800048458000060140b0001205034701c03130060140b00012801c06588051980b00012801c3d0180502c00048348000070180502d78000127
  | 8, 1, 7 => 0x5dd7101c060140b000128000070180502d72000127000070180502c430441270000766806014000480e701c060155f02c000481480000001c06014000500e6000030180502c000483470001f01c06014000486c7000070180502c000498170000701903014000480e7000070180b00012050197000075d8030180502c00701c060140b2b9ca000128000070180502c0904814701da2668060140b00012801c3d0180502c00048458
  | 8, 1, 8 => 0x72f0060140b0001270017701c060140b00012701c030180557c0b0001280000001c03018050000e65c4070f4060140b00012807c4201c060140b0001280000701805680000480e70000701805000120383475ec070180502cae0001280000700c0602c000481970000700c060140b024127000070180502c0004a2170857101c060140b0001280018501c060140b000127000070180502c000483b7000070180500012038bb7
  | 8, 1, 9 => 0x7618060140b000127000075880502c00048227000070180502c0004975701c060140b610000486c80001f01c0605c0b0001272482101c060140b000128000070180102c0004814707c07668060140b0001280001f01c060140b000147000420180502c0004834701c030180502c0004870807c070180502c000480e80000007c060144300012601c030180502c430001280000701805000121140e707c07019030140b000128
  | 8, 1, 10 => 0x108070180557c0b000128000070180502c110481470019a0180502c0004834707c070180502c00048348000070180502c46000127000000180502c000503460000700c4c0180502c0070004201c0602c00048197000060140b000120383470002101c060143e0001270004201c060140b024127000420180502c000484570000701805000120387c7000061280502c000483470000640c0502c0004834701c060140b2b97a000128
  | 8, 1, 11 => 0x700c060140a00012708407019620140b0001280000001c060140b02414601c5d018051980b000128000070180502c000497e7000070180b00012038197000070180502c090480e7000070180502c0027c127000070180502c00048b170017101c06014000480e7000075d8060140b0001270000700c060040b00012701cbc019620140b000128000070180502db00001270012201c060140b0001270001f01c030180502c007
  | 8, 1, 12 => 0x70180502c430001475d02101c060140b000128000070180502c09048347000060140b0001211434701c0640c0502c4300012800007688060140b0001270000700c060140b04412701c5d0180502c000486c801c3d019620140b000128000070180557c0b000147108070180502c000484480000000c060140b00034601c060155f02c000480e80000001c0602c00050196108070180502c4300012807c070180502c00048458
  | 8, 1, 13 => 0x700c060155f02c007000070180502c00049bc70004201c060040b000127000070180502c3e00012701ccb00c060140b00012801c060155f02c000483481904201c060140b000128000070146602c00048227000070180502c00048c570000001c030180b0001960000001c030180502c0960000001c06014000480e601c030180502c0004814801d9a0180502c430001280001f01c3d01805000127000070180b00012064347
  | 8, 1, 14 => 0x5e4070180502c000486c80000700c060140b000707000072c8060140b0001270001f01c060140b0741270000700c060140b10c00701c060155f02c0004845800007018051980b0482b70000001c0602c00048566000070180502c00048d77000070dc060140b000127000070140b000121b0227000070180b00012114197000070180502c0904845700007018800140b0001475e407018051980b00012807d7101c060140b000128
  | 8, 1, 15 => 0x1f01c060140b000127108070180502c0004814801c060140b2b8000486c8000070180502e2200012700007130060140b0001270000701962014000480e708407018051980b000128000070180502c121b02b7000070180502dc7000127001710180502c000483470004201c060140b0441270000001c060040b00014601c060146602cae0001286217901c060140b000128000070180102c000480e700007018051980b0006c7
  | 8, 2, 0 => 0x1c030180502800601d9a0180502c00048148000000180502c0004834601c0640c0502c000481480000001c030180102c006000060140b000120d0d570000001c060140b04414601c060140b000120d09e8000070180102c00048347000070180502c110480e7000b701c060140b00012700007018056640b000127084070180502c000486c800000108060140b00045601c3d018051980b000128000070180502c00049987
  | 8, 2, 1 => 0x1c060140b2b80004981801c030180502c000480e8000070180502c0004863701c060140b0001205034801c03019030140b00012800007019090140b000127000070180502c460483470000001c030180502c11607c07019620140b000128000070180502c1104834701cbc174060140b0001280002101c060140b184127000060142602c00048347000070180102c0004845700007019040140b0001271080700c060140b000128
  | 8, 2, 2 => 0x84070180502c000483b8000070180502c000487070000701805000121b00e7000070180502c00049827000070180502c4300012701c06589040140b0001280000001c0502c120ac2260004201c060a40b0001270000732c030180502c007000065880502c000483470017901c0502c000482270000701805198000480e7000070180502c1104845701d550180502c000484580000700c060140b0001476157901c060140b000128
  | 9, 0, 0 => 0x1c060146602c00049c07019620140b000127000070180502c0004997101c060140b00012701c060140b00012115c0001c030180502c00601c060140b000120d1c07668060140b000127000070180502c000518070180502c000480e701c0640c0502c00049c4201c060140b00012701c030180502c00049c070180502c00048147000070180502c1104980001c060040b000126
  | 9, 0, 1 => 0x70180502c4300012701c060155f02c00049c0001c0602c00048196000070180502c090498000180502c0004834607c070180502c00049c0001c06014000480e601c3d0180502c00049c2101c060140b00012701c060140b2b800049c0001c060140b0482b65e4070180502c00049c0001c0502c0004822601c5d0180502c00049c070180502c000486c7
  | 10, 0, 0 => 0x1c060140b000126
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffc2aa841024ff0903fffe20280f0f083fc03ffc0088898291126ee9bffa9b7fffe612a4ff393ffffe212a4f0f0802800410000f0e3bc3c38e338
  | 0, 1 => 0xaaa9b56665dfd7f33303c2aa80fc3ffffffc2aa9dfd7fff5f4bffffbefdbcccfc3d557f03c0cc8983d556602800f0e38028000020000003d55620280
  | 0, 2 => 0xf0f083fc03f1000cccfc000004ec1bffffcbfffe612805556494ccd9ed5bfff9bc2aa84fc3faaa9b6b332612a4000003c0038e00099998a999a6ee9b
  | 0, 3 => 0xfffffffffff13e4ff2937fffe212a40f0e3bc3c380320cc4f43d557b03c0ff4f43ffffb03c00c0f43d557befdb0f0f7c03fc003ffccdfcbd557fefdb
  | 0, 4 => 0xf0f08028004fc1bcccfc3d557fefdbfff9bffffe612a4ff5f4bfffe2028055564a999a2028000f6fc0001dfd7ffffffffffe612a4fff9802aa841000
  | 0, 5 => 0xfbf9bebbba612a4cc998bd5566ee9bf3f0bc2aa841024666675666591164f0f1c43c3c71cc7f0f083fc47ffd5bf0f082b8026100077767d6eed91164
  | 0, 6 => 0xff393ffffe2febfffa9b42aa9dfd7fcc8983d55660280000003d557befdb0f0e3bc3c38ef3b0f0e3a83820022088898291126028000000000000ec1b
  | 0, 7 => 0x564bd55620280cccfc3d55660280ffcfc3fffff03c00f0e3bc7c79ef7b00000000019ed5bcccfc3d557fefdb33303c2aa801024f0f083fc03ffc1b
  | 0, 8 => 0xbb0902bbba202800f0e3bd7d7beffbaaa9b422204102400000144459ed5bcccfc0000040000fffffebbba612a4ccc983d557f0280ffffc96eeddfd5b
  | 0, 9 => 0x3c1438e300fff9b7ffffffea4aaa982b33261280ffa9b42aa841024f0f0c3fc0fffc43f0f083fd57fffdb0f0e3bd7d7be3f8000003d557befdb
  | 0, 10 => 0x3c00000ec3f0f0f7c02a800024fffffebbba612a4ffafbc2aa841024cc8f83d557e038033303fffffb13e4ffeff7fffff13e4f0f083fd57fffc0
  | 0, 11 => 0xc0c083d557fe3d8000003d113ae280fff983ffffffe80f0f083fc0261000f0f1c43c3c710c4f0f1c43c3c61084dd0903ddde20280fffff42aa841024
  | 0, 12 => 0xf0e3bd7d7ae3b8eeeff7f777f13e4dddfcbdddff03c0fffffffffff13e4aaa9b6b332612a4cccfc3d556602800f0e3bc3c2002200f0e3bc3c38e37b
  | 0, 13 => 0xf0f7c03fc003e40f0e3bc3c2002200f0f7c03b8002a4888982911260280ff393ffffe212a40f0e3bc3c39ef7b000003d557be3c0f0f083fc03f1000
  | 0, 14 => 0xf0e3bd3d3ae3b80f0e3bd7d7be3f80a0833d713beea0c0c083d557f03c0000003c1438e31800c6c00001ded5bf2f0b7fe23ffc2400564800019ed5b
  | 0, 15 => 0x33303c2aa80f03cf0f1c4282841004bbb9bebbba6febf222034222001024cc0903d55620280000003c0039ed5b0f0f7fc3ff8e3fc888983d557f03c0
  | 1, 0 => 0xf0f1c43c3c61084cc8983d55660280f0f083fc03ffd5b000003d557befc0ffb9bebbba612a43320342aa801024005043d557befdbf5f6cbfccfffd5b
  | 1, 1 => 0xf0f083fc0261000bbb9bebbba612a40f0f7c02ec0017ff0f0816c01dfc000f0f7fc3eb8e33c33303c2aa99fd7f77767d6eed9fd7f000003d513bee80
  | 1, 2 => 0xa0a082b11261280f0f083fd13ffe80f0f083fc03ffd5b000003d403bec1bff8983fffe60280fffffffffe612a4f0f1c42c2c51c47f0f083fc17ffcc3
  | 1, 3 => 0xaaa9b7f777fffff00000291122028033767c2aa99fd7fbbb9bebbba612a4ccc983d557f02800f0e3fc3eb8e33fcccfcbd557f03dbff5f482aa800000
  | 1, 4 => 0x5648000000000ff393ffffe212a4fff9b42aa84102433303c2aa80fc2400000000000ec1b0f0e3bc3c380320fffffd6eeddfd7f00000000019ed5b
  | 1, 5 => 0xf0e7bc3c38e37bafafbff3f3ef3bc0a08329312202a0f0f083fd57fffc00f0e3942c1801200f0e3bc3c200220f0f083fc0261000f0f087fc2bffc07
  | 1, 6 => 0xfffffc2aa84fc3f000003c0038e018f0f083fc47ffd5bf0f0816c01d10000f0e3bc7c79ef7bffcfc3fffe6028077767d6eed9fd7f000003d557ae398
  | 1, 7 => 0xdddfcbdddffefdb5556494ccd90140f0f082b91261280ffffc3fffffffc033303c2aa801024f0f083fc03ffc03bbb9bc2aa8410240f0e7bc3cf8e37b
  | 1, 8 => 0xf0f082b80261000faf9b42a204102400067c00000017f0f0e3bc3d78e3fb0f0f7c02a80003f0f0803d7d7bee80aa0903f776202800f0e3bc3c380320
  | 1, 9 => 0xf0e3bd7d7befb8f0f0802801dfd5b000003d557be3d8f0f083fd5661280ffeff7fffff13e4000640000000140f0f0c3fc03ffc43f0f083fd57ffe80
  | 1, 10 => 0x55564bdddfbefdb00000144459ed5b000003d557b03c0fff9b7fffe612a40f0e3802800e03833203c2aa80f03c0f0f7fc3ff8e3bc0f0f7c03fc002a4
  | 1, 11 => 0xf0e3942c18e138ff5943fffe30ec33330342aa80fc240f0e3bd7d3befb811100808880ec1b22203422200fc3f00564bd557befdb00b0bc00004fc3f
  | 1, 12 => 0xffa9b7fffffffff0000340000000240046400001901400f0f7c03fc002a477767c2aa80fc3ff5f6c8288841000f0f1c43838610840f0f7c03b8002a4
  | 1, 13 => 0xcccfc3d557f0280ffb9bffffe612a4f0f1c4282841c070f0e3a838200220cccfc3d557f03c0f0f083fc03ffc430f0e3946c59ed7bf0f083fd57f13c0
  | 1, 14 => 0x33303c2aa8010240f0e3bd7d7b03e0f0f087fc03ffc07f0f083fc03ffc1bfff9b6bbba612a4ff3907fffe21e87ffdfcbfffff03c0f0f1c43c3c710c4
  | 1, 15 => 0xd6c80001ded5b44464144459ed5bf0f6cbfc03ffd5bf0f083fc03f1000ffa9b7fffe612a40c0e03d557befc0ff393c2aa801024ffeff42aa841024
  | 2, 0 => 0xf0e3bd3d3ae3b833303c2aa801024555648088800000fcffc0280041000faf9b7ff33ffea4aaa9b7f777f13e4f5f6cbfc8bffc00f0f083fd57fff98
  | 2, 1 => 0xff0903ffffbefdbeee983f777f12803320342aa80102400a0b40001dfd7ff0f0816c45dfd5ba0a083f153ef398f3f0bffeabffc3ffffffffffff13e4
  | 2, 2 => 0xf0f083fc03ffc1b0f0e3a9392202a0f0f083fd53fff980f0e3bc3cb8e33b000003c0038e118fffffffffe612a4000003c1038e200f0f083fd57fffd8
  | 2, 3 => 0x3d557ae398ffffcbfffffffdbcccfc3d557e0380fffffd6eedd11640f0e3bd7d7be3f833303fffffbfffffffffffffe612a40f0e3bd7d7beff8
  | 2, 4 => 0xccdfcbd557fefdb0f0e3bd7d6202a0f4f6c3fc47ffd40f0f083fc0bffc03cccfc3d557f03dbfffffffffff13e40f0e3802818e138cc0f43d55620280
  | 2, 5 => 0x303c00000fc3fff0f4bfffe203db0f0e7fc3ef8e37ff0f083fc03f1000f0f08028004fc00444641444590140cccfc3d557fefdb0f0e7fc3c38e37f
  | 2, 6 => 0xf0f7c03fc003e4ff0903fffe2ee9bccdfcbd557f03c05556494ccc000000f0e3bc3c38ef3b0f0e3fc3c38e33fffcfc02aa840000ffffc3fffff13c0
  | 2, 7 => 0xf0f083fd57fffc000100800000ec1b000003d153ae398ccdfc3d557f0fc30f0e3bc3c38e33bfffffc2aa84117f0f0e3bc3c38ef3bff8983fffe60280
  | 2, 8 => 0xf0e3bc3c78e37bcc8983d557f03c000067fc0038e17f03003c02a80003f000003d557bee800f0e3bc3c39ef7b00064bd557befdbfffffc2aa851c67
  | 2, 9 => 0xf0f083fc07ffc430f0e3802800ec3bfdffcbfddff13c0ff5f4bffffb03c0fff983fffff12800f0f7c03fc003e4ffffffffffffea4dddfc8088840000
  | 2, 10 => 0xf3f0bffeabffc24f0f1c4383861084ffa9b7fffe612a4f0f0802801dfc0088898291126028055567d4ccd9ed7f000003d557bee80f0f080280041000
  | 2, 11 => 0xcfcffbd7d7fe3f80c0e03d557b03c0000003c4479ed5b000003d557b03c000064944459ed5b000003c0438e118f0f0c7fc2fffc47aa8982b33260280
  | 2, 12 => 0xffeffc2aa841024f0f083fd13ffe80000003c0038ec1bff093ffffe202bf0f0e3802819ed7bfcffc3fd57fffc00f0f7fc3fb8e3bccccfc2911260280
  | 2, 13 => 0xeeeff6b332612a4ffcffbfffff03e0ffffffffffffea4101000080800c03f0f1c43c3c710c4fff982bbba612800f0e38028000020cccfc3d557f0fc3
  | 2, 14 => 0xffffffffffff3fcffafbfffffef3bc05064800cc0015bffffffffffef3bccccfc3d557fefdb5f5e7bcfcf9ef7bffffffebebcf33c5550014ccd9ec00
  | 2, 15 => 0xefeffff7f7f13e4000000141430cc3faf9b7ff33f12a4faf9b7ff32612a4fffffffbfbef3bcafafbc22a041024fffffffeabffc24afafbfe3e3cf33c
  | 3, 0 => 0xbab9b6bb3a61ea7ff0903ffffbefdbffffffffbbffea48f8fbbd3d3ee3b8fefff7ff77fffe4a8a982b112612805050400c0c10c43ffa983fffe61280
  | 3, 1 => 0xffffffffbbf12a4fff9b7ffffffea4efeffff3f3ef3bc00000000000015b303004282801c07cf8fbbd7d7ee3b8cf89b3d7d6602a0fffffffffffffe4
  | 3, 2 => 0xcc0903d557b03c0ffeff6bbba612a4fcf983fd57ffe80fffffffffff12a4fcffc2b91261280ffeff7fffe612a4efeffff7f7ff3fceeeff7f777f13e4
  | 3, 3 => 0x55564948c98e118ffefffffffff3fcfffffffffffffe4aaa9b6b332612a4ff0f382aa800020ff0f3bffffae3b8eeeff42220410248a89b29312602a0
  | 3, 4 => 0xf0c4000051c47fffffffffffffe4fffffffbfbef3bc0f5e7bc3c39ef7bffafbfffffef3bcffcffbfffffe3f83330002aa80fc003f3e3febeb8ff3f
  | 3, 5 => 0x5f5e780a8800020ff0903fffe2028000000000000001bff0903ffffb03c0000000000010c43faf9b7fe23ffc2407067c02ec0017fefeffff7f7ff3fc
  | 3, 6 => 0xfffffc2aa841024cfcffbc3c3ce3384f4e7bc7c79e3782f2e3fe3e38f33c5546414ccd90140f8f983fd13ffe803f3e3febeb8f33cc8c983d513f0280
  | 3, 7 => 0xcccfffd557f03ffffcffbffffee3b800064800000015baa0932b332202a0aaa9b6b333fffffdcdfc3dd5ff0fc3aaa9b6a322412243230342a200fc24
  | 3, 8 => 0xcc0f03d557a0380aba9beb3ba612bf33303c2aa80f03cffffc3fffe61280005040000010c43afafbff3f3e13a40000000154003dbfcffc3fc03ffc00
  | 3, 9 => 0xffafbffffe612a4fffffebbba612a4ffafbebbba612a4000000000000c03cfcff80280400208c8f83d153e038023203c22a00f03cff0f7ffffe202a4
  | 3, 10 => 0xfff983ffffffe80000003d557b03c0ffcffbfffe602a0aaaffeb332613ff3f3e3c2aa80102445464944c59e158000000040410c433300382aa80e038
  | 3, 11 => 0xffafbfebebcf33c00003c00000003ffaf983ff33ffe80fefff7ff77f13e4cfcffbd7d7ee3b8ffa9b7fffe612a4aaa9b6b22261024fffffc2eac51c67
  | 3, 12 => 0xfffffebbba612a4ffffffffbbffea4fefff7ff33ffea4faf9b7ff33ffea4ffffffffffe13a4cfcffbd3d3ee3b8fff9b7feabffc24cfcffa9392602a0
  | 3, 13 => 0xafaffeb3ba612a4afafbff3f3ef3bcfffffebbba612a4fffffc2aec4117faa0902b33220280ff8fbbffffee3b8fffffffbfbe13a45456414c459ed40
  | 3, 14 => 0xec1bfca983fd5661280afafbff3f3ef3bcfffffebbba612a4fffff7fffffffe4fff9c7fffe61284faf9b7ff33ffea4ffa9b7fffe612a4
  | 3, 15 => 0xfaf9f6bb3a612a4fffffc2aa841c27cdcfcbd5dff03dbffa9b7ebea4122433303c2aa80fc24fcffc7fd7ff13c4fff9b7fffe612a4fffffffffe612a4
  | 4, 0 => 0x5506094ccd8e118fffffc2aa84117ffefff6bb32612a45f5e7bcbcb8e338ffffc3ffffffe80efeffeb3b2612a400000000440015bfcffc3fd13ffe80
  | 4, 1 => 0x1000800880001bfffffc2aa84103f7070442c2c11c47ffa9b7feaa61024ffffffffffef3bcfcffc3fd57ffe80ffeff7fffe612a4ffa9b7fffe612a4
  | 4, 2 => 0xfefff7ff77fffe4aaa9b6b3326febfff89b3fffe602a0ffffffffffff3fcffffffffffff3fc003004000001c07ffeff7fffff13e45556494c899ec00
  | 4, 3 => 0xcfcffbd7d6602a000564800019ed5bcfcfffd7fff03e4fcffc3fd5661280afafbff3f2612a4000002911220280fffffebbba612a4af8fbbf3f3ee3b8
  | 4, 4 => 0xcccfc3c143c0300888980000040000cccfc3d403f0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff000108000ff0003fffc04812fff42bfc03ffc00888bd64ccef4bd2ffabf7fffef7fffff302b000008000fff42b000108000fffe3bc3c38e338
  | 0, 1 => 0xaaabf64ccc04812333028fffc0fc3fffffff000108000ff540bfffd0c812cccfd70003f03c0cc8bd70002f03c0fffe3b000108000000000fffef7fff
  | 0, 2 => 0xfff42b0003f8000cccfd7fffd07c3ffff42bfffd0c8125554094ccd0c812fff42bfffd0fc3faaabf6b332f37edfff42bc0038e000999bde4ccefcbd2
  | 0, 3 => 0xffffff0003f83c0ff2023fffc07c3ffffe3b000388300cc4403000100000ff4403fffd04812000bd4fffef7fff000bd403fc003ffccdfdf0003f83c0
  | 0, 4 => 0xfff42bfffd0fc3fcccfd7fffff7ffffff42bfffd0c812ff540bfffd0c812555409b333fb7ed00fffc0003fb7edfffffffffd0c812fff42b000108000
  | 0, 5 => 0xffffffb333fb7edcc9bdf0002f83c0fff42b000108000666421b3310342d0001c43c3c71cc7fff42bfccfffc12fff42bb003fb400777429b3310b42d
  | 0, 6 => 0xff302bfffc0fc3fffabf7000000000cc8bd7fffef7fff000000fffef7ffffffe3bffff8ff3ffffe3b83038a328888bd6b332f37ed000000fffc07c3f
  | 0, 7 => 0x5408fffffffffcccfd7000100000ffcfd7fffff4bd2fffe3bcfcf8eb3a0000000002f37edcccfd70003f37ed333028fffc0c812fff42bffffffc3f
  | 0, 8 => 0xbb0002fffc04812fffe3bfffffffffaaabf60000000000000004ccc04812cccfd7000100000ffffffb333fb7edcccfd70003f03c0fff42b4ccd0c812
  | 0, 9 => 0xfff42bc0038e300fffffffffffffffaaa022b332f3400ffabf7000000000fff42bfc0fffc02fff42bffffffffffffe3bc3c3fe3f8fff42bfffffffff
  | 0, 10 => 0xfffc07c3f000bd4000000000ffffff0003f83c0ffffff000108000cccfd70003f03c03330280002f83c0ffeff70003f03c0fff42bfc03fffc0
  | 0, 11 => 0xfff42bc3c3fe3f8fff42bf333ff7edfff42bffffffc12fff42bfc03ffc000001c40000700c00001c43c3c71cc7dd00034ccc04812ffffff000108000
  | 0, 12 => 0xfffe3bfffffffffeeeff7b333f37eddddfdf0003f83c0ffffffb333fb7edaaabf60002f03c0cccfd70003f03c0fffe3bc3c10c010fffe3bc3c38e3fd
  | 0, 13 => 0xbd40000003c0fffe3b000388300000bd40000003c0888bd60002f03c0ff302bfffc0c812fffe3bc3c3ff7fdfff42bc003fe3c0fff42bb003fb400
  | 0, 14 => 0xfffe3bf3f3ff7fdfffe3bfffffebfafffe3bff33fffedccc4030003f03c0fff42bc3c38e33800cfd40003f37edfff42bff33ffc2d005408000108000
  | 0, 15 => 0x333028fffc0e83a0001c4000000000bbbbfefffefffff222020b3300342dcc0003fffc04812fff42bc003ff7edffffffc3c38e3f8888bd60002f03c0
  | 1, 0 => 0x1c43c3c00802cc8bd7000000000fff42bfc03ffc00000000fc02f7fc0ffbbffb332fb7ed332020fffc07c3f000000fffef7ffffff42bfccfffc12
  | 1, 1 => 0xfff42bfc010c800bbbbfefffefffff000bd400cc00012fff42b4c010c800ffffffc3c38e338333028fffefffff7774294ccd0c812000000ff32f7fed
  | 1, 2 => 0xaaa022b332f37edfff42bff33fffedfff42bfc03fffed000000fffef7c3fff8bd7fffef7ffffffffffffffffff0001c40c0c00802fff42bfc3fffcc7
  | 1, 3 => 0xaaabf6fffef7fff000000b332f37ed337428fffd0fc3fbbbbfeb332fb7edccc4030003f0000fffe3bc3ff8e33fcccfd70003f03c0ff540b000108000
  | 1, 4 => 0x5408000108000ff302bfffc0fc3fffffff000108000333028fffc0fc120000004ccc04812fffe3b83038a328ffffff4ccd0c812000000000000000
  | 1, 5 => 0xfffe3bc3c38e338fffffff3f3ff7fdaaaa32b332f37edfff42bff33fffedfffe3b000108000fffe3bc3c38e338fff42b0003f8000fff42bfc3fffc07
  | 1, 6 => 0xfffffffffd0fc3ffff42bc3c38e038fff42bffffffc3ffff42b000108000fffe3bffff8ff3fffcfd7fffd04812777429fffd0fc3f000000fffef7fff
  | 1, 7 => 0xdddfdf4ccffcbd2555409000108000fff42bb333fb7edfffffffffffffd2333028000008000fff42bfc3fffc07bbbbfe000008000fffe3bc3cf8e33a
  | 1, 8 => 0xfff42b0003f8000ffffff000108000000bd40000003edfffe3bc3ff8e3ff000bd403fc0003ffff42bffffffc12aa0002fffc04812fffe3bc3c38c310
  | 1, 9 => 0xfffe3bfffffff3afff42b0003fb7ed000000c3c2f63f8fff42bfffd0c812ffeff7fffff7fff000bd40000003c0fff42bfc03ffc00fff42bfffffffff
  | 1, 10 => 0x555409fffffffff000000fffc07c3f0000000002f03c0ffffffffffffffffffe3bc3c10e038333028fffc0fc3fffffffc3ff8e33a000bd403fc00012
  | 1, 11 => 0xfffe3b40c10c010ff0003fffc04812333028fffc0fc3ffffe3bfff3ffffd1110084ccc0c812222020fffc07c3f005408fffffffff00bbfc0002fb7ed
  | 1, 12 => 0xffabf7fffef7fff000bd40000003ed004400000100000000bd403fc003ff777429fffd0fc3ffff42b0001080000001c43030714c5000bd40330003ed
  | 1, 13 => 0xcccfd70003f0000ffbbfffffefffff0001c43c3c01c07fffe3b000388300cccfd7b333f37edfff42bfc03ffcc5fffe3b4ccd0c812fff42b0003f83c0
  | 1, 14 => 0x333028b3300b42dfffe3b0003f83c0fff42bfc03ffc05fff42bfccfffc12ffffffb333fb7edff0003fffc05c17ffdfdf0003f83c00001c43c3c708c2
  | 1, 15 => 0xdfdc0003f83c04444014ccd04812fff42bfc03ffc00fff42bfc03fc800ffabf70002f03c0fffe3bfc03fffc0ff302b000008000ffeff7000100000
  | 2, 0 => 0xfffe3bc3c3fe3f8333028fffc0fc3f555409000108000ffffff000108000ffffffff33fffedaaabf6b332f37edfff42bfc03ffc00fff42bfffffff3a
  | 2, 1 => 0xff0003fffc04812eee423b333f3400332020fffc0481200abf40002f37edfff42b4ccd0c812fff42bf3f3ff7fdfff42bffffffc3ffffffffffffffff
  | 2, 2 => 0xfff42bfc03ffc2dfffe3bb333fb7edfff42bfff3ffffdfffe3bc3cf8e33afff42bc0038e328ffffff0003f83c0fff42bc3038e328fff42bffc3ffff8
  | 2, 3 => 0xfffe86b3afff42bffffffc12cccfd7000380300ffffff000108000fffe3bf3f3ff7fd333028fffefffffffffffb333fb7edfffe3bffc3ffff8
  | 2, 4 => 0xccdfdf0003fb7edfffe3bfffd0c812fff42bfc03ffc00fff42bfc0fffc02cccfd70003f03edfffffffffffcbd2fffe3b000108000cc0bd7000000000
  | 2, 5 => 0x302800000b42dff0003fffc04812fffe3bc3ff8e33ffff42bfc03ffc00fff42bfc010fc00444401000100000cccfd70003f03c0ffffffc3c38e3fd
  | 2, 6 => 0xbd40330003edff0003fffc07c3fccdfdf0003f83c05554094ccd0c812fffe3bc3c38f73dfffe3bc3c38e33dffcfd7000100000ffffff0003f83c0
  | 2, 7 => 0xfff42bfffffffd2001008000008000000000f3f2f77fdcccfd70003f03c0fffe3bc3ff8e33fffffff000108000fffe3bcfcf8eb3aff8bd7fffef4bd2
  | 2, 8 => 0xfffe3bc3cf8e33acc8bd70002f03c0ffffffc0038e3ed00000003fc0003f000000fffef7c12fffe3bc3c38e338000000fffef7fffffffff000108000
  | 2, 9 => 0xfff42bfc0fffc02fffe3bfffd0fc3fffffff0003f83c0ff540bfffd0c812fff42b0003f8000000bd403fc003d2ffffffffffffc12dddfdf000108000
  | 2, 10 => 0xfff42bfc03ffc000001c40000700c0ffabf7fffc04812fff42b000108000888bd60002f37ed555fdd4ccd0cbff000000fffef7ffffff42bb0010b400
  | 2, 11 => 0xffffffc3c3fe3f8ccce130003f03c0fff42bcccf8e812000000b332f37ed0000004ccc04812fff42bc0c38e010fff42bfc3fffc07aa8bd6b332f03c0
  | 2, 12 => 0xffffff000108000fff42bfc03fffc0fff42bffff8fc3fff0003fffc0483ffffe3b0003fb7edfffffffc03fffc0ffffffc3f38e3fdcccfd70003f03c0
  | 2, 13 => 0xeeeff7b333f37edffffff0003f83c0fffffffffffffff0000000c0c008020001c43030714c5fff42bb333fb400fffe3b83010a028cccfd70003f17c5
  | 2, 14 => 0xffffffc3c3fe3f8fffffffffffffff00000000cc00012ffffffffff8eb3acccfd74ccff4bd2fffe3bcfcf8eb3affffffc3c38e3385554094ccd0c812
  | 2, 15 => 0xffffff0003f83c00000003c3c71cc7ffffff0003f83c0ffffffff310c800fffffff3f3ff7fdffffff000108000fffffffc03ffc00ffffffc3c38e338
  | 3, 0 => 0xaaabf6bf3ef3fefff0003fffef7fffffffffff33fffedffffffc3c3fe3f8ffffffff33fffedaaabf6b002f37c00000000c0c00802ffabf7fffef7fd2
  | 3, 1 => 0xffffff0003f83c0ffffffffffffc12fffffff3f3ff7fd0000000000003ed0000003c3c01c07ffffffc3c3fe3f8ffabf7c3c2f63f8fffffffc03fffc0
  | 3, 2 => 0xcc00030002f03c0ffeff7b333f37edfffffffc03fffc0ffffff0003f8000ffffffb003fb7c0ffeff7fffff7ffffffffff3f3ff7fdeeeff70003f03c0
  | 3, 3 => 0x55540940c10c010ffffffffffffffffffffffffffffd2aaabf6b33000000fffe3b000108000fffe3bffff8eb3aeeeff7000100000aaabf68302f23e8
  | 3, 4 => 0x1c40000714c5ffffffff33fffedffffffc3c3fe3f8fffe3bc3c38e338ffffffffff8eb3afffffffffffebfa333028fffc0fc12fffe3bffff8ff3f
  | 3, 5 => 0xfffe3b000108000ff0003fffef7fff00000003fc0003fff0003fffef4bd20000000000714c5fffffffc03ffc0000000003fc0003fffffffc3c3fe3f8
  | 3, 6 => 0xffffffb3310b42dffffffc3c38e338fffe3bc3c38e338fffe3bf3f38f73d5544014ccd04812fffffffc03fffc0fffe3bc3c38e338cccfd70003f03c0
  | 3, 7 => 0xcccfd70003f03edffffffffff8eb3a000000000000000aaaa32b33282328aaabf6b332f37edcccfd70c0ff0bc2aaabf6830282328333028ff300fc2d
  | 3, 8 => 0xccce13000380300aaabf6b3fef37ff333028c3c00e038fffffffffd0c812000000000000000ffffff0003f83c000000003fc003fffffffffc03ffc00
  | 3, 9 => 0xfffffffffd0c812ffffffb3338a328ffffffb333fb7ed0000003c3c01c07ffffff000108000cccfd70003f03c0333028f3f00f43dff0bd7fffc04812
  | 3, 10 => 0xfffffffffffffd2000000fffef4bd2fffffffffd0c812aaabf6b332f37edfffe3b00010800055540940c10c0100000000c0c00802333028fffc0e83a
  | 3, 11 => 0xffffffc3c38e33800000000000002dffffffff33fffc0ffffff0003f83c0ffffffc3c38e338ffabf7fffe86b3aaaabf6b002f3400ffffff0c0d08802
  | 3, 12 => 0xffffffb333fb400fffffffc03fffc0ffffffff33fffedfffffffc03fffc0ffffff000388300ffffffc3c3fe3f8fffffffc03ffc00ffffff8303fa3e8
  | 3, 13 => 0xaaabf6b332f37edffffffc3c3fe3f8ffffffb333f83c0ffffff00cd08012aa0002b332f37edfffffffffffebfaffffff0003f83c05554094c010c800
  | 3, 14 => 0x342dffabf7fc02f7fc0fffffff3f38e338ffffffb003fb7c0fffffffffffffffff01c7fffc04812ffffffff33ffc00ffabf7fffef4bd2
  | 3, 15 => 0xaaabf6b332f37edffffff3c3d09c07cccfd700cff03d2ffabf7c3c286338333028fc000fc00cccfd70003f03c0fffffffffd0c812fffffffffffcbd2
  | 4, 0 => 0x5554094ccd0c812ffffff0001083edffffffb333fb7edfffe3bc3c38e338ffffffffffffc12ffffffb333fb7ed00000000cc00012fffffffc03fffc0
  | 4, 1 => 0xcc00012ffffff03fd0803f0000003c3c01c07ffabf7fc02f7c00ffffffffffffffffffffffc03ffc00ffeff7fffd04812ffabf7fffef7c12
  | 4, 2 => 0xfffffffc03fffc0aaabf6fffef7fffffabf7fffef6bfafffffffffffebfafffffff3f3ff7fd000000000001405ffeff7fffff4bd25554094c010c800
  | 4, 3 => 0xffffffc3c10c0100054080003fb7edcccfd70003f03c0fffffffc010c800fffffff3f10c0100000000002f03c0ffffff8303fa3e8fffffff3f3fe3f8
  | 4, 4 => 0xcccfd7000380300888bd6000000000cccfd70003f0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 547 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 547 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 547 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 547 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 76
  | 6 => 3187
  | 7 => 5427
  | 8 => 886
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfaa35cf6
  | 5, 0 => 0xd7a50427d57d7364ce2695bec5439eddc147a1cebfb490f2be26b030b99548cab6c66deeb612e0f7b2b1ae86b20598dbb17e0924b133cb6baed3faa9ae9d7c71ad178faea1c295e39ff814ba937d81e2933f5100902f6b8f8f694fcd8805489884c4f44f82fcc15871a1bea07073d2816f68136160b2498859df37c554cda27954b10d0b509cdaf64eeb10f44a563921498e224b458925fb4429c2d3419d42ab3f94eb003ca5b8833b617d3b391332e938db0f38388c4ea035b641ef30f7080d2f56dcde2dfaa5772d03694622656d5a20bd18cd1cafd0b11a077bf214e81af412226a620d06ea9e0cee05350c6ccdb906f786ca02e354b5013ab6ad001cc509
  | 5, 1 => 0xff97f5b5fd56c89cfb25e326ef1b71c5ec38e14cec2dd472ebf15bfdea418816e2665248dae566a3daa39ee7da124b37
  | 6, 0 => 0x53f3f98051d648404aa2d2e047724df0457981b0434951c0432c25404319f4e04240405041622660403ccb803f669cf03ddfe9703d0493d03cfcec6039b0674035c9932035a2eed03547197034d24040330c8490317b3d302ffd07002fb5a8202dc66c602d338cd02b1948102a6c38e029b3eb602881165027f86ca0276619a0267e1070260563702519e38023fab94021a88b70211667a020de27c0207b9c00207ae4701ff900801eae11801adcf9d018e6daa017b573c016b0035015f1420014b28a8012fc9c700de1d4300d4b60800c78cfd009b8dbd0090f864008c0b410070e1f70068fbb90056d398003c72030028b07f0010041b000357090001bd4f
  | 6, 1 => 0xb88db1e0b845e960b8161930b7685550b7649eb0b7209810b5b66b70b4df5f20b0964110afdc0240ad4fe250aaf0cbd0aa3eb5c0a98ad620a6d209a0a5b29360a55ecb40a33c9650a2ed9500a2e31d80a2c20b20a28a3c40a08234d09fa4f0909cf589909c95e8909a9f761098e3f750989d196097f4255093d016b0938c8cb090fa7b8090c78ce08ef4deb08d7f62e08d7ae9808ca828108bad9f608a115d80854cecb084f6f8d0841d8e007e8a2d707e80f7007c5248b079269520755159e073c0d490727e097071ebcc606db0e9a06d77c1a06823aab067eff1d0671237805d9babf05d5e5b405951627058ba9d70574c152056f21f805487b8a0545f51c
  | 6, 2 => 0x1123d9c810fa373510e6c21710e24be810dbe30610c4c02a10c2f21f10aa18da10a3b788108dfb001065fd7e105191921046ba54103977f310063eb80ff9cf670ff0ac860feca8e60fe685b60fc91cf60fc2b6760fb71aff0fa5007b0f66ac310f56ed810f3aec1d0f39231c0f256f9e0efd143c0ef537a40ee552260ed8b6100ed643e10eb726720e969e9a0e9214770e781d6d0e4e0bf40e33c7b90e21e2990e2146200e0e95170dc001ce0d8db8e70d6f2abf0d69d37f0d397a6a0d1bc7700d19c0ea0cf6f44e0cea3ee90ce7bc290cdf040e0cd400c70cb5ec770c8e59e10c7581350c62bdfc0c33bbdf0c18cba10c0778950bd4b1ba0bc672780b97cbe4
  | 6, 3 => 0x16f8a2b716c8c6b616bb4fdc16ab8c8d169d6172166d087c16597d23165804d416541029163ee1681622100f161fa33916192450160cb2bc160be5361603466915e6266715db5a7715a2625a158a9cb6157d3028156f3fd11565397d155a4011154a76851545aad415425a96152bb1b214fda40614fc2c4514d552ba14c27d3214bb9d2a14a971c5147616f114701253144fa6681441c5811432438d142f9c2c13f2f25413e2b97213ce5d7c13bc8c89138d0fd9134452dd1326d404131a19d712e36a6512decd1112d23d2112d149fa1263f20b124abcb812181cbc1214170d1202698511e2937811b73ca21194833e117a78821167e130114bfb35112bfec5
  | 6, 4 => 0x1c788ac31c660f9a1c58ba521c3f91601c2964621c0d49561bef3e6a1bd96c7a1bb968751b8c06e51b89e3561b860e4b1b7ade9a1b6e17d71b58a0251b45c8371b249d431b086b821b0808751af83a7e1aef682f1ae554351ad25a2e1ad12a751ac6de4e1ab002d21a7a626e1a413a671a3a2d781a2c019b19e0fc1619d6d28119d1615f19bf5f9319adad2e19a4c687197b7b61197535d219625df91957ecbb1948c77d191751fa18e3578118cb4f9718b03c5618a3849b188361641861be821861bd18185ae160184b91ca1823fdfb181928c218150eec17e9672d17da74f317c61b3817b1544817a19b7017863f8e177c24c617406b1f173f9e6017332d62
  | 6, 5 => 0x222afd9a220765712204d48e21f40ce021e76ce121c749e521c2d36021b6709221ae8fc721a14247219bbe502163aa032126728220e8993f20df39a120d921aa20a75a5120805976206bf89a20549cea2039fdd72014f6ab2014b8841ffe04371ff602d21fe5a0601fe561881fde28751fa49b991f9d285d1f9b086e1f77865b1f6d54d51f6acf811f68bda21f2666671f0402151ec4a87f1e92a1f01e5350061e2327cd1e09ddfc1e06cafd1dc970701da48c7a1d98cb6e1d9838071d92a2031d8f9a941d8aa4b11d76f6611d733dc41d59b6521d2cb1601d0a02501cf5940d1cd9d9451cbe552a1cb5070a1ca1bdb81c8f26101c89f04f1c89d32f1c839202
  | 6, 6 => 0x274bc6452735675027220fb1271ccf7b2703085a26d8184626d69aa326b89a8b267b850c26298a79261e04cc26159ebc26135ace2608ac442601808c25ffe70f25fefa4825fecbd325fa3fed25c844eb25a49d1f259f8a24259f09352591c76d2583b865256ecaf125294161252673b224fc96af24f266bc24e5027224cf7dd024ad3cd32480adb424736c3c24705666246614a82450e7f62425a1242422417924045f6023fa7c3123f30f8223eea0a223e56af623d16eb723b1ad83239ac013236605b52356c797232939762324530f231d4e8223154019230cdfeb22df1cac22ce87ba22b4916222b4741e227c8dde226ffe652265eeda2236e6bf2230caa4
  | 6, 7 => 0x2cb0be4c2ca7cc942c8421812c7da6542c6ef2492c655a002c625e172c26a35d2c076e612bf387c22be8ef8a2bdfacd72bc851ee2bac867d2b9e44a72b95bcd92b86667e2b73c0452b69a03c2b5925ee2b5562512b5107eb2b4fd7bb2b3483842b15afcf2b0ab76e2aed239d2ad2ef212aca51292abf02332ab3b9702aaa768f2aa842792a857b512a2f0cca2a2860072a202c372a0d24d32a0b41e229c07ba329b64bb2299b7177297a564b2979a8ed296e8c38293e57242921911f291139a22901ec2e28c11af628b9c5e428a9b2a32895192a288899a1288293d3287678ef286511dd285811e4283cea1428320f132817150627f50c6827afc94d275c0372
  | 6, 8 => 0x32e052b832b690b232951f2932826ce33277168d326c1b9f3250c1a13239fbc631d3830831d2123231c81cf231c3429f31b24bde31af2cbc31ad60fd319fc5163197e8c43190fe98318a94733182fad63169ce3b315f4e55313597be312f9b0d311f250a30e62ab730d6a99130bf5dbd309f238a3091bd3b30835c2a304df4553045543f302fcafe3008d22f2ff162fe2fe7c1d32f8582f22f63aa312f6254932f53464e2f4bd2322f3a0e742efc60542ee6ef452ee484172eb357d42eb288b42e9bfc242e8f47ec2dfe2a662de0d1bd2ddd391d2daaeabe2d8a3db72d80ed182d7859662d5572c42d1ce2c22d1c918b2cfd4cb22cf6ecc32cf5eb502ccf643a
  | 6, 9 => 0x36bea49a36a6dd22369f127c36948cac3689b529368813c1367098363650d022364999113640709b3628b0ea360b47e335e23bea35dde07435c1415f35bdacab35b1ab2835960758358231293566ee453552552735362968353206af352b8bd8352879cc3527a9f5352731bb351e06e5351c8c793503a5e834eea3f034bec7ee34bd92e334ab512834a9831a34712ba234462b0d3445ac783438e2333417cf0d3417c3ef3417996c340c055d3409a31234097f5e33ffa54533f7560933d88edc33d3506433c4c4b133b94b8533b6f39433a9a00d33979e41339678d03395cf303390e857338dc01b3387c5c4335dbd2c333a9ca73328fbc032fd5b1e32fc7e7c
  | 6, 10 => 0x3b6501de3b10daa43af764db3add70e53ace1ec53abc37383a9b4d9f3a9af2043a952b093a231f303a188fff3a1813433a163f8a3a08e1e93a02b01e39fb5db839f2383f39d7878039bddf0e39bda60439a88907398c2b7c398a06f63975670b3973fbef396f02363949e9473940fc50393630d9393339fa3932ec553920870838f94e0138f34c6838ed521138e9715a38dcb4fc38c2cc7738aa97423896d9d2388e7a04387b52bb3860a14c385a17fe3859bf82384a469a383ffab63837b17d382f066c38132deb381151f737f986d237efc1de37c3aae537aeca8137a70e8537a162bc379a7acf37540cea374712233723f062371fff3136dd380436d1a761
  | 6, 11 => 0x3fe752df3fda6fd23f6a061b3f357bf63f27a88f3f2774f63ef4db5f3eca1b843ec522fb3ea7bc7e3e99dcfd3e7a99a63e69ee7b3e58ec623e51fe3b3e4013043e38c2383e3195c23e2dc00e3e284ac43e153a743ddf1f713db999d53d9545a13d82e0e93d6e69073d5ff1e43d5754713d454e7f3d3e0b653d3af7a13d358b433d292cba3d22d0e43d21702f3d09a9933d05d8f23ce6c8863ce2c1c13ce1ec0e3cd5bcbf3cc117773ca620c33ca1fe0a3c9ad3a53c97b1a23c8ba4b83c75a6f03c6b78793c57f9a43c545daa3c3459403c307b343c2d8a3e3c1b1e003c1b0d7f3bff43923bdc44ce3bcc4b8e3ba67adf3b8eb2e53b8790c73b8684b53b73fcfe
  | 6, 12 => 0x45f0102a45eb319d45c6b425459a6438456dfb87456c56fc4565b4f14559780a4550fb144515788f44dbe6ee44d58c3444d0076e44b70f6e44aedc3144907b3c444b5517443e78e944193257441460eb440b376843f72bbf43d138cb43b78a8843aebfc643a66a4d43564c224346cae64318995042fcf85342f2322142e2f14742d0ac2b42d064e742ad9c6542a613e74291b6b3425bc8f0425679f64235a3574226a3c442178eb0420a4dc141e2c80e41be250641b358da419918214193168b419260b741896c3e4187d76841826078417ae7e7414e6d3e4134422040fa4e5f40c8f13b40af0f674063e2074044b4b0401fce3240107fd9400292d73feef488
  | 6, 13 => 0x4b027dbe4ae9b8ad4ad2714b4ab3ce7f4a901bc54a6db37a4a5b79bf4a23a4084a0f1ced49f4bbfe49f3076a49e7e61449b5194949ac5aa8497ffcbe4971ec70496e353149681476494110ee49355c6f49134c5c490de5c348ef6ea548e46cb248d8f37f48d0dc1848c0c23848b27bdd48aca71348766c384874d41148634aaa4846dbc3482ccbba4821d809480ebcf0480843f947ff598647e2deff47c7271347bcc64547a9724247a40fe2479e3e60477f839e476d8aaf4754f4b44723bd4f471660014714aa594701a45b46f8d02f46ec251846d9fd7646afd7df46a7a2e84659b8c74650dab04626f8fa4614f94a460b879e460912a14603bf3f45fe1cec
  | 6, 14 => 0x50e4919350e4481950d6476b50a3a316509deae4508cbf0e5066dd675064c4405051045a5046d1444fbed1054fb7725c4fb16c0a4f943fda4f5a6fd74f51c95d4f3c8a664f2cf1304f0c4a594efdcb774ef442cc4ee4194c4ecaae604ec6e29e4ec2c3c74eb0c7724e866cab4e838fd64e532f004e4c7e254e3b60b84e1594024e08c2864df6deae4df13e994df0029d4ded76d94ddb9c964da559464d7b96584d5ef3184d35fbda4d26eda44d0a85544ce0ed424cd8dcd14cd2c47d4cc9953f4ca413f14c9d57584c9ca0254c959ce84c7d3deb4c55f1934c2df3f54c2a17f44bfdb37b4bc3ad704bacebc84b7803c44b47045c4b3259c04b29ca994b1d1c2e
  | 6, 15 => 0x55901fbc552bf2be551480405511616d54e594f754d79d8d54c2aee554b65dcd54ae4e09548681cb5483357b547ca7b254754b9254703f9a546d7cbd546713a05461e7f35428bcff541fc77b540d544c54083c6f5407119f53df7dcc53dde8a553b1fe455385040553646a2a536245a453465784533c3921533a9370532577095306af2e52ff7b5d52eda6df52e7737552e5b3da52dfcd0d52de897552dd79da52cdc40e52c514fb529ff70e5271400e5247075e521ba1105214eb315207451a51fffd4351dd8a4651cd0f6551cb469751b439c451afdf3c51a9a991518a1b8951551b20514fab4b514a18ff512e06f551257e1d5120008c511c520350fcb6f2
  | 6, 16 => 0x5adaca6b5ac80da45abd12275ab38f585aa93a5b5a85b4cb5a3722c35a092de959ed4220598830bf597ff8b959628bb75947410d593e7dbb593bb5cc5913ebf45904cc195903102858faf3d758f9f3e758e3a50958d6bd3a58cafd8058c9254358bcfd235896ffd4588e54645877800a5865f1cc585b335058554566583c4213581e652957f6c04957e7fbff57d6cc5b57c3520857c1218757a90a4d5797c46e57465c3b5737fc865721b1fa571d8d2d5715a89e5704373556f7ea7e56f24f0c56ed9aa356ed28e656e957e356e2f7255684fb91566e39e956596f52564852af56303852562c5968562b742b56216f5556010aee55e3f0b255ca554155a88e45
  | 6, 17 => 0x5ef951a35ef79c135ef65f605ee585065ed828d65ed72e925ec960905ec63e8e5ebcb30a5eb7440e5ea19efc5e9495495e8d84885e8938c95e82695d5e74b1945e734c665e347aea5e2694cf5e2393c55e08a1fa5dfbe1915df94f9f5df171055dec9f995ddcf4515dbcc0fd5da62f275d7150545d5eee7b5d4d884c5d4066905d23bd825d1db3465d17d6125cfe4a575cf85b635cf2a95d5cd1fa5f5cca70cf5cbd2cd95cb15bad5c9ed8675c6fd9925c6ddaa05c69b7e75c5d75985c5b0db95c3332565c1646e45c0bb5525bf5441b5bdd74185bd67f485bbf93205bbb06bc5b99a59c5b94a3b05b9029a65b56494f5b4f4aa45afc652f5afaa1155ae31dc3
  | 6, 18 => 0x63959bbd638d5a01638d57f7638692ba637f33116362d9c06354f61e63281091631e05ff631d5ccd6311760f62e6247162c4e45f62be635462bcab6062a726be6286edd262826fa862539002623f7d446208b85061fa16b761eba5da61d813c061d2dd3a61b5221761686b56615ad0686143e9b46108626f60fbfbfd60facd9160e632c660e4581e60d9ed8060d881d560d4322560c081b760a1bfe5609b2868608dea29608d82466082bd34607b049e6069e3286066ca5a6059dc2c6032cffb602fe574602cf47e5ffaaea55fe777655fc84ed85fa5e51f5f907b815f8e164e5f76091d5f72a2e65f645f245f3c4d2a5f31b6b85f240cb15f2111c15f16df6a
  | 6, 19 => 0x682674af67c4494a67c02be067bf79fd67bb5db467b3db4467ae2a0667aa98dc67a285d06794762067863c046784fc90677f730e6776277a676007d3671338236700039d66ef05e066e29a4166ca32af66ad06a566a1b7536694ba2a66427f576641f602663ce7a566376cf6662b41c7661467a16601cab865d2af0365c4c44a65917be46570ddf4656aeaa06564ec676552ec76653d59ad651f5e41651a2b38651986d86511faf3650a986e64f9b89f64f870e464d0a8f764cdf56364a4eaeb6477138264742e2c6466010e6464cf5f644c16fc643a682a643472ba6433b86d64273b60641d25ff640d966a63f12c2a63ee5ec863edfd5a63e8e7d063d77ef6
  | 6, 20 => 0x6ddedeac6db7bc7a6d6870fb6d55df3e6d47ed056d2613586d11b7626cfdb5b76cde323a6cd4e3c26cc90c1d6cc5e58d6cb379da6cb368826c704b8d6c56b28e6c2fbefc6bff09136bdd96406bdcae0e6bc325556b9b69be6b9b3ba16b96c0446b8293ac6b18e9cc6b0275506af133956ae637a16ad33b8e6a6733406a5923076a3ed6696a03e81869f1035b69c3f48e69a151a26996c60069904ec9698fb10a698d51ba695389a76951f911694e741d694821aa693b98406934a9b3691770fb68e9a55a68e7699368d59fa0689b02756899923c6886e423687b3c21687a976d6862035a6859eedb68583af7685799ca684c0f0a68442980683f67d5683f3513
  | 6, 21 => 0x72a163f1729e8598728c6e52727cabd57278a0d57225902771fb3d7371e35aed71cefef771941a81717dbcb77165551771619400715349d87135661a7121aa6770f7452870f3dec170e40be070df2fcd70ce06c770c44dfb70b60f7870ac8dc6709e8709707ec0b5707196ca706b4939706a7d4d705d736f703777bb702c38c17020915d701e9a3d701d61637018be3770123227700ee593700af9d06feb337c6fd531076fd46fe16fcecbca6fcbe68f6fc9e6366fc691696fb1d6f36fac8dc36f2dc9df6f1b2bce6efec4146ef5db166ee889816ecee48b6eb338bf6e9ed76e6e8e9c7b6e6707666e4fb09a6e498cfc6e4916ea6e13b8366de1e8406de07b1d
  | 6, 22 => 0x784f2728784398197840547578344556781f31bb7808d31a77e204ed77e0c4f377d8104377a7ff59778d2fb6778a5a3e777a01e47716bb717706196e76fe404b76e5d9a776e0500176cbf1127670aa4e76647ede76586426764d3db5764757ae762b2d357628a97c762081c1760d2229758cf4887554889875482a50753e4dc375394adf75319faa7505610c74f3bb4c74ec75c174d13a5874b25b237495f8477484140c745775c17443984e7435dcba7408aa8a73fa28fd73f21cfd73e16c9773d9f90173c23285737a786473794483736c3eab736aa94c735b8be27354790772ffd3cd72f9837772f3ad0c72ef6dca72db4ed672d87a3472b4d3e172b0ab21
  | 6, 23 => 0x7d8e09817d5bca797d53dfa17d3caded7d2dc2fd7d2650117ceb3e317cb729807cb170dc7ca423e57c8d09807c6ce0547c19adc17c17bbf27bfa35a37bf5a1917be36d2d7bd61e6a7ba639fb7ba52df57b7e3bda7b62a7bf7b6214587b4ed1cb7b421bc77b3296927b21de917ae0a11d7ad0a7227ac3614a7aae8e8e7a98c0657a84d9c07a8191237a7e1dfa7a6ddbe47a6a448d7a5afbe27a31b32a7a2fa2927a0824227a05332c79fb849479e29adb79d088d279b23732797e23cd7953bfa779060d0978fc4b5f78f770c678e004b178d650c278d247d378d0ba3878c7d28f78c49b4a78b9448078b1fbae78aca76e78737fa878720226786cd3f77867791a
  | 6, 24 => 0x832ae157831899928305193682f5c9a082c1f60882bf46c282adde4e8289f9318284acc9827934b4827601278272df2482518971822fd878821e84ce82169e8b8208b7c08206db2581f0db4581df51eb818cd6a5817ac47e814c867f8144c316810b9a51810993c980f9925780c37e9880ba614480afd26880944579808661d780854553807fbcbe8077b112805659048037675080107d407ffd775e7ff4d9eb7ff4ae5b7fd5e9887fce92327faf31427f973f777f93abe27f87f6277f39b5777f04e66f7ef04ed37eeac84c7ed7ad337ea096327e9fd6dd7e8081947e680d3b7e60fefe7e553e657e29c0857e2588eb7e1f22cc7e07ff1a7df096b97db4fb2d
  | 6, 25 => 0x880be35d8809dc768800a86387e76b4087e49c2787d5f66f87a21c4d87903a90876e440d875c448b87460dd78710e04f8700d75586ee4ce086e58eb186db31c786d5ccc686aa541e8688a83086865812866f6ff4865abfa7864eafa08647a48e863f764d862ee94c860d9c0685f0e41685a62d4085972da5858efd6085849878857573518571162485673b908546e8058542b6be84fccbd184e7209c84dbad8484d9857284d4a6c584c9724384b867348493419b8485fe98848412ea84437937843f71ee8402220783eb336583e8d8fb83d3fa5083a05ac6838d808e836590688364f769835cad8083563229834af6d0833bb76a83351959832e4de4832b54ad
  | 6, 26 => 0x8c5f337f8c500d2b8c4b794a8c4b0f768c315f5a8c1a99ab8c183e0e8c0b847c8bd0aa588bc99e298bb47df68bb345848bb335ec8b8de4ab8b8adf328b7b53878b6914fc8b528bca8b46a6728b392fdd8b31d0678b26b2cd8b17a7258b02f4388aee70208ad587c38abef05a8aa83c0d8aa38bcc8aa13e2d8a9412f78a74e60e8a72c1208a6cee148a62581e8a4194dd8a34afee8a18015f89fd17fc89f5a01189ea70d589c7895789c28f9389a9d6e489a1e8b68997e949898648628980353e8966a7c7891953ba88f0e31588caf2a4888b776d888a45368889522788747dca8867baf38864399f884f57a2884391e688279eb98825b57d881f883d881d189a
  | 6, 27 => 0x91a5ca28919d2cb59186470191737b0e916748739139874d913862fb91331bc490fd1ff790f2445e90ea0a6b90c9677d90c3345090b2209290a93b2e90a42e619095c0a49095b374908939df9070b4e6906fb5cd906880859048e8fc901671e4900f58679003d817900056b18fd2b3ad8fb2ed598fa3f80e8f9215868f91a0138f1470088ee6f56c8ee2d9d58edd9fba8edbe7c28ed8b8e88ec5a6ac8e9fc9268e8a99d18e850c5c8e77fb268e7462368e26e5f78dfd058b8dec435c8dbb3f4f8db717c18d830c3a8d6645da8d5005f68d4bf2b38d42e7fa8d3a82d58d34c61e8d269bd68d139d2e8d11408e8cdcd1dd8ccbebba8cc6e4088caed9398c9c9d9f
  | 6, 28 => 0x9624fa6796209622960ebf4895f0635995bec3e395bb503095ad347595ab193295a5790b95a277449592e75995929fde95615a34955b95089554ae6595521fb29532bc31953258c8952b36aa950fa5749508b3e094fd869194f7c06194c9a30c94c2e80d94b6390494b579b8949b0abe9488b53c947c45eb947417349473849b946f1f6a944d2fc194468466944258589436e1fb93f7343d93f2830e93c1e2da93abf18493a4b7de938603d49380f16c935eca14933cb471930249ba92f9ae4292f021f192a927389284fcca9280735a927cbed5926671a692636a6e924f1ada924986af92307ecb92247771920ca6d891f7706991df30cd91d22e7091c1f1aa
  | 6, 29 => 0x9b2b90fb9b29ce359b2775489b1fd7f69b18a6099b0a4b0e9b05ece89ad7c0059a9de0199a8384799a76486b9a755b399a5dd0fb9a33f4ec9a2abf209a0466569a00970b99e5b93a99cced0999ad60459988eb5d99819b6998f04cfc98ebe00198e8341898d0b39298c09a8698bfb8c798b27ea998a7f59d989e508f9879abec98721e9f986d1c739852c3d2984c3af29829b938982629be982307bb9816e10598075cab97fbff3397f6143f97f4298a97d28eaf97bfe32497b8e05797959a1a978d39db978028ab977d6f669779e0c39753e347974cb74d971060f7970f91d6970990619702b90297020ce19700aca196ef92ff96ccd29d96b01561964ae815
  | 6, 30 => 0xa0d14da6a0c68b8ea0c25b76a08c73c0a07a79cba05e96c0a045d3e7a032fe55a01cf92f9fce71729f811bd79f67cab99f62f4729f56ee669f3db9399f38d96e9f1a8c4c9ee70fa99ec0fab69e9bde779e626cf09e55a0369e5059cf9e4751f59e37f7f19e31851a9e2dbe589e08aa719e01aa759e019c0b9de098dc9dd9e8319dc857899d9609859d8eef8d9d7534c89d65bf3c9d2bf6129d1ecbc39d1e6ca49d13f6189cfc2e2a9cf57cda9cea49f89cdd57e49cce084e9cc92ced9cc5a6da9c9e75779c9b9f469c8b5a5e9c72a3fe9c34c92f9c33cacc9c325eea9bf6c37c9bdf16c59bca97099bbf1e349bb73cb29b8756509b8547f69b736eb39b699593
  | 6, 31 => 0xa589533ca563ffd6a561b025a5564fb6a54be240a53f7401a5363430a51c2a07a50df199a4ee6f1ea4e0dc78a4d7fbf1a4ace1b7a49f23daa47f26fea475cf43a4518f6ea450fcbda44d4f3fa44a397ea4374f60a422bf6fa40b96a1a409ce84a3f9fcdfa3eed190a3d33496a3cde597a3b5dac8a3ad2e22a3934aa5a376414ba36b5ddaa3593c72a355e24fa354a817a340c1c0a30b7a92a304b04ca2f30394a2ded678a2c94fc1a2c78c72a28cfa74a2825c71a2467e08a2362407a2153168a1f7c6eba1ec2377a1e78f24a1cac242a1c6b572a1c6a7ada1a70bc8a190e44aa1892180a17b64dda1698f59a143ef1ba124343ca11d0016a1193d93a0e91efd
  | 6, 32 => 0xaa4ba25eaa47f47baa22fa8caa1595aca9c1b6cca991c076a98398f3a98248d7a975a01ea95d735aa954e075a9438616a91f1f3fa91c923aa911a7f0a8fc3611a8ecdd08a8cc5a0fa8770f2da85631f8a822e69da7e8433ba7dee9b6a7d54439a7cb1083a7bce3bba7a7cd3da79fc506a78f566fa785f360a7741fd7a76c1020a7505899a7475b4ca73707e6a735fdeaa7348399a7232c5ea70aed3fa705aa9da6fc76d8a6f149c1a6b47bada6ad488ea6a355dca69b5430a6841c5ea6768364a66f7140a669e365a65aa788a6401149a63adfd7a62f42b8a623b7f8a6227984a6195587a60f5e6ba5f5c854a5f1f0e7a5f18c7ca5e62087a5c1ad00a5a269a9
  | 6, 33 => 0xaec75141aeb82623aea6853caea2994fae8db866ae8d6089ae6945c9ae6211a5ae42f227ae341a2eae30a9f3ae2bd887ae1aaf26ae1a8a93ae111fefae0f20a9adfd5b9badfccccfade9db15ade9a51baddd367aaddbdd6eadcf72ebadb78542ad909f9bad818e10ad7f9f7ead7ad9cfad7a9cbdad73aa6ead59d44aad45c2b1ad3814cead333785ad20936fad07cc29acfc0d03ac980be7ac76928aac637b96ac420587ac3ed7c8ac3eb054ac2e37d5ac251fbdabfa3faaabaa6d1eab99d814ab899e72ab857edeab73251aab6eec7aab42c875ab33076bab29db95ab20e42cab1f2a7faafd0d72aac95baeaa9d41a0aa9d2897aa9cf560aa825d93aa79f4fc
  | 6, 34 => 0xb400acd4b3bd8432b385accdb385203fb366fa9bb33eb2e9b335ce58b3309c06b3255d5fb30fd224b2fbe44eb2f7a269b2e65facb2d68814b2c41eafb2a9915cb2a46c3db2a179deb28ea75cb270e115b222cc95b21f9a8bb2059d3db20591c0b1fb1a23b1bfcf4db1bf50e4b1a7c4f6b19e94c2b16f46cbb16dd8c8b13b34ebb133677ab12c21f5b1260616b10769c6b1001cd8b0fc2df8b0da820bb0da4b8fb0ce6252b0b78353b0b3b2e4b0af902bb0a47c97b088540fb04c36d4b049f617b03c8b12b019f5c5b00787c6affd3915afde2bc1afb6fa08af80502caf6ade8caf5565a5af272989af1ccb93af19b16eaeeef716aee19d1eaed4ccacaecbdfe5
  | 6, 35 => 0xb85143afb8467b77b840ed9fb83a38f8b8259a75b810369fb810243bb808edceb7fe176eb7f31432b7ede39bb7d99b32b7d2c964b7c7a26ab7ac3bbdb7ab5bc4b79896fbb78d6364b788427ab78692ceb7809a34b759ce4ab758ea39b7478f2eb71a3c49b7139633b7078743b702945eb6e6a108b6c9c6beb694c0f1b68fdce7b6799960b676b425b66d692fb661a2ffb64676bbb615827eb5e2324db5d89775b5cfef88b5b63d2bb5b2e982b5af5b35b5a42555b59a9ed4b5959cbfb55e2d92b5437567b541d441b53fea7ab538f18db529115db524d291b4f2f087b4ede1d0b4de2b96b49c96a5b480e067b45d2191b4530e97b432ff91b42da63ab40c339a
  | 6, 36 => 0xbd9609ecbd91ab4bbd89220dbd856cd0bd66e22ebd5f6596bd50f050bd3ceea5bd234993bd195056bd075c75bcf80b4bbce62681bcaf6157bca7e8aabc9fcb20bc93c87bbc6820abbc5e719abc59c3f4bc5712c7bc462169bc2ef832bbfc830cbbf6cbbabbf07120bbed7016bbc1cc9abba6d0a2bba463c7bb95a876bb390de7bb1c2dc9bb12a166baf34ad8bad10ad7baad2875ba9f79e2ba9cea93ba91050fba7c3bdcba77ba1cba64b26eba4f4c71ba432106ba2de7acba0e2988b9f444f0b9ef37f4b9e777f7b9d72906b9cee9f8b9b9f71bb997d8cbb9968a82b9713acfb9671d74b9653685b8ed26a8b8e487d1b8c66859b8c34170b8ac20e2b8576359
  | 6, 37 => 0xc22d2ab6c22a6080c20e37e5c20d7555c20ce1eec1f7c984c1cbe9d0c1c081e9c1bf289bc19ddf07c19c86e2c18412e0c1749f08c1643c4bc152b6cdc1444ecec1397415c125c4ecc10cc247c0d37634c0bb7900c0b000c2c0920075c07c5334c05fca4bc04c12abc042ebc7c03f93bdc021bcacbffe8d3dbffab832bffa3faebfc85af1bfc5be43bfb71b14bfa92e9bbfa3b386bf84d4f4bf7654e6bf641216bf53b509bf26df88bf2420eebf114b76beff062bbefd0c93bebd682ebeb73b7dbe95fd02be5c361bbe5765acbe54910abe46faeebe3e1d0ebe2aff8bbe1fb40bbdf559b3bde89ff2bdc20a38bdbd326fbdb2a608bdae694ebdaccb94bda7adcd
  | 6, 38 => 0xc6831abbc672cac1c66f4adcc66ef354c6444418c637a140c625200ac614d73bc61228d8c5fd5e6bc5f9dab6c5a1f201c5a12d84c59b1c69c57fe2b8c54b63c8c53d89fdc529e424c523b194c51c6a56c51b0723c4c535bac4baa597c4937516c48b5772c479f1d5c475a69cc467295ac464d16cc45e967bc43d8920c422b908c4229849c420a585c415091cc4123a3cc40ccb65c406c3f6c3d3507ec3d1aa84c3c6a86ac3bf834ac3a5fa49c3a42bbdc399cdb2c38a8b80c381b5e1c34f6020c34137aac33dfb28c3388c3ac323322fc31bc7dcc31a87c4c3126d10c309fce1c2ed638ac2d474bfc2bdc04ac2a4d4e0c2a06f27c2966069c26195f5c2316c40
  | 6, 39 => 0xcccf8606cccd34c7ccbe9e5acca9d514cc9b74d8cc81d00acc59384ecc56f4e0cc35ed29cc22a61bcc2040e7cc1b0ff5cc10aa7ecc0050b3cbf69f52cbad99c4cb9c2ceccb1fda0bcafdaa62cadda51acad7f953cac619cccab7206bcaae937eca9ffcf9ca81f258ca7e41f6ca6edb80ca446c1ac9dd4f89c9d24619c9be5ab4c9af27d2c9aa3fabc9a1d3e9c98026a5c9693a08c9527df2c943a257c93b844dc91d843cc91c2e00c8f2db89c8e6d91cc8e1022cc8ac0ce5c88f046ac84812f0c83ecff3c82ea585c82d8d10c8123e71c80c58dcc7df3805c7d59a49c7cfc322c78ab8b1c757de2cc7205849c71e015fc71a1168c7181276c6e7e24cc69657f4
  | 6, 40 => 0xd2a224bdd29b16a9d2746b7bd26f1166d2555ac5d2301433d227cfcad2192c4dd2190398d1e96e5ed1dd9f7cd1c5a1a2d1c2d400d1be626cd19c6ca2d1984e90d1932a44d18f0343d18e0737d18c2f76d1793065d153675dd0c7cadfd0ad7dc0d0a2056cd0986654d088a448d067d7bfcfeb0639cfd4aa74cfa6467bcf994254cf610ffdcf54d149cf3ccc64cf3271abcf11303bcf0ace95cefa2538cef64ed2ce978d00ce931fa6ce7d04d9ce766a17ce5b0356ce2fcfa7ce05d664ce027342cde62272cddbd5e5cdaeeba2cd95c2e0cd8450b7cd830333cd65123dcd56830ccd2f9a87cd258c51cd22578acd150e54cd0912d0ccfcd6afccf3bbc7ccec7ffb
  | 6, 41 => 0xd7389038d724c79fd7184301d70b6d05d6f979b6d6f3b692d6abe487d6a29ec2d69761b5d68bab70d67c4ef6d6708a27d65a4e6ed642290cd636b048d63202a2d630071ad6105984d608dde3d5f6b48ed5c041c8d5bef883d5994774d57aa35fd56fe19fd54814eed53029a1d51e045ad505ba3bd4d01104d4cbda4fd4ba737cd4aa2c52d4944a12d484a131d47d70b9d4709aa3d4583b34d44886fcd43a869fd41e9489d406c242d405c008d3ad9e73d38b0750d36d5b06d354427fd34fca6fd34c175dd3443281d32ef992d32693c9d308e32fd2ffdc7fd2fb4f2dd2f0bffcd2ee6156d2ed173cd2e32d08d2ccfe47d2c30ba4d2b4ab54d2b109d8d2b07087
  | 6, 42 => 0xdcb9649cdc86efc3dc67067bdc51bba1dbf27e72dbcd1d99dbc3ec6ddbb7029cdb74c590db4cddb6db26bee5db19ed00db181f54dafed3c1dae4bd42dae31a2fdad7dbf4dad0308bdac0c1b2da9cbe90da8f4727da7e0b46da7903a0da6b4688da5a9075da383ba1da34cd8ada2b545ed9f9fb5ad9e74729d9e41fe1d9d27e5cd9c2dd0ad9b33be2d9a47bd8d975a8a5d96fb1f8d95622e0d94a09fed93ed486d930c48dd9250454d8ff1e36d8cab05bd8c72485d8c306ffd88de8d3d88beba2d85097bed832e2ccd8267455d81f778cd81345e7d8001714d7e194d7d7e0b22dd7d81120d7b4e318d7a7f21bd793d060d78a3df7d77fec7bd756f1a6d75408c4
  | 6, 43 => 0xe21d38d5e1f00fbfe1e615c0e1d49bcbe1a8cb43e1a8b5d0e195abe7e195742ce18aabdae1721471e16598e4e164f719e15758dce13c58e5e13adab9e12bf628e123dacbe11d910ae0fe0487e0f25016e0dfec1ce08821eae087e22de06154acdfd0b776dfc81d7cdfb90498df930254df9301aedf8d7820df6c3104df5f5069df56b2f6df3f88abdf3a5626df31e8c4df20ceb4df0f724adef4a904dee0633cdeddbc76ded59f53ded27f9adec84027dec3fd5bdeb912a5deb22a41deaf36f9de9ae649de950d8dde3d101ade167681de075910dddb5fb3ddc753afdd8220e8dd7257f9dd6a3e2fdd522dcfdd32ab93dd16a8e6dd03c0c0dcf16254dcccf253
  | 6, 44 => 0xe7106737e707d935e70704dfe6fdcaffe6b3cc93e67a67c5e65553bee6527f1ce64094aee62ff6d8e62cb672e613b8afe60e2bd7e5fce525e5f909a1e5f3b30ee5ba8c6ae5ad0775e5a1c53ce5817194e566cea2e55b07dae5519088e54ede62e542f83be54104b0e53e8c46e53aec5ce5221eb2e5074554e5069580e4dccb30e4db98e8e4cca1b0e4c23d2be4af6b02e4ae5858e4a3cfcde4471a2ee42eaff2e4188bf1e3fad28ee3f8c59de3d8ce0ee39955eee38bfe7ce3837381e36ed320e35a9f5ae359a516e323f28de31e3267e31d7194e3128638e30db3cfe2da26ede2a4f05ee2a22ed1e289e45be287db7ce27d8d19e278ca0ee236a957e23255e6
  | 6, 45 => 0xebdedf2bebda0c0cebd50489ebb9b733ebb80b69eb9c23b9eb813c55eb6ba53deb6741f1eb49700beb3d43d1eb01a236eadb5e87ead85204ead5e889ead0f385eac4fabfea77d118ea72c6d3ea671f73ea5a547aea57d7edea5457abea3d56b9ea363b9dea2c2a3fea2bda59ea2a0ed1ea180f91ea0c25f7e9ed6124e9eb1c47e9e63c75e9d63afce9cebd20e9bc24cae99a86a9e97de38fe9718152e94ace08e9231bd4e90ab059e8fd41dfe8ce8d80e8c56f10e893559fe88fa259e86d7e7de86b5e54e85192bee82c1e27e805b994e802e826e7e5fb12e7cba210e7c612aae7c3310ee7772d12e76bb581e7351c48e72e3068e722d78fe718f33ae711460a
  | 6, 46 => 0xf236ffd9f1d855c2f1d564e6f1a55959f160a8bef15cb466f15cb3c6f0fd064df0f66ff4f0ef8a97f0e1a6f5f0d21214f0ca6eebf0c5b3ccf0aefc58f09dcfaef03f5ecbf03e84dbf03ca8b7f03a4ee8f01fab27f01f9a2cf0102c83efdb7cf5efb36636efa703a7ef8239f3ef7727a5ef6fa679ef44e89def20539cef1429c6ef08684feef64308eebc20afee5bb3a3ee3754acee297679ee17bbc7ee12c54dee015324edea867dedca9184eda9a9ebeda4f82aed69e017ed46e4cced29d796ed1c7ab3ecfed277ecf7f778ecf3b37fecd1cfd0ecc6a004ec9c2465ec9be7e2ec5cb949ec5b7ee6ec4582deec35fc6aec0852e1ebfda706ebf14246ebe74499
  | 6, 47 => 0xf7a6fb8ef7792fe8f76c64c0f7586071f7560a7bf723d830f6ec817cf6d4d010f6c9a102f6c275e4f6b5bc52f6a40659f6904af7f685e050f67db3f7f66f8025f66e7ba6f66818bbf665ed0af653654df63f4529f63bfaf0f6169105f5f38fd0f5f0060ff5ece40cf5dedc51f5d8855ef5cabd20f5bc9284f5a8799af582bca8f524d58ef51725eaf5013144f4f40d4ef4e4b90cf4dee7c4f4cd7418f4c55829f4c47380f4bea8a3f4aeaf45f471c12df46785d5f46252d8f451424ef44b0ee0f443fab7f43935cdf3f30fe6f39da252f378519af352c12df32248acf3171334f30c45e6f2cf24c4f2cdb882f28f3a98f27bb13bf2663becf23f7728f23abbb4
  | 6, 48 => 0xfc516273fc47648bfc42960afc2e4151fc202a27fc1db866fc02cecffbf0bd45fbe90d2dfbc3b6e6fbbe546efbb60fe4fbac61f5fb847482fb7bd62efb5f1dcffb537304fb3dc41ffb3b1451fb1a8c74fb176d58fb149793fafa525cfaf320d2fae848f5fae0e84dfadb9db8faca5bb6fac36dbdfab76debfaad2b10fa8b6915fa872d69fa869987fa7767bafa7265c2fa6799e8fa593483fa5536affa330065fa1e1faefa0fc3c4f9f61ecef98b3a71f97145d3f959d014f94c4774f9320c29f91e9a0cf9068e63f8f9fe73f8e255aaf8cd9a2bf8c975d6f8a362cbf8a1b960f8a07ed5f86f02c3f866464bf8657725f85db49af80be63bf7f7e425f7aac0bd
  | 6, 49 => 0xfff8ae24fff52d47fff239c3ffdc52d6ffd56e80ffaeeb31ffaa177affa41300ff83abfbff5eac8aff1de442ff0dbf06ff075044fefa5eb2fed41c4afed36ccffeccf154fecae813fec5ee5afeb509defeae66dcfea4e05efe6d3925fe69166cfe4e5997fe44561cfe42c9bdfe357a27fe3290dbfe0eabd9fdf9659afdf4a2a0fdeca311fdd6362bfdcf12edfdaf3c84fdaefc54fd9bb161fd93ab53fd88838dfd85aeebfd7bcaa7fd4ea929fd49f4c0fd3cff5cfceac4e6fcd8c478fcc34916fcafaef3fc813e75fc669276
  | 7, 0 => 0x4198680040900e90405c08203fca6ff03f5a31803ef618d03e8aec703e863b503e6f23c03e0152903dc30aa03bbfa0b03ad58cf03a7a7ad039d177a03887dd8037e8b040342ee7a0335143e031a841f0308f6d102fbbdeb02f4f09f02e42d5302d3625402c083da02bad7ce028e48480265ec620263fddc0263182d0249c9fd02463e47023f1f1e0229321f0223236102210919020343d901e7700301e1719001dfe0b301be316e01be086c01b7ed3901b5fa6001a1c892019f51af0176592a012d94cb0122554d012250d300fe21ef00eb434700d64fc300c507230075391e004e8f300048bc1c0046fbbf00252651001c45a100161144001528ba00053ce1
  | 7, 1 => 0x765d71d07656877074e4c280730cf00070b6e2706ffc3e206f13e1706dc1cba06d187dc06d133fa06b6b95906b4747606a471e5068b2e440674bcee066fd36d0666dc0c065df0bb065b88aa064b3271064a4999064820340635a2f60630021d0621d8240620bd3c061a03700612365d060e2d1e05f6b71805ee75d505e72f7305dba0bf05c97e6d05c6c8a205b8ad5a05b2eac505ab6a77057965cf0573298d056af0ba0567fa510560aa72055be94d055018060544cdf60532d2370515e09004fa3f1e04e7efcd04e6fbac04dab32c04d7638104d4175504d064d104c4cefa04b2361a04859936047e8d1504715e16046f3483046cf47e0442ee2804297839
  | 7, 2 => 0xa51d1c70a49c2db0a3a77c00a3643350a2e00560a28d6d90a2632930a200d4a0a0eeb570a0d5f9b0a01adfb09ebf6d809e0494209d0162a09ca1cde09c8d28f09c6aefc09bde8e109b635a209a2b5fc099e74ce09980d660993718c098f59c5098a34cd097e4be1097a53e0096ef7ea0968238609646595095b75b40958d0af093db6800938f85a0938c8cb0931d2630904fa14090422d808e20b8608cb9ce108c88bb708c0717608bd92c008b1646c088ec9d50883b66b0881444d087d4564084975360834fe7e082d6e13082b9e3d0828ba4708028ac807ff60ed07f8a01807e60fd707c0d3f507a4425a07a1618d07983db60787b78907852a5a076efd8f
  | 7, 3 => 0xcd3e9650cbb9b490cb2e1170c9fb0660c97b9680c9328990c8fcf4b0c7aa9730c7515ce0c6a64f80c5be1980c4d96010c49b2350c4487e70c405c2c0c3025590c2d8cbf0c2d1daa0c294f510c208e310c1f09b30c1de1fe0c1b94cd0c11c00d0be15d200bd38b9f0bd00f4f0bc672780bb355150bae5b370ba7276e0b9490420b8bbf6b0b8161930b64c0700b5d6d290b56d81a0b54099e0b2d9dd90b236e970b2284d00b1fc7dc0b1e92010b0f9f020b05ba070af1588d0ae4e73e0ad676db0ad3d62e0accf95f0acc9fe20ac1b4c00aa654e00aa3b9040aa2c7e60aa0e59a0a9fa8ca0a9cd3050a75aa570a6e571a0a5db90d0a5d5e0c0a5b29360a55a747
  | 7, 4 => 0xff3adc60feca8e60feae0190fcf05c80fb89c5c0fb1b08b0fb172a50f9f8c4e0f98b1a20f92312b0f8f22d10f8917fe0f856abc0f6b202d0f66eb650f549abe0f52f7e70f4d50c40f2e5edc0f26a12a0f250b2c0f0cec6a0f0bff150ef660410ef2837c0ee9a55c0ee047db0ed51c0e0ecd7e060e68f5ce0e61175a0e5b61820e5a0b6a0e499dbe0e4468b30e41de8b0e418ed50e412b550e3fd9250e26dbd90e24bfb60e18bd490e1170b10e0b84730e0866650dfa82c30de050250dda1f680db9ad4e0daeef0b0d9ab7730d8893c70d74f9e50d6af6490d6a41550d31a8270d20e65f0d1b61d20d1a20270d16ec7b0d0b66250cfdf2310cf1ef4c0cea8040
  | 7, 5 => 0x13a2f46d139e8f96138eec7e1383ce791345c7c51332ca01132e966a131968a613181fe3130ac35712ed65f812e4a74a12d6319e12c11e2012c0af0e1288b04612822216125667471255565b1238304e1231c29f122fef11122bc8a91229b727120cca6011e861ff11cd590511c9fc5911c1c92211b28c38119a2057119629ee1194d57e1174330311740ca11171a5561168de381155a2291149f2221147ead511360b0f11319c93112ec5f510f945ef10f5763010f31c5810d0ce6c10c9a57610b8053910ab151e108d2ef0108cbea21088f6f01088774010873aff107e292e10754224106602d21056c74b104dd56b10272271101cf31010149ca40ffd599a
  | 7, 6 => 0x165fb78c1656f99b1635ced6161b607615e4bcb815d8c2a615d54ee815ca4a8115c5698315b8d2ee15a80145159e41e5159c89ed159b56a6159b4cde159830d815898477158342ca15653d6815601312155e21261558c77b15554fd015522f70154ef378154a768515303b88152bb1b21528a080151d51991515e2611512820214fbc5e114ea24fa14e96c3f14e6f9fa14bb851d14bb663f14b7c4bd14b7034414b1f1cb14b04b7d14a0c9e6147be17a146dd678146907d9145be6f1144ddb3d144090761425a526141f8fdd141b5496141a1ed01410a821140c94de1405c61e13fda56313f3fba013ec0a3313bbab4f13b4922613b478a213a6654e13a42ead
  | 7, 7 => 0x191afe7b18f4153718e90b6918e348b818bc18ae18baa0991896abef18917f9418844dc21882c7a1186b8f5c1862e930185ae160185533e9184b91ca18287b19182077a4181928c217ec8ed517e67a9117e17fa417e0543f17dd0a3d17d95ab617d900ce17be0f8e17bc20f017aaac9617a8c3c31797853417919cb61783d36c1783a81817744cf817744b84176a6ff91769b970176707ad1752ed581747ce401746a36f17340f391714a0de170f83a91701e0761700050816fc749216f8c3a616f4db1e16f1fadc16ed244d16e850db16df301f16ddbd6216d6e2c016c4ecbb16b5a5a316b0e23816a13f0116a0d74d169ad4dc168f6a32168319a41682538b
  | 7, 8 => 0x1bb087d11ba9074c1ba767941ba123781b96e8611b8f4bc21b7dd38d1b77905d1b67bfdb1b3690451b34b95f1b2f1de41b23c71b1b1cf7251b1b19511b18156c1b13bb7c1b0f238c1b0cee2b1afec0c71afbbe891af7262a1ae554351adb9ef91ad9a6361ac426e21ac05fd31a939d131a8db47d1a7cb64b1a76b50e1a67ed6b1a28899f1a20e8d41a1fdaad1a166d4c1a0fa1861a01f53119fe9d1519f316bf19f1274919ed676819e4b47719dee4d419dd7b8f19d3606619c9f44019bce44c19ba77fe19b45c2419b15e6819ac175119ab267e19988184198257a319729319196926bf1968ee0f19570811194d07b41938a66f1935b498193431bd191c8807
  | 7, 9 => 0x1e82e74f1e78b44e1e6e6ef41e6a4c491e56cbc31e32e5dc1e2098c81e1b2e8b1e194d2d1e0e7fe91e0058df1df5c4f81df24ae61dec902c1de210981dca328c1dc7c5df1dc0ed751dba01c91db36f6a1db2b35f1daf8ff81da5f56b1da432d71da3b7e81d89ca2b1d7fe65b1d7550671d57bc371d51cc141d2535041d157a921d0c61251d0b60b01d0a11ed1cf266f11cd264771cce18811cc7db6b1cbc6c011ca711891ca1fc5c1c9476741c92106b1c91f0b51c8b4a7a1c7573231c6ef0421c66a8791c5ed9b81c44150a1c3b56db1c1695531c166f5f1c1160c61c0377111c02e4e51bfdbca71bf4b44a1be4486a1bdc203c1bdb1f341bb8628c1bb5a148
  | 7, 10 => 0x2118d8ca210940e421090dae2102b3f420fb4f1320f9197320f24efe20d3d93220d2eb0020cb0c8a20bd10b420b6d82820a37ff7208cb324206d00e32059c65c204cfb9c2044384a202df90d202b40b22029837b20228847201a159c2019369320104199200de1a42009c0211ff9eb721ff8840e1ff874121ff2421e1fe9eea11fe66bcc1fe560a91fd910571fcef5c61fc1b3651fbde7471fb075331facd7a31faaba601fa9b9161f90ec081f86d7241f7fc9261f7cb4601f6296a31f5b9cc21f45831e1f3a7b921f2dbe9e1edb695f1eceb30c1ec8cee61ec8b1a91ebc9cbe1ebc945e1eb906901eb85a291eb1f0a11eb180c41ea89fbe1e9a33da1e85d81f
  | 7, 11 => 0x2461748c24308e45242de5f5242a74e024097eca23e95a4623e731a523e5f4a623e1233a23d67e5123c83e5b23b62f2b23b0b50723aa133923a558352389cf18237b121b2371f15e2363757d235f17a22353505a2352cdb523406234233bab092316820a230cdfeb22f2b39022eebb1f22d3851b22bcaa7c22b12ef022b0f35f22ae1ac822a36d14229aa8d7228411fc22804cc522670883225227cd224a07432232fccd222b0791222ad20a22272e9b221bd38f2205b90521f40ce021da66e821d2836121c1edf721c0438521b04d1021accc34219e81df2185dc37216e73c521677a5121637dac2162255d214d3e852148853b2146d9af212ff16521293440
  | 7, 12 => 0x26c7434a26c65b7f26c0df4526bb68d426a3f89e269d048526941af3269314442676ef6926716826266a556d265c55042652e821265099e3263763962633160c262615ab26144d362613f6fd2609b8e825eb7b9e25cd4ba525c92d8825c7bf3b25c5d19325c57df725bd0caa25bbaabe25b7586925b62fb225a5e23b259918d025836aef257f2e5f2579079a2567284e2563fe1925613c152554eb34254fb4e5254384522538032f25029ba324fe889724fc8f4624f3c6a024f1d90e24efddb624ee01af24e7ddb024d5ba0324c4e68124c4e5db24c4815c24bff09524be376824be32ee24b28a9424aeb58924a4de90249f1d5e2485e17f248544a5246a0b8a
  | 7, 13 => 0x292cb8d4290449ee28f8263928f2496d28e8dcd028e07b2128e073bf28ddc17728d0b9a828c3a7c328adde4d28a5bcb428a4ec5d289b7f9328992b9b2898a3ce28988d05289037b82885da4d287aa5c1287085772841347c283877c8282e0aca282a97ad28260cdb28208b3e281da14c2819f8f828196a032807443f28057ef227fcb85b27fcaa7f27df11be27de3d8227d9dfbe27d6d48b27c003a927bf8f0327bcf2f727bc39d027b96f1f27b0b5e327a4e3042794709c27927fa22787b39d27872db927685faa274f1d02274390fb273eed21273cfc3b2736b76c2727f69a2726dd47271715f22716b42b2700e36326f3a08026e2372a26d06c1026c74c06
  | 7, 14 => 0x2c05dd8b2bf8c3742bd49bf52bc312f32baf11492b9ddd502b8e1d652b850e9d2b7ac2912b6d142c2b6692a32b5ffa1d2b55b7142b5379482b351a482b32ee6b2b32a9b92b2a190d2b20bb712b0e49bd2b08aee72aff1c0f2afbe5a92ae868082ae781b92ae3339f2ada82fe2ad2ef212ad2a9b42ac5b9242abf74ef2ab9c2332aa5143e2a9043e72a78f7942a71ab6e2a5f79ad2a5a95a02a3e8d3b2a335b0a2a20277c2a0b41e22a029de029ff611f29fa197129ebfa5729e3925729d6ffde29cbec742996c6162990012d298caa252989f1ec2987bad9297def7f297cc0d4297400f8296a6fd9296764912961a883295f0df3293c0fd5293af7802939f83f
  | 7, 15 => 0x2ede5a1a2ed7b56f2ed3b8f22ea3657f2e90eb9c2e65c3952e5182e12e46958b2e41a82b2e400bc22e2cb24b2e28a2bd2e1d68462e1add622e19b6e22e149e7b2e11824d2e0948b22e08e5322dffefc02dd5e4112dd0a03b2dcf806a2db401b12db1ebec2d96a3282d9502332d7241802d6c49872d51abe22d1a98902d1928f62d189d522d0b08af2d090e102d06d5182cf7f6d72ceb62442ce31baf2ce31b062ce03db22cc6b4a22cbfac402ca9ab712ca651be2ca5acfa2c9d909e2c9c92ba2c9c3fd02c8c60822c8637172c60eef42c57d50b2c56f4bc2c48fa9b2c45ae5c2c42fb542c321ed52c316a892c23b5592c13df762c1192af2c09d35c2c081609
  | 7, 16 => 0x315de3cb315dcac231556914314f8557313f7459313a96b531395f33313507a63123b95531239921310fc9ef3107d3ae30fab30230f1220030ec4ec230eb9b6030dd2abe30da716d30d59b5730d3ff1530c9794130c2219f30bf5dbd30b123c5309f1aa6309c69a1308ead5a308a37e0307c57413074800e3067305c306461c7305bb5123044b910303247ff302f8f9930228a363002e9fc2ff39f242ff270ac2ff00c9c2fcef3112fbb67a32fb12bd72faa7f832fa75c792fa0d4092f9ebf2b2f9ebac62f89bd162f7e3c242f775b232f706f862f6289282f6254932f606b7f2f3d7c162f33f4072f33dfb02f25c6de2f244e602efd426c2ef590472ee5f83b
  | 7, 17 => 0x34ae4d7b349dd8a534986d8f3483201c347b91993465f32b3457b942343e0ef5343600b6341c5d503403b3df33f8b6f933e6e1d133e30e7333df8f9e33df7b7b33c0d8fd33b8069c33b2c29e33addc9633ac4949338c9ad23383652c33725b2e337098c0337026a6336938d93365089d335981403349c52233102a5c33036e713302747932dfb21b32dd0b8732d4864e32c2068732ac8e8132a28f8832887c6f327e41183275179032681bf43240f915323532a7321767923209779032003b4231f43da131f3ad7631eb022d31ea7dc031e82b6831e18fb631e18a5731d4843d31ca880231c32ec331c1895d31bdaf9d31b30d7c318e383a318d6313318982ff
  | 7, 18 => 0x37655348374701c63745c923373804bf373604ce373557a13729f27337223166371aa73536fd2d3d36f1a5a336d73d8636c90161369e9c9d36817d76367a385236727dff366d394b3668da8b366587a2365e186a3655c5133654ef19362f5cf53627adec362670f83622fc1e361a740f360686e435e7bfcb35db239335d968a535ccf2f835c06a3035bd33ca35ac22d835ab7128359ae37e35907712358f6ee535895b04358938ee3587074535835b813574f6883571ce6c356c33153564cd08353ffe8935389f97353104a73509393735075c92350555963503913f3502d30834ea9d8534e1759d34d1c21a34c7ce2534c730bd34bd92e334b3dda734aeaf24
  | 7, 19 => 0x3afc922d3aefec363adbcc2e3ada7dae3aca73853ac456db3ac40a993ac378663aa1aa6a3a9deb413a9cdd1a3a936fb93a8e31643a8927f03a724be13a70192c3a6372fa3a46f6ad3a38a9443a1fbb533a1a34213a12eddc39faa42b39d4ef2839bb472c39a76b85399560453977cb6c39737e13395f96ae395514e439423ba63912ba403902f64c38f9f1d038f267cf38ecf68838e99df938deb66738cc097538c12eb93897499a3893beba3889bf72385f36ed385e3e0238495668381d549c3811164c380acf453805db1037ffa65537f131a537ea07f737c82cde37c08b4037aba67c3799ffed378a8f7f37808de037745536376d9978376af992376a4f69
  | 7, 20 => 0x3d4d12c53d4499333d3e0b653d3756503d35d18c3d1bf2473d1a68bb3d0ae1263d084ce73cf58d303ce6363d3cc98e253cc314d03cc1d84a3cb7623b3caff5e43ca51e343ca2ddd73ca233863c972de83c95d25e3c88b1543c7eb0e93c7923253c7780fa3c7753ed3c771e663c6977bf3c5fea2a3c5cd0913c33c6be3c2865463c2693953c23d5023c1fe1e43c08061b3c05e1c63c0310b83c00c27a3bfcc4b43bf45a113bed95723bd5ea863bd23dc43bcc4b8e3bc01a9d3bbb8b303ba453603b9517d93b850ae23b7bc3343b7841ae3b6671ed3b62a3043b5254473b508d603b458d6a3b3393863b22fa393b1fa0fa3b1437703b12909f3b0ed6ec3b02a7df
  | 7, 21 => 0x40587af6403aa2ec400fa244400633023ff13d583fc6f07c3fb1638c3fa021c53f9fabee3f96f1e83f79ae0a3f6ffd453f68c2f93f633f803f446e3d3f2cfb023f25e83c3f24298f3f1be5e23f1911403f0d3cfb3efae0763ef2c9303ee60e733edce16b3eca17bc3eadf8b13e964f9a3e8b9a093e6f2ab73e6756903e55a8f33e4cdb073e41d5433e4085f23e40604f3e2a98cc3e294fff3e256bce3e24e9a83e2424c43e20ae0e3e1b912a3e1a70753e19f81b3e1439d73e0301fa3de6cc3b3dd635723dd1787d3dcf396f3dccbcab3dc8296e3dba04c33da834923da22b0c3d9dd74c3d927cff3d90978b3d7b3eea3d74d0bc3d71fd593d6b71c53d65748f
  | 7, 22 => 0x4389e25843827cda437f917b436bb9d5436200e34357527d43546aa6435368dd435323c543512912434d0023433fa33f433a2c4e430c645b42fc4e1d42f642c242d567a842ba78a342b870d042a809fe429d04e1429bb670429b8adb427defab426dd9344269b6894266f78e423f8f0e422b9d8a41fc6be041eec1fc41e1932041e0677f41d3439141cc3feb41acf3d24197cdb1419260b7418cd1c3418bb65441897812417ae7e74177f911417604ab4163e5fd41588a444133cc2041163ed4410e938c40fdf0b840fd5c8940fbfef940d524be40c8ed4440ba3bb340ba08db40b7d67f40b4e71b409f8ab44098909f408d53e24082b19b40811af04074dd63
  | 7, 23 => 0x45f4fb8345f4e1a745e42abb45e2709645e12de845d3dec045d1eda145c5649b45c3f60045bfadc545bd00e645bcf4fc45b5059c45b2ffb845af514245a4de7d459d1a4f458c1b08458bc1a64584c687457ce1024566e49145661be64559b20f4541e848452bb7f645256a4c450d58f64508ab2444fdb02144efaef644e3171544e1097444d8eb5a44c1894744b7979344b0b53e44af6d2d44aae862448b58424488eff6447f5f9c4477af8f446609b64461c4064458557d445383ff443331984421a80f441fad5c43ff470e43f9671443f8662a43ebd26343e9f3ef43ce667f43cb05f943c11da543bdd24743bb3ff143b3b5f043a70ae543a00a7f439e382e
  | 7, 24 => 0x4869a69c4860e5784860daab485d290d4852601f483c27d6483be7674833548e4831b49d482540274824de764816b576480f820f4804f0f947ff598647ef597b47e55ee647e123e047cd22e347cd1e6947ca1e8847c4645c47c0936847b9f59247a7bf1847989971479295b94791b84d478cd288478a6e5d4784acd4477294e647674ef1475a397f473de1b2473bc88d47308869472f49f7472615a14721384b4706a6fe46fed15a46f3f1d646f2768246da15bd46d9577146cfadf846c89d4046bf151146bb5a5d46b0993046938be5468899224675d4cc4673928f466217a9465969df4646e00c463f6b22463a0f17463514bc462698db461458fa4607c98e
  | 7, 25 => 0x4b0d46544afcfe734afc9a304afc37d54ae809a44ae0c4aa4ac781234aac3dc34a97a0934a8eb9b74a8e4a264a7fa04d4a7e3c954a7c52f94a79fc1c4a7819a44a7759544a690cf74a5c2baf4a5567234a553b434a547c6b4a4cd7ba4a4801a34a1b18154a0bddcc4a07ce474a04bd464a00efde4a00c1e24a00677649f0e48f49e742d549c53bd349b6faac49b3dc7649b03c2b49a0cb71499f41ff499eb9bb4993a651498aeb904948608649450863492a2f2d492238204920c157491466ee49134c5c4909972048fdf2d748eaf00048c4501b48be36e948b86baf48ae4b2648a82d9c48a0c9da489e7dbe488e0acc4884aee5488041ea487fcac6486b9cc5
  | 7, 26 => 0x4d5e53024d5415874d40c8184d2885244d1d11484d194e6b4d121f5c4d10dd8a4d0e53624d054ea84d0123ee4cfebf194cfe8a6f4ce82d564cd3f7294cd2cb034cba213e4cacc4fc4caae5154ca9aba14ca53e9f4ca1ce3a4ca0b7c64c980e0e4c9039a14c8d80f44c8b8f134c87661d4c7de44c4c7d50514c7ac6294c74d9df4c6a27804c5f6f204c50a0f34c4e1fe44c3752cc4c36b62c4c1f8ee84c19d8654c1937c34c1021324c0960474bfa84144bd324b54bb6a0f34ba328f34b9c124d4b9779ef4b8b4c2a4b89913c4b7b89d44b6d7f204b6ac4ff4b65972d4b5cc0de4b5a26174b550f714b4480574b4269114b36c4a04b11f7f04b11a0814b0f0b5f
  | 7, 27 => 0x50744dd95073a025506f7319506c44ca506b450250628ac05047ce89503e59fb503e3f225013ea85500eb8f0500d7a3150039fe04ffb3acc4fcde3704fc4320d4fbcef414fb750c94f9cca964f961a4d4f88446d4f87c10a4f85907a4f84e4414f78e5b44f67ad934f6674a34f63f1b24f47ef4c4f3530d54f351b964f26c42a4f2308104f1c75a54f0fbf454f0a1a614f0819274f028d144efd8ae84efa29254ee29ddf4ee201a54edbdb8e4ebdb7684eb9b44b4eafe4014eae38174eabf50f4e9f63764e83672f4e78d8a94e6859064e5a8cf94e3c11704e31041e4e2ff7f04e07ed664df9f4364def43ed4dae62e54da559464d96b5c94d7df7ce4d7c1ea0
  | 7, 28 => 0x533d603a5337e083532862f0531612ed530dd69552fe543752fd75f752f219fd52bf5a8352bb09bd52b46d8b52b2351452afc25752a4c564529cb63652996d67528577355270ec6c526f455b52678ad252652dd5525e8cc45253066e525043505245faf552368d01522087b8521c23165219a0565208b2f2520551e45200f47051fb152a51e1ba9751db4f1a51d54e5151d26b8151d00a7b51cea8ce51c7f51f51c0c51e51bcb61751bb968e51b439c451af8c1e51ac9de251a9499351a94434519e4745516bb3c751646639515565325148472e513f899f511f59065104401150f73d0950c9b01150c3810c50b642c350af841c50a37433508bf31550816807
  | 7, 29 => 0x5625d247562189645618d38c55f85bb855f8209255f7ea8955eaa36555e7a0d655e3586255d9162255cb70c055ca845455af346c559fef4b5593c9de5593c310558258035580b5de55784b9c557784d65573349455676c7a555e780a555728c2555007d8554eef9755440dc255407794553eb09b5521e2e5550f9dbf55073dee550243ad54f4926e54da7ecf54bb116254920a80548e179a548cc5b5547d8254546eb67454617bf954566bc65431b23f540efd8e540b553a53fb9f0553f8e5f453dc75bd53d8dd9253d44d5b53c3f8a453bbb74d53afc2f0539e25065396906b53857156537faa33537f76e6535d66b75359b3fb535619125349bfd953407944
  | 7, 30 => 0x5a046b2659f01b3a59e37c0159e1eeea59ddc3c659d8d2e559d41e1659d2e09259c25e0859ba999659af6fa559adaf2659a59285599470e75982dca9597460c8595bb8d459166efa58fc5c9c58f9f4ac58c2ef5958b5a95e5893c352588e546458814a3c58612ef1583d6cc1581b2db9581720255813abce580cf40058085d4657f655b757c4634857b5072c5789e6f7574a3c0757359e815720bd4157106ce85702d8b1570229de56fb2fd856f51c3656f3747f56f2aec856f2a76956f24f0c56cabbf056ca673256c6676b56b5ec8a56ac910056abf8c1569e151f5697767c56810ba156713ef9565e118d56590b95563a363756381351562ecd41562d417f
  | 7, 31 => 0x5d017f515cf0a9455cdea0065cd6f2565cb8336e5cb2738c5c8704475c8048ac5c7c04cf5c77afc15c6a97b45c5ee7c55c46243c5c41f5375c3f0dca5c2c90b25c22dec55bef74535beb8edf5be877965be7e2d45be23d125bdb091e5bd1ec345bbe88115bbd4f985ba845b75ba15e5c5b9da4635b9966485b8b47325b6d297d5b6661675b60eb4b5b5840ee5b44484e5b3254e55b26719a5b1760205b10def85aef23a75aedf30a5aed0b785adffc4a5ad007115acd5e125ac4d79c5ac44c0a5ab5abb15aacd4df5a9cf1fb5a910ab55a799ce85a757c235a7232805a6dbf9a5a69bac65a656b815a5f46385a5e18b75a55be6c5a4d1c115a2f88335a060355
  | 7, 32 => 0x5ffaf4ac5ff7d54a5ff166b85fefbc7d5fef18d95fecffb25fe54eea5fe1aeb85fcd3a315fc4a3aa5faaa4325fa2262d5f9ac98d5f97ec735f79b28e5f66e6445f6310e05f51c0685f4c913f5f3975ba5f16df6a5f13a1b05f0fe0325f0d19ab5f00935f5ef7581a5ef22cfa5eec2d245ee0e9d25ed5eecf5ed1d7c75ec5c5885ec362915ebaaa545eb355125eb20b5c5eac57ef5ea7c8325ea5e8815e8606e95e7af2565e74b1945e6894465e6428505e5e18185e5337df5e4644e35e3596265e2e8c975e2b0c335e2767d55e1f89135e0c87405e0ae56f5e0044cb5da3ca9a5d995c535d5abb885d5851685d44ea225d3a3f915d1815015d08d8905d068fe3
  | 7, 33 => 0x633373b2632afeaa62eca59c62ddcc1362d8cb5d62c1062162be7bf962b7af9162b2a5c462adb27b629c2a95628562b1627d29de627b547b62796e4d626faee762626a1b625ced936250e3d462407623623be67d623567bb622d0e0962284e6d6205d88361f7222a61e99ca561e6dec361db876d61d9161e61d2dd3a61d21e8961d1bb0961bfce0461bd9d9461b0ce8d61a59074618bb55361799085616dfee361597ca760e5b79460d6c19560d3573560c081b760acc2c760abf186609ba7106098323b608f0109608a602b6088d7de6076eb3a6061a65e605c2bfe604a6b78603fd012603482b5602ebcf1602cf47e602bde88601d50b96013f4555ffed789
  | 7, 34 => 0x667cc29c6678e4496661719b6658320f6653a3d96650e12d664bccff6640f86d663c2b09662cd32f6625159d661498e765f8eb4765f1537665e93dc065dd7ad365c078d865b9390e65ab636365819eda6564da55656433ed655e401c655258d6654642e46539ae466536ca446526b9a265152ad3650c7800650953ae650131ff64f1b51d64ef0a7e64c8578464bb1a6864b7656c64a33d0b64943412648839d56472a5f86455bf08644d15206438425e6432fa246431eee86430b85d6400a6d963ff7f4763fae43d63f0400763d8096f63d1e19963d0bb3c63b815fd63b72ebb63b38c4063ae5c0963a5592a63843d7a6376351f63629167633cbe4b63361810
  | 7, 35 => 0x69658b746954d60169415288693e0e7b69368570692befcd68ff83c268f9e87068f8c50e68ef514668e6746468e0d73468e057d568ddca6368d267d368c3f13e68badc8d68a242946885ccd068832f49687c5bf3687be29a685feaee684bfce06844298068377a746821e50d6821124f680e2c4468006be767f8c41b67ec985367e36ec267d0bec567c3a34567bd3c87679b211f679840776785dc5d677efbbb67796d5c6776708767729a9d676ecbc2676e54196759722a67528e056742a7d3673d318c6722c0136722ad0067059b8f670425a966ffa71c66e4cb6d66e46e6666db6c5466c18c7966b38d5f66aa643a66a96d1566a930f5668c78806684cbfb
  | 7, 36 => 0x6c0ecbaf6c0e3a246bf616126bef3e716bee9c076be0f1a06bce1fe76bcc8d236bcc88a96bbb6dc86bb6c94b6bb38dc86bad69396ba8875c6ba849296ba70ca76b9d21576b6ae2d06b58ac7e6b5844706b5255246b504f2a6b43f2756b3804a96b373abd6b30de756afb3f026af2f3f26aefe1a56ad97ffd6ad963c86ac4e77d6ac0491a6abc9c646abb4c916ab26c446aa9d6126aa568566a9ddd186a981a826a85f1cb6a73cc846a6c21046a5c9cf76a3bf1df6a3a5f1d6a30c6d46a1cb47d6a1c36486a01125f69f54bfa69e1dad669da458569cae70769bc6b2669aefcb269acb9506991695b69904ec9698f8f776986998d6984f93d697e6e456976ee06
  | 7, 37 => 0x6f1f7e7a6f0e63416efc04706ef5db166edf7c9c6edb83966eca46f16ebc325e6eb17b956eacfb596eac48236eab821e6ea95dc96e9fd2286e9604b16e949cb06e7696f56e73d1506e6dbd796e6877376e6656486e30a92b6e2ca2d66e22d0096e09f0ed6e0026636df243d66de044176dd1c0936dcfa7436dc7a70a6dbdca856da035b16da00fec6d96b3616d939a626d7ed28c6d72199c6d6d66066d652fc36d5d78b66d567dbe6d1b550a6d07229a6cfc8ce26cfba4ef6cfa59176cee2f236ce729ed6cdf4af96cd1684b6cb4bf456cb455396c9bff746c98362e6c9372ab6c7a8fc96c6b07056c649cd26c4a4ff06c450a2e6c4280066c2278c76c16b449
  | 7, 38 => 0x71afb552719cba75718b260871846ff4717d774a715adeae7158878a7148469c713d5d897124adf07114f9d6711403f8711113e270f3945670e8ab9670e8476f70e3dc6970db175f70d5ec6770d1106770cd5ae470cbec1270a090c0709ec8f47096dd27709397e47084376f707dcbb870767187707653cd70504f30704d1a92704a659070425f2e7039788770322b6770317b0c7025a4ba700e5ff36ffe95486fef05cc6fe50f516fd9346f6fd024f66fc727d96fc2e2136fb2fb396fb0589f6fa45a446fa3a98d6f8e883d6f88fb7c6f7c68896f6efb416f6d0f5f6f658ee36f5f00036f5a44346f508a4a6f43ea976f36b6b86f339aa06f2f67706f2d2a5a
  | 7, 39 => 0x7501e8ff74e99e5174e4177e74df0af474dd2a1a74c6a80d74abd54f74a266aa74730a65745ecf47743670517434af20743129e8741e08517412504373f750a373e300a173dd654a73ba132f73b7125c73b1119373a5a2cc739d6ef273944620737f9b22737229507365dee37357c9947350c393734c9f767323852372c6c33e72bc21e472b04c0372ab5f4f72a64171729b2e077293407a727f3775727d876d72796bc37278be20725cc5e4724bbfda72472a7e723fb1a17233e9a8722f6230722c2d66722646a1721ac04b7206812871fe46de71ece1b871ebea7c71ebaa3c71e530e771cfa26f71cee00e71cdbe4171c5b78b71c573ca71c45d7b71bccea5
  | 7, 40 => 0x7881ab04787c9cac78684e627860e639785ddb127858a2f17844828078405475782d52757828bfc77806e96477f91bf477f42eca77dfd53c77dbdffd77cbd18277c666a777a8faba77932af9775c2141773bddea773a9c7c7732d96e77300fd3772ed445770282c07701fdfe76fe0e0e76eb3c5676e3013076d220ec76d0c1e376d0023276bbf7e376af784d76a6eed2769d4e14769725a07692210f76883f0f768093ed767fd4e97670aa4e765f42f576539f5e763de20a761777c47607a4ff760329bf76010ff075f83f6675e8794b75dd0ce375a337077594ba6975923e317581b5ae7567a928755e1631754cffbc75486fbb7543fc46753745407529db25
  | 7, 41 => 0x7bab75987ba9f9b77b8d3a337b8acdea7b81fc207b5f89e47b594b057b4d097e7b43b31d7b3657e27b0e68b37b0c022b7b0511687afac6a87af2c92d7ae6f2db7acf64987ac3e1087a9f4f147a9eb29b7a98c0657a9517ef7a8b32977a8430347a5ac6337a5120837a4f29e87a45e6c37a451b037a445ca97a3e9a0d7a32935a7a2269da7a0b25627a05332c79ef6f1079dbcfc679d94eb879d5350479cf9fd279b7244079a9a8c7799f598b799c7100797b37ee7976ef16796200be795be1d7795af538795752d27953bfa77941415e790aca6e78fb876978f793c278ebe05e78e4f5a278e0003d78de9bf378d8d13c78c1748478ba6f2e789e7b0c78823c8a
  | 7, 42 => 0x7edf668a7ec3ca7d7ec288457eb20dc27ea096327e9e811e7e9642097e78e3fe7e6da25e7e4c27237e40e9437e2be22d7e1e14b17e151cff7de629e77de5e2f37de312e47dd7bdf57dc7732a7db0481d7daf3cfa7dae6fd47d80e75c7d752d6f7d6b8e997d64f10a7d5c7c287d4b51c07d4a419d7d460e067d3d964e7d22d1117d1bdad47d15cdf37d0c8cbb7cf70da37cf2d06a7ce0aeae7cbd2ffa7cb55eb97ca027e27c9fbb307c9f7e7c7c9496fd7c8a058f7c85f1297c7fc2207c7103737c63806a7c5995ac7c4d21757c42909f7c3f68397c3ca1177c3a52057c2e85b57c25581e7c1ebfe47c0994bd7bd9c1ce7bd8a2127bd6da417bb031737bac4d1a
  | 7, 43 => 0x81b1568281a81cec81a42ab4819c32b2819b4b0881975c2381957b35818058088176b02c8170c2f181704eb8816d22cc816b965f81573a6981536f308147aab0813535bb8130b740812accb38128f3f381274c7f80ed908980e6ef0a80e3c6c680de33ee80d4802180d3e75480c5100980c3248980b185228092bff08077f719806b7528806b256f805199b480458e7c8032d812803070bd8019a7027ff4ae5b7feeb8e87fd996ed7fc8d0e97fafa8747f8349fe7f7cb5047f7b0f9e7f6c93bd7f5b88137f4a638f7f491f307f34c9357f349f217f2d59fd7f2ae24b7f295a5c7f2619507f1dbf9e7f1a8fd67f197a457ef1afe17eee8de77eeda02d7eed3701
  | 7, 44 => 0x84d2c17584d10d8b84cdc56e84cc738384c8f40284c6893584b77d6d84b1beab84ac2d0784a52c19848eec4d84767262846af6e8845b963e8453f5e7842e27318426bf8c8423f9e7841e33b9841cbaf984135e9584013fe783facee083f73f8a83f5e88483cbd3c083c860b683c29e1a83ba198483b7f9e483b31a7d83a30dea8394a9d4837fcfda8369a8098366508483659e1d83490ab0833c7e94832f4a7a832b60bc8321cbd68319f112831991368315c732830322458302b3d68301ca0482ff721582f798d582e9a6c382e87a7982af94f8828ec2d2828ac9e382880f3f8287b4c8824ebd76823d0f538236f38f820ee7898200dc4781f4278f81c8c2f4
  | 7, 45 => 0x8840b5e5882f600c8828e6b78820d241881c9deb880b8fbe88075c2787f2185f8785021187693cd587617603875b92a9874f8de9874a584a873c288b8738119c87299de487276c6e8726336287156b288711bea48704eb6986e6c53d86d28a6386a48463869610ab86940500868614fe867126f28669e687865fd91e86519f6a864f2f86864345b3863b50bd861a8582861a5c8186148b2b860c2be685f6bca685d0d02a85cf5b4385c0a52485a7cc8385a4cbd185a4c75785a3bc0f859b3d0a8594be7585940efa857f37778577d8858577507085757351856ed4778562cae2856000bc854695808521cc8f85203f7885061c8184ffe82e84fccbd184f31695
  | 7, 46 => 0x8af426338ae8a9a98ae474e18ae435ad8addff2e8ad99f648ac38a088ac1d3288abc62618ab57de38aadc17d8aac4b6c8aaa1a038aa94f158aa2abe88a9de2f18a8988918a7a9db88a7a927c8a70f6958a3e03258a34afee8a2c50418a2456d48a22a43e8a1fe8d98a0dc62f89f6175689dea0d689dd480289dcda8889cf4ea789c278da89bf680789bdadc08998ffc9898c341e8983c0068973e6b489673af389613a2a8952d7948951f32e894e9e1a894028f5893198eb89267cac891ffe99891c294589148cd388ddb23a88d4431e88c8f86088c731c488c3bb4f88b703e688b10142888ea1c6888486d18869664f8868402388620e10885bec338856635b
  | 7, 47 => 0x8e83ec3b8e7772d88e6b60fe8e5c568d8e4fc69d8e3270a98e3031148e29d7d78e032ec18dff31bb8dbb6ede8dbb3f4f8da850658da7fdf48d9ebf6c8d9ceb668d96fa418d9225708d8425078d7aed198d792ab98d7869e68d768f3e8d3e1d918d14c32c8cf434858cefa32f8ce4dcad8ce0caf98cdd34a38cd297818ccad26d8c9329c78c86d8e18c839dfd8c82d77a8c7cbb378c5fd6378c47312b8c4249a68c2f1b5c8c1874e98c183e0e8c0b847c8c095adc8bf682a68bd8ba188bd6858c8bc443d08bb2b8e58ba351498b6e36028b6a2f168b69ff958b607f798b55b5f88b414eb68b3b80918b34a47b8b2f2b7f8b2d69678b226ac38b1d15ca8af89852
  | 7, 48 => 0x91290a2b9121273f9119575791109a51910d719d910a122a90f4200990dec3a290dbaaa290cd7a0790ccfe8890a93b2e908d554b9069bdfe9067046c9063d3a49061903f904edb329048e8fc90408598903926a69018090d9012743290116024900f2a10900e35ef900c5b47900a190b8ff96af68ff47e2c8fe691558fbfa2c28facd3798faa2cc78fa7ff0b8fa4fb548f9f97a78f8b65ae8f7bf8f38f7b5de48f667a3a8f658bee8f5565b78f533e868f4ddcde8f4be6f88f24eb978f215ec08f1ce45f8f0950aa8f088a868efb547d8ee86bba8ed6728c8ed4acb68ec451bd8ec351418eba4fa58eb88dab8eb6e2ca8ead3fb68e902fad8e8ec48a8e8d21e1
  | 7, 49 => 0x94f0f1fb94ed9e6294ea215094dbd1b494c9a2dc94c496b294ad7817949a11839492ddb2947cc7b2946f5c0e9466b5f394603ffe944b9d069437159c941f45fe940ecf1b9401d73e93e29c4493d89eaf93d697b493d56e6b93a239f6939314a69377983993593a8c9353153f934f2dc49340ec70932556069323bdfe932322c692f9ae4292eb3f0092ddd80692c5ad5392a7363a92a481c99290d7459279fe0e9249b32692465032923924e7923619c092352ad9922628d29212d16f920b519791ecb7d991e1923691d7069f91d39d7891cac90e91b813ea91b41eab91b3641991af221891aceac4919d2cb591929b999180cfe5917a50eb91373bd59129830d
  | 7, 50 => 0x983f626e983c3b3a9837dd5f98205cce9811ba8398075cab97fd6b5a97e6f80697d96b0b97bbe8a797b7e58a97941ecf9781008d977c62179778eb8b9773f442976407f4975793bd974a5a399730809f9728c2da9724c77e9709d551970397c796fce5c696fa934b96ae3f2d969c8921968591f1967edfc89677bd2a9667cfd8965edf7d965c9589962c2147962b5712961938649616a7bf95feb81b95dd264195dce18f95d6492b95cc8b0495bec3e3957c05e6957a4427956af0e49563fa09955ef7439556de6895546bd0954d6df6954c91e4954c1bfa9549664b953d8386952b36aa9525917395225003951f6917950f3526950aedc4950538a994ffe11f
  | 7, 51 => 0x9b65def89b5bb1f19b53791e9b4c7f429b2dfeaf9b2a611f9b1514779b1029539b0e75849b0132a19aeb76b19aeade519abfebe59ab8455a9ab692429a9d4eb79a8bf7aa9a67f3379a5e5fd59a56ee569a4cc1059a4707359a35e3a59a31be6e9a31aaa69a2873fa9a22eaa89a22056d9a1dcd2a9a1dc3629a0660899a05b94e99ed80b299d2df3f99cced0999b7a33f99a6111b99a5078a999e2244999ca1e9998891f09987677899758f499972845b99671368995d02aa99542108995097ba9944d26b9937be1a99280b4599239bb4990ffb6b98fd6fd798f75e4d98f5fe4c98d64b9b98d545b398c6cc9598c30bb098ba7f0998b7a538986e80b7984429e7
  | 7, 52 => 0x9e3f94b49e3d1c1c9e3bb3879e36b0469e33d4ec9e31fd9a9e2dbe589e213f379e1e36889e0d47ce9e0665df9e05ebda9dfb40999df99cab9df4f9a79debb0569de7e9519dd97e959dcf7e389da9a9399da56a379d83dd509d4e70059d3e8f329d26726b9d1ecbc39d185a189d14bd429d12b9ba9cf729b79cee05e09cebfdea9ce83a339ce503cd9cd9c67b9cb659e29caed7489ca6bdbc9ca61f269c9c72169c7f2c819c65d4a19c5e13cd9c5870b19c3461a49c31e4e49c2b3a479c2b33e99c26fc249c214f899c14db529c14133a9c0a3ca09c0945a09c0635639c029e899bef10e69bea8a5f9bca85189bc8212a9bb56e2a9ba8ca2e9ba349b39b751e6d
  | 7, 53 => 0xa1b60c82a19ac5dda14ed0fca14a8c27a13530fba11b5d71a116a24ca1146739a10bf6fba1059e10a101dc92a0fcef98a0f1774da0e18795a0cd3e61a0cb89c9a0a58af5a08f5b06a0882d7ca0855b69a073d118a072054ba06ff038a06e4f59a06bbb55a06a0ba9a065f5a7a04acc1ea04096cba03a73baa02ac64fa028cb9ca0230024a0138f6ba011fdbca00de0059fe39e249fde78129fb1a18e9fa6e6819fa3366c9f8bf1c29f81e8dc9f7f2c7f9f4928609f365fc19f33b8a79f2debc79f18498f9f0fa9339ee8eb999ee83a579ecc8d569ebbbd069eb2b2089eb1c3c19e92c9959e92180a9e846bb59e7937709e7922d89e6f30de9e60f45a9e59eb02
  | 7, 54 => 0xa4fe0575a4f374cfa4f18a74a4d35194a4c25faea4bc745ba4a305a9a4a067c7a4942d60a484b49da45dfd3ba451de7ea435e450a4234630a406231da3d38329a3c6d6c3a3bee321a3bda261a3bd8ff3a3b74bbea3a86329a3a12717a39c9fa5a375a935a37295e4a35de210a35878fca3569a00a34a1e4ca33be304a32d150fa328927da3057808a304b735a2f83d47a2e1aaefa2d8c486a2d0bef4a2b78801a2b50c6da2a84627a2785d63a27497a3a27129fca26fa34ca26b8c33a26ac316a267a41fa24ca910a2428056a241a4fda23d3a6aa22151bea21667e8a214873fa2066a62a1f93736a1f4e361a1e963c6a1e53f60a1d908d0a1bcf586a1bbe16c
  | 7, 55 => 0xa7c8dcf2a7ba6418a7b877d8a7ad4c0ba79f1c77a79c234da78974f5a77af1a5a778c454a7764cf0a76cd643a76199bca75d1072a75add60a73369e3a731e057a72c9ac5a71daad5a719bed2a7153f15a715035ca7070867a6bea662a699bdbfa697cd48a6964205a66c3e40a65dca88a652adf1a64e8b36a64713e2a63f4fafa6375980a6365dcfa628f1daa600dd48a5f68110a5ef34eaa5ef21d7a5ef1c78a5ecf5e0a5d302cca5c7071fa5bfce56a596fabaa5956a7aa57de989a57dc04fa5789ecba577e063a56961e6a5695ebba55ba7b1a55b949ea54d45cba54674b0a5438ba2a54213c6a52c218aa51841d6a51700eda5085556a5054da7a50155e6
  | 7, 56 => 0xab414fdfab377bdcab1128e4ab0f91c2aafbc1dbaaf36980aad1f4a3aaa40d81aaa3eea3aaa15941aa8c54ffaa757b5aaa74c166aa7319c3aa6baa8baa687f22aa61b361aa51426eaa4f8b80aa452991aa396a82a9f91c2aa9f6f7a4a9e768bea99d0106a993f68aa988d27da987160ea9851227a9801ee4a96f6c7fa967f140a9536d8da931235fa930a090a927f774a917ebcda9096323a8f5230da8d0e661a8cd2faea8aceb64a8a83ea4a89c906ba89a1b07a890cc59a88eeba1a88bf54ea8845e94a87b9640a878bb1fa86f31f2a862bd1da84a90f6a84315e6a82ed5cca8255610a8086fc2a803cea5a7f552c4a7f3b818a7df1306a7db6d6fa7d65169
  | 7, 57 => 0xaea6853caea0e9e5ae820982ae803142ae801f14ae7c8ff5ae7a07f8ae732135ae5dedc6ae49084eae448bcfae43e66cae341a2eae2f5fb2ae0c6870ae08364cadf6097badf473f8addc392fadd89541add82284adcb7669adc1e31aadb78542adb23f2dadb0dd5dada685f3ada0ece6ad9e7681ad79787fad5c62cbad4fb26fad433354ad3fac64ad13ee5aad09eef0acfbaec3acef4f23acebc603acdc7d09acd6670dacd5d560acd4081bacd324e8accfe86cacbf819aacb82031acb391a9acaf7e93acac968aaca5b365ac9defa9ac8550d0ac812e25ac7db84cac49d75fac203c81ac0cbe20abf9e0bdabc60d81abb5a1b2ab94a992ab7e2dacab6eec7a
  | 7, 58 => 0xb15a5576b1514e89b114aec6b103a1b5b100e4fdb0fef5b2b0fe0b1db0f8a7a1b0f50982b0e446edb0c810ccb0bd8805b0b3b2e4b09f473ab09b9061b09a7092b09450edb08e6291b086c2b3b084e60eb0772feeb05b9922b0598918b0458977b044ba39b0443e12b03f37aab03e1077b03b1c5fb0181bceb00c731faff0b358afec201eafea3a03afe9653dafe37ca7afd72561afd5efccafcba01eafbc3809afbbda67afb5dacfaf9eea97af99e6ccaf957413af9522e8af81c9c5af7e5c2daf79074aaf6a54ceaf67cbd6af470c66af359018af272989af2022c0af1527bdaf0c320aaf0a244eaee9412baec74e9eaec114e0aeb82623aeb02597aeacd1bb
  | 7, 59 => 0xb49eb14fb4982a93b4868a20b46b6fb3b461ec58b4603763b4265a72b42135afb41f3c63b40748eeb3e3cae7b3d6fdccb3bd8432b3b8082ab3aebd22b3842a74b3770d02b3686ebfb3679173b35f22cfb35a2bf3b3562109b345a3a5b3401d68b33f5216b320141eb313de72b2f9fb01b2e61f3db2e06cdbb2de1dc1b2c2e251b2a8bfa1b2a359d7b2a179deb29c2681b28f99edb28e45b4b28d6730b28cc84eb28b9fb9b28a2fa9b27d87b3b275c1e6b274a0a9b26acb3eb26a3914b24f30ddb24ac316b23f27e3b2346270b1fcd682b1f4b804b1f32e78b1ea3e9eb1e9f931b1e54cafb1b43608b1a60c98b19e29acb1918fb0b18896bbb177d426b165918a
  | 7, 60 => 0xb78692ceb780cfbbb77a4e30b7794bf6b7672528b74cc51ab749d50ab7469ef1b7427c46b7310d9fb73008afb72bfc32b72abf6eb6f1867ab6e2d1dcb6e02c80b6d59dc0b6cf96beb6c7113fb6be395cb6b20529b6af85aab6837379b675ad37b66db2f5b655b38cb63e8ff7b6376367b6358400b62871f1b6222de2b6187b80b60754e6b5ea9c51b5ea725bb5e1844eb5e0fc76b5df9bc7b5c668b8b5ba85f3b5b930d7b5b77e2ab5a9bb0bb5a62fd9b5a0a8acb5902909b58c339ab57a2c59b5535f03b54da320b54a1540b540c9c0b53b688ab533f09fb52bb7ccb50cae64b4f2f087b4be85ccb4bc6c22b4b845c5b4b63368b4b615a2b4ae3bd5b4aa9f4c
  | 7, 61 => 0xba2fc850ba2545faba2209f7ba1aaad3b9fb3ed2b9f8020cb9f6f76eb9f50739b9ea21f2b9e99debb9e4e00cb9e170e1b9dd9279b9d675deb9cec865b9ca7d3ab9c6ad7bb9b64bb4b9a82248b99ac449b995986ab9858bbbb985498cb96dcaf8b96455b7b95bf854b949f23eb93a9098b9328a88b91f90c3b9125b9ab911a0c1b8fa157bb8efc522b8ecc002b8db3bf4b8bf43d0b8b4dfccb8ad8c6db899e362b8997bc3b88ec8b7b87ece61b877ff24b87316acb86fcee7b83ac6a0b83ab128b814b764b8110090b80a3c48b80648e2b80431b8b7fafb32b7f96484b7d17a55b7c027ffb7bc432ab7b11bceb7a5b3efb79c80f3b79c1ddcb798439ab791368d
  | 7, 62 => 0xbd277585bd16353ebcf98975bcdb163abcd904bbbcbe24a3bcb4db27bcb1cb9cbca06b93bc8a5d97bc885194bc878051bc821cd9bc7ca571bc77d7dbbc56a983bc4e049dbc46e65ebc43f388bc327097bc202a8ebc1d1430bbfcd59abbf2c6b6bbecc5edbbe78217bbe6e79bbbdea910bbc7133abba3605bbba12c7ebb9f5d81bb9f4a6ebb895eedbb832b63bb7be6e9bb6bf353bb54c272bb49c479bb481adbbb35131dbb151e4fbb09215abb067030bb0426ebbaff5e98baf23c5dbae78f97bae435a9bae2b179bad8661abad421dfbac86a6dbabaebcfbaaab35ebaa765f1baa1b30bba987382ba87a5c2ba64e0c5ba5539c2ba47a138ba3faa4eba3a7919
  | 7, 63 => 0xc02871dec026c9e4c0178e5dbff55228bfec5697bfeb3779bfe99319bfd9b799bfcca165bfc70d9dbfc580dcbfb78547bfb3622ebfb0bb14bfa631efbf8fc338bf8928b0bf75efa6bf6ea05ebf666733bf654938bf653cc4bf52f044bf2fb475bf274d3bbf147f08bf1361a9beffd763bef42da0beeea0dbbeee72e6bed76310bed1f422bec81464bebdab32bebb2dbfbeb770adbea58f36be9d2b31be8849f2be4dee63be4929dbbe38e2a8be27a086be196fedbe159bfbbe14a030be00dfbdbdfcbc5bbdf4d4f6bde5f065bdd6b894bdbed188bdb59ca2bdb3f73cbda57b5bbda2ea98bd87d73dbd78731bbd6af3bebd5d74a2bd569d44bd44aaf8bd35eeca
  | 7, 64 => 0xc3753fb4c35a978dc35a0575c353aa7fc33a4fc1c3101f35c2f50577c2ef53cbc2e7a497c2e577f9c2d317e5c2c42a54c2a6c9afc2a56e5cc29ce6f9c29233d5c281ae0fc26e9b1ec25fa72ac238e3d9c22b236ac2157f87c1fd94bec1f7d714c1ea7837c1cd9172c1cbd369c1b1df49c185e8bac182a07dc181f24ec170d3cbc169a7a0c14d8895c124aa0ac1216217c11b76cfc11a504dc116d782c11499b9c10c93d2c10adb92c10593c9c0f270f6c0eb8503c0e7a473c0e46e0dc0ddf788c0c3705dc0b58cbbc0ae4188c0abea72c0aa5d7fc0a7fd53c0a07d9dc08bbe84c08ae272c08a7c9fc088584ac062bd7dc05ce08dc0360936c0324461c02daf84
  | 7, 65 => 0xc69e7be3c68f4af9c68c94dbc68acfd0c66c1ee5c6607e11c64fffdac6447984c6303997c61fa59ec61d5554c60ecdbfc6073dcbc5dbc5b7c5ca4838c5c629a6c5c58b1fc5b84604c591a524c58dfe2bc5825014c57fd30dc57cffc1c575c09bc572457ac55fe387c53eb494c53e8a00c53b428bc523618ec5234e7bc5198e8dc50fba8ac500765fc4e96792c4e571b1c4d220e0c4cca2acc4bc0901c4b98e87c4b85152c4abdb4bc4aa3351c49fc19cc4901686c47c4c2fc47c2d51c44c6e7ac44213a5c43bc065c42a308fc425b718c413c02bc4076d46c405f0aac3f04a81c3e0dee4c3c143e6c3bb639cc39e5d8fc39b87c4c3947b14c38bd864c3782a9e
  | 7, 66 => 0xc976101fc972257ac96d8c19c966dd57c93615f1c92b194cc918ccb6c90dcec6c90a77fcc8fabac6c8f8b2c0c8ee6581c8c9026fc8bad4eec8b38556c8b2c17ac8a78bd5c88e91adc88cbe2fc88bdcdec87c4895c876eac3c86aea85c859cfacc85246a6c8357a45c825829cc824f1b3c81b12f1c80c58dcc8084020c7f84fa5c7e4a5b2c7cb8882c7bd0ca1c7b58e37c7abb727c79e44c6c79a21c8c78785b8c779a801c778b946c7780d90c7761f0dc76ab8eac75c52b8c758fffbc742e426c740ca57c73df392c738bf52c72eeda1c72d5dfdc72a8082c727fcbdc722d832c722c4afc708d5a6c6f5e952c6f58d40c6e178afc6d9a3e1c6ae140ec6a8d038
  | 7, 67 => 0xcd168054ccefca68cce6e03ecce560caccc52a17ccaf2f41cc773870cc6e61f3cc67d89bcc652d5acc5e9a47cc5b0663cc42fc48cc32d0cfcc32a41fcc30241ccc2a050dcc276f8bcc1d501fcbf05c1dcbdb9e6ecbd0007ccbcb0d0ecb9f0c58cb957383cb84be7ecb7d8f0bcb7d4e04cb7c3922cb69ce5ecb5012d4cb3a78bdcb11c956cb0c2dffcb0b7f1fcafc3a61cae24f8acadbe063cad7f953cacf06a6cac93eebcabc859bca8e62d6ca86cefdca6ba880ca6aaff2ca537f57ca4db1a5ca446c1aca27b554ca175787ca17292dca129b79ca04774eca011952c9ff4b44c9fc16e0c9f8ee7ac9a14cb2c99fd62fc99664fac98eaa5dc98e47ffc9791836
  | 7, 68 => 0xd0df1bf1d0d31777d0bcc35fd0b92cb0d0b2fbe9d0ac00cad09cd622d07fa50ed0722fead06fa9abd0649f16d05017aad0259f77d020544dd012d5cdd008a737d00843b7d000bef7cfffa44ecff609b7cfed907acfeb0639cfc2ec29cfb93b24cfb83305cfb6afd6cf69ee5ecf65523ecf2707bccf18bc20cef74cf6cee27a34cee1f3a6cedfcf20cedaf033ced7dda7cec28431cec0107aceb198a2ce9a77ddce87419dce8368cace6b659dce4d2685ce43ae61ce317d5ace16f6e3ce07748ecdf5d88fcdefb0f9cdef810bcdd100f8cdc8ba32cd9feb18cd961dcccd95c2e0cd84ce96cd8357a1cd66305ecd52d7cdcd3ae17acd2fe93fcd19e6bdcd18a10a
  | 7, 69 => 0xd3d3e2c2d3cbe778d3c5c492d3c51035d3bd1fd5d3b9c8cad3b6c484d3b5450fd3a8e0f7d3a2fce4d388e184d3850398d37f1829d37d0310d379eceed35f5289d35d4250d358ca24d347bebcd338bdb8d328d463d32693c9d31e59f0d303adf1d2f50777d2e65fb5d2d79b92d2d4b27bd2cfffd5d2cbc550d2bb8cdfd2b6b026d2b37aa2d2b34ed9d29b16a9d281ea23d2788877d271ba71d248728ed24558f5d23c8d64d23889ebd21d77dcd207a687d2074659d1f4f67fd1d4b423d1bac628d1adc1ced1abbfbbd1967357d17fd6a4d1655554d15fca04d1563e9cd12fe387d11c1bead10ba971d1094c4dd0fb1903d0f8af51d0eed897d0eb3043d0e17cd6
  | 7, 70 => 0xd6d98d7ed6d828a2d6b13ff8d6aecd92d6a04de8d6992ca0d6951e9fd6827ea1d669bb3cd65f34bad654e205d64732f5d6363344d631ba0ed61a4d78d6135f59d5fe0fffd5e404bfd5e40261d5e40045d5e26cf8d5d51448d59f3e98d58552ccd57f7a4cd56a0ccfd555b7f7d54fb0f7d5443201d537fe71d532849fd5220327d4f26931d4f0f799d4eb7512d4e65e8fd4e60e6fd4d01104d4c5c56fd4b0a4c8d4957d27d47f6aedd46b5656d466f399d45fe470d45e380ed456f126d451013ad44a703ed438ecc3d42939e3d425abe6d42125dcd41e742ed41890d1d4144138d40a27d4d3ff0dd7d3fcff7dd3f95272d3f50986d3ec676dd3eb506ed3eac63e
  | 7, 71 => 0xd9a4f755d9a11d41d9a07318d98f9349d984ba31d982c8fbd96efa81d96c09f3d96a2915d9658afbd95bb36bd95b6233d91a05bad916e5cfd9137c0cd8f12cf8d8ed43cdd8d69c0bd8ca65f1d8c624d8d8c3bfbfd8be6984d8bdf00cd8b7b395d8a0dad5d89dfb22d890ae41d87feed3d87dfcf2d86f148ed8622c85d847fa4bd846883ed83acdfdd80f767ed80abb2ad7fdd228d7f17e9ad7dc7141d7c5a81ed7c3a15ed7bcbfb8d7b7ad4dd7b6e0f7d7ad4458d799948dd7899138d7809995d7806269d77dba09d7755a27d7672856d75e8d0fd74112a8d73c146ed7389038d72a81e3d71e836ad719f753d71460e3d6ffb433d6f1bbdfd6e3eae3d6e2b88b
  | 7, 72 => 0xdcd300c9dccf3521dcc2d6ebdcb0c6e9dcabc4f0dc960244dc8da6cedc851221dc7a461adc798579dc6a7283dc57c178dc51bba1dc50c1e7dc46d9ccdc1cc0e6dc15be7adc054a56dc018a2adb9b881cdb94eee6db6ef034db5e2443db5cefe6db4ccd62db4ac3addb45d854db30f7ccdb27b5cbdb24685edb1c7c4fdaf1b18fdaf02c62dae88803dae3d806dae1e332dad4760ddad423eedad3c4a1dacbece6dabcacbbdab95c9ddab6ff36daaf4034daa01ff7da803c01da6a175ada61dd2cda5e734eda4f6143da434f04da351417da2eb777da26a05fda2371fdda211020da0937d9da067d68d9ff41f1d9fa4268d9f15ed7d9e1b1ccd9e0ee8ed9c3afa4
  | 7, 73 => 0xdf869c6ddf85cadedf705132df6ad04adf604d6adf4a8428df3e7096df38302cdf382235df290ddbdf1c59ecdf1b03fddf138139df0ae173def54073ded09e9ddec3fd5bdebed503debaa093dea4a2f3de9530e3de8d3599de8a8201de83f433de644b05de63adedde61b33ade586699de53bb01de4fff31de49630fde41b497de3c0575de3a34dcde355179de25f21ade24b03ade1a1845de1706d8de165839de026f3dddef5a63ddde2f58ddda770fddcb3b88ddc4d960ddc1ad65ddbdff9fdd95662add8fb99fdd7d567fdd7bb119dd77a033dd6d3538dd6a1972dd44ebefdd31dd94dd27bf43dd076004dcfdab43dcf9d80cdcf66048dcef2f62dced4daf
  | 7, 74 => 0xe2672ae6e259f54be244b55ee2405f3ae2276107e221226ae21a9930e20ec2dee20b1b97e1f74cd8e1f67791e1f35799e1f09bdde1f0335ce1e4d452e1da0eb5e1c1c407e1abb9bde1a95b31e19b174de1954b4fe183f5d5e173acfee1560784e151bc94e14f34efe149ac2be1490b84e1469ddee143ccc2e1410c7ae10c9b80e107e125e1003b6be0eaae14e0e91bf4e0e275e3e0d36f7fe0addcd6e0ad7f41e0a55549e0a552e0e0a54e66e08a5211e08821eae07f22d5e077421be0756c61e05ce993e0500651e04d6edde040fe95e01f1c9be010dfbadffb16f0dfec8c63dfe94487dfcfc446dfce52b2dfb96348dfb245badfb141e9dfaf7864df8942ca
  | 7, 75 => 0xe54f234de54ed277e54e26b3e541dd61e533ba15e504fe09e4e27e5ee4ded032e4b843a0e4a9c7bfe4a63fcce49f02c0e46f4b18e46abd9be461c139e45de151e44ff14fe446a8d6e443e72ee437c9cfe429f21ce41cb054e4188bf1e40bfd58e405ac2be3fc2912e3d77857e3d4ca2de3c6fa69e3b9474ee3b6d127e3971031e37f5dabe3764d97e36ea3a8e364a704e3609dbae3413cf4e3412cc1e3338038e33164c0e32a3eb6e31177c2e3106e12e30df211e2fe9cfee2e74632e2d452cfe2d32023e2d0f16ee2c49ba4e2c0314fe2ba2073e2b96760e2b7708de2b50a36e29df188e28a04cae283c095e278fb6ee2785dd5e2760958e27552aee26d9bee
  | 7, 76 => 0xe83ea4a0e8354fcae8336057e7f3217ae7e7ce24e7e5d496e7deeac6e7db55e2e7c00982e7bffdace7bc1e00e7baf5ffe7a7b2fee79d5b38e784250ce74f3f95e74840b9e73ba6c9e7311744e72b167be727d025e7253829e71705cde709cdffe70827ede7001d28e6ecc875e6c57e21e6bb05ade6b6f618e6b4c439e6ac88bce6aac4f1e6a81990e69551c9e6837894e681d173e67125ffe669c3c7e6695547e65bb776e65704d6e645392be6341ff9e6334511e62b425de626c786e601c490e5f93c5de5f74154e5e1b3ece5b41e25e5b1abf2e59d96b3e5996144e58552fae5752c6ce5728106e57251bae56e18dee568b946e5570435e55176fce550f252
  | 7, 77 => 0xead357b1ead338fceaa78c21eaa4b7c1ea8b3a97ea843f78ea762c75ea6043fdea5d0618ea51b237ea45a5beea3b5d21ea2dda97ea290b9aea26e745ea0c25f7e9fef51fe9e6aa71e9e08265e9d791d3e9c8b968e9c3c2e1e9a4ea40e9a376e3e9942c9ce990c4ebe989bc4ce985868ae9840b59e983a883e96f829be963f38ee95e0499e95c5000e9599804e94bd022e9430aa7e93d90ece93b0ce9e93545f6e935373ae92a1585e92177a5e90f7b20e9060583e8f6de26e8d96715e8ca6a3be8c7fbc5e8c274a3e8bab8e2e8b61f5ee8b32ee1e8adb9a5e8a202a5e8989c70e887f7a7e881f5cbe87b3f33e8764198e854581de8538ae5e843e245e8436f09
  | 7, 78 => 0xedf00c4cedd97e20edacebaceda33c6ceda0771aed8d83bded7dc820ed6ce84fed64f5b2ed53f630ed4c8873ed39abf6ed36437bed2d3eceed105b43ecff8014ecfed277ecf6989eeceec7e8ecc333d2ecbae705ecb78445ecb4a5baecb2ef96ec99ea0eec7cce0aec72facaec6e369fec663512ec5cb949ec58a0dbec489e51ec41d777ec39337dec314009ec27b831ec20b13cec16262cec15bfe8ec01c0ebec01a134ebf75b8cebdf6d91ebd032e7ebaed3bfeb9e1ad9eb9e1840eb9304d6eb92c6ebeb7e1f2aeb676dd0eb5bbcf8eb4c0913eb406b8feb332dd3eb2cdabeeb155d45eb0ebcfeeb076764eaf45a98eae7b25feade9b03eadc87a5eadc6151
  | 7, 79 => 0xf0ba83bff0b6b375f0b66f51f0ad8847f09cd90af0857a5ff08496b9f07b02c5f0799319f071128bf06727cdf05e0487f05ab396f052c859f04df3e5f047ce9cf041e202f0296f4df023263cf02216e8f019cc81f0029d09efed5954efe88738efdceca3efced98defca774eefaeb364ef95be8def6fa679ef5ef613ef57b8faef467c5aef3e65bdef35bc87ef34e2c8ef335fc1ef2f2c2aef2c4c96ef19bf5fef15b392ef135c91eeea3911eec3a4a3eeb4623aeea09446ee985603ee97adbcee91d2c2ee86c4a2ee781f48ee6231baee60f2f9ee58d852ee51036cee507b99ee459ecdee36c9a5ee343295ee21ebdbee1eed6dee1ced85ee18b783ee12c54d
  | 7, 80 => 0xf43f2e9ef43bfc4af42dbcb6f41c0488f4088f30f4081177f3fedf0df3ee0630f3ea5d73f3caa704f3c753a4f3bb6f76f3b82c47f3b1fbf5f3a8a818f3a8a2b9f3a1f4fef37209e4f36d6c95f367d1f7f362ba4ef34cbd75f3305146f31eba3ff311152cf310b475f2d7cacef2bf7abaf2ae1992f2ac5dc1f29915caf2962ebaf2937f2df280ddebf25aaf16f2543717f22f7e84f22de2fdf21bf636f2091ed0f205c88bf1efdc8af1e257c1f1de31ecf1da992df1d06b38f1bbfcddf1b5378af1ae6274f1784439f170600af165d328f153a027f14d98d5f1411580f11de759f11d1deaf11cb99bf1195156f0f73096f0e4d49bf0ddb18af0d81ed1f0c49457
  | 7, 81 => 0xf79cbb55f795456ef786ff07f782419cf77dd0fdf7717167f7712f20f768559bf760f6a9f75ba0adf75b3d8ef7568747f75095bbf74573e6f708134df6f4ac3ff6f4507cf6f13511f6df3c68f6d9a923f6c7b055f6c76e10f6a9cb55f68e4a3df65e2a99f65218f3f644b462f63bfaf0f635a2a4f61649e1f60f6f16f5f16f3af5e40d98f5e05daef5b82fb1f5b4f1e4f5ad2c0ef5abbc3ef59dd5c6f585ad9ef582bca8f573c6caf56533d5f55470a7f542c7dcf53bd081f5373f08f51e5439f517e2e5f5175256f4fbad49f4fa5cf0f4e858c3f4c930adf4b3391bf4a7101bf4a5690af4a423e9f48d5e3bf479d4dbf4785ea5f469dc77f45d3704f445597a
  | 7, 82 => 0xfa6851c8fa5d4e62fa56b6befa4f80c9fa4e962dfa359d84fa26a1acfa25ad8bfa0187f4f9f779d9f9f2d9eef9eb2bdaf9e36ca1f9c5922bf9ac51a9f9ab8732f9a96ba9f9a363a4f9985f69f989d721f984f2c4f96e2035f96dfabbf95589e9f9552142f94426f2f92e4bd3f92dd199f9158fc7f906eceef9042433f8ffd0fff8f580b6f8ec2452f8dbc959f8da05a4f8b8e6d5f8b72f50f8b725a4f880c6d4f874971ff87059e6f86894b2f85feedbf848f742f847a8b0f83f1641f83a2d61f833e92cf833943df82ca004f82530ccf821a1bdf81dc485f81aa65df8037aa5f7fceee8f7f54a0af7f28f48f7ee8ceff7e23b98f7e109e6f7c46fa3f7a41f48
  | 7, 83 => 0xfd9f70e9fd9d02e8fd90ee05fd8c933dfd8327dcfd83067ffd6e64c1fd669bcffd4d83cffd1304b1fd03f230fcff1330fcfad091fcf84dfafcecae0dfcebcf60fcea1049fcd4c3e5fcc72e64fcc3aa8ffcbe9363fcbd4b15fcb0afc1fcaa14ddfca9f953fca2ea8cfc8f5eb8fc8bca0cfc7878f8fc5f94d5fc52099dfc4e4806fc457a60fc3f6994fc2978a8fc20dd5afc14ee48fc10496cfc02cecffc0263a1fbf561c2fbc7748afbc60337fbc38f2dfbc1bc8dfbb45d77fba57992fba0aebcfb91dc83fb85e278fb7e7c6afb71c623fb6ed668fb5b60cefb2e4632fb2be108fb1fc498fb14167afb11ec59fae284f3fad792e2faa3a2ccfa9321d7fa6aefcf
  | 7, 84 => 0xffff0634ffd17f63ffcf8002ffc4e429ffbcfb6affb86463ffb3f673ff8787ecff86fb6aff640b3dff5d91a8ff57afedff526fafff4da10aff4a5af6ff1f3eceff02c6b9feee18fbfee319e4fee14d72fec97545febb539efebad3befeacb2abfea4321afe9bd059fe98b26efe971ab2fe8b7e2afe82066dfe7e7e7afe770e46fe6c5cd0fe6b2bfffe69f639fe6724f1fe5e464afe559d87fe554becfe3e6c4ffe2b67cafe296d17fe24086ffe03b37cfdf0164bfdef5a66fdeaed64fdc2104efdb57673fdb3f8dffdad61f4
  | 8, 0 => 0x154a768514f312d414c25be7147be17a147387c8144456111439cce414352eb4133606d9131d3b5412b5374512a036a6128177ed11f546a6117fcfcb116093e11106cdc71101c9f510eee49c10af5719108a8de80ef521b50eccb7400eb2ba8a0db6ae630db3a33c0d359d660d31a8270d2c2e290cc838990c5bdf350bc672780b8bbf6b0b203b970b15b62809efeca5097037230938c8cb08bba70d0801277907f0d0240790ca2a07852a5a07695452075d3abb07540f0806d33f740626d89105a02dba04dec3a604be9b5d0499b2c10451cc9a0402104d03e5727603be3f6102c7e1c6020fff7e01c0cf2f019bcd0d0132a60a012250d3011dc737002f4827
  | 8, 1 => 0x2472ac89242a74e0241a19e7240e55d523fc0e442385f93e2358f6eb22b3913a2238b79e21d460ea21a9023c20c3fe2c2039fdd71feb40ca1f96edc61f505e561eaec2be1e75c6c31dbf2e791da0f8bb1d43fbd41d42c60e1d3ebfa81d22f2e51cc1ea541c91f0b51c8d2d2f1c7f660e1c02e4e51bebd8d51b9118e71ad3e37a1a6beff41a52295d1a01f53119edd2a919b15e6819959b0d1983ef5b1972832319570811194eea6e194d07b41917953718bc18ae189246be186b8f5c1867ad1418097fbf1803566017c0281517a485a0178028051773f9151742223f174164871703b38d16ff67ae16c885cc169f5cd9167ebc1d161ad833159b56a6155b0707
  | 8, 2 => 0x3ba453603b9517d93b8c25f93b6b92a33a4a87f93860df7e382614fb380b1a5e37fc88ca37a8b67b376a4f69375c328c3661bf2536209e1535e8537e35db239335a833393578c84e35672767352b3a5934bca48e33e83ed833c0c9003387c5c433833edf333db17b32db8bcc3263f9b8322f8ea531b30d7c315f0dca313507a630bf5dbd30b17a1b30a94148307f0a653015b40f2f21b87a2f1583e82ee5f83b2ebcdb922ea7d59d2dbb214e2d6782ad2c33b3742b7a0cc62b5379482b384c952a9cb8fe2a339e2929e93d172990644b293de185292e66d9292c0d9727928aca26dddbc725e008592564f23a2563fe192547379b250036df24ba3ed624923197
  | 8, 3 => 0x4a93910d4a0c99e049e5240849dfd61949c137dd4937a4af49134c5c490e14d748be36e947e5621747a4f9074749554c46e757da46cd9c50465f78f8465969df463a0f17452bb7f644efaef644ea4890449d41de448b5842440fed9243fdcee443cfd02243cc419643a4cbbe4389e258436b49e54317ab4442ed440f42de074342a809fe424b4c73422b9d8a41a234a6419260b7414c6349412582f040f62fdf40b9cff8409e34a440971809408d44064066f10e4027bccd3ff9d5ab3ff9b6cd3ff1a89f3fd242ec3f643da43f521ef63ef2c9303eb72f933e22f7d83d9f9c853d9cd9ed3d7b1e3a3d4b1aee3d41059b3d0bb5b13ce83b323c79d3023bb392b2
  | 8, 4 => 0x604bbc7e5fc170aa5eec2d245ebd6c475e4e7aea5d12d4cb5d017f515c7dc4e75c0fa18f5bf8a09c5b919bb95b7badac5ac80da45ab5abb15a9a33625a910ab55a448281597ff8b9595bb8d459428c4e58652e3d57e7fbff57c4634856a65876567ab1f4567057c4563d6c9d563a3637562852a05619d07f55fdc57d55b00d5b555e780a552f3dc75516b86d53e9ff7853d94335532b31af52fb438552d41b9452c6dafb527d3daf52377d0751d26b8151bfab7251b439c451a2f1b551529dc45111b38450c1bb7d50ba5f8b509f8ca35046c442502e2e444fed6a864fdd6dec4f01e97c4def43ed4d2e4be94c86d5c94be20cd84b8b4c2a4b36c4a04b0d4654
  | 8, 5 => 0x70f1504670e422b0708219686ff5e8216fef2b266f9675c96f7c68896f653f376f36b6b86f321f156ee55b736e3ca8b56e13b8366d42739e6d16df326ce0bd3b6ccb22516c96dad26bf88c416bf2d3266be3cd786bbf6b7e6b3d020a6aeac5db6ad542766a866f276a314b076a0e5a8069904ec9690b8184690b0d39687c5bf36874221a685bd80f67af13ba67a3692b679e3ab867360e8c6716b47367108e526671e4146650e12d6608c4136601c8f4655e0be1655be55d64bb1a686438425e6430b85d63ff7f4763e033f763ce023663716914630363cc62a89ff76285b169621b7fc5620d6f8d61d2dd3a61b0ce8d6131850560f5b64260965ffb6091d258
  | 8, 6 => 0x857f3777855c728485203f7884d0ab2d84013fe783a643c3836cb1a6836a9b7e8302b3d6824ebd768208b7c081a2fbbd814773118128f3f38124f5e780d29a3980648528804dee4d7fbb0c1d7f82a65d7f1e4fa97ed5e67c7e67abc27e2a903d7dd7bdf57dc3c7c37d57e2b57c42909f7b9abeb87b7c8fb07b4d097e7b4367897adb1b247ac297f57a51c30479ff8fe979fc07f67985c0977937382478d7caf177cbd18277bcf31076e1ad9c76b73a4776abcfae7673e45e7663a7c6764401fc76374ac775cd0a4575b7bbb075a337077584e273749a204b745985b3742c1b037414985b739f2b39737a7864735a86ea72f58c2c72c2fd6272675a3b7244f78c
  | 8, 7 => 0x97181da996f519d9964fc4fc96292136960bbbd995f9626495b97c5095a70165958aec45956af0e4955b050b9542aab1948431fc9452b81d94213f909406f9df93a06ffc93080b4c92e1305c92c42ceb92bd4609928a05769242763791ffdd07917f8e9791505196913e368f911bcb6190dbaaa290c13cd3903af60b902d5b0c8ff96af68fbe19f28faa1b9f8f66a91b8f3934cb8f0252678ea1b5b78e5c135a8d4f66ca8cac4f718ca877188c5ba5cf8b9a7c8c8b3625d88b02f43889941c668969c355895dd9a188f2ca4188a3b6dc8899f1fd881542e487abe57286bb2776861b4d85861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c685823cea
  | 8, 8 => 0xa5938a8ba57cea9ba54e664ba549f6c7a54975f0a52b97c7a4e7f955a4c9dd97a451de4ea4234630a3d3d878a3bebdf8a396f37fa304b735a27129fca1d0719da184c90da156df12a0e18795a065672ca0643912a05927dda02c3f05a022680c9fab6f719f574e1a9ebdebb09e626cf09e34edaf9df24a1a9de491ff9dd97e959d3b975e9cf9c3bc9cee05e09c86972a9c6b500d9c4dfd449c26fc249bed4a379bca85189ba011c39b8b6b209b87d20b9b6fcb9a9b63f5489b4c7f429b237b579b0132a19a8d182a9a80d3c49a02cdee99d4553f999e3acc993e76f1991cda3d98fd6fd798a7fe43989ed4679839f57d97b8e05797b3be83979476b8977c745d
  | 8, 9 => 0xb800f691b7acf0edb7809a34b750509fb749d50ab702945eb6c414e4b6b375dab5f481dbb5e0fc76b535655eb51da5ecb49043bcb41a71fab40748eeb3ef6d88b35ff266b2c3529fb25ec8e9b158ad0fb14a7c74b0bd8805b0b62913b084e60eb03b1c5fb0316723af99e6ccaf359018af1d0a4eaf0a244eaf00eea8ae9fb3e9ae6ff2a8ae5dd3faadb8d1c0ada97aa9ad70b361ad1f9a1cacd99b96acab5189aba98afbab858806ab75d046ab7128a0ab2b8525aaedf902aabb0592aa7319c3a9536d8da92e1f67a8fdcabba8f48ae1a8dc75baa888922ba8845e94a7de7870a7787976a7420870a6ea9da8a68bd339a61c3eeda60dcd63a5dd0329a5c5513d
  | 8, 10 => 0xcae5370fca8c625dca373dc7c9ad816cc972257ac92fe007c9123a57c90dcec6c8bac5fac88323f1c82a4e78c7fd48dcc796c13fc77d5d96c708d5a6c6dc9e7ac68acfd0c6579413c638f60bc629c73fc5f4e2d0c58557c3c5742e9cc5547d17c5164b1ec5112fcdc43bc065c3827a75c35ead5cc3254894c242cba7c238e3d9c1ad5ec7c1522335c0edcc81c0a94172c08ae272c060a091c02871dec016ba9bbfeb7902bf942fc8bf75efa6bebd2cbbbe2c3e52bdb79b24bd95ab3dbd4946fdbd15572dbcc844cbbc327097bc1d1430bb8d2bc0bb32f41dbaa031c9ba7a062eba47a138ba322c81ba2b822db9fc0058b981579cb940c30cb8b93da7b8b4dfcc
  | 8, 11 => 0xddf5fcc6ddda770fddb2f137dd3b2710dc06615adbff73e2dbe0235adb7c6105db747efcdb1575efdabcacbbda8a437ada70651bda5e734eda53784bd9f67adfd99ad6ebd992242bd916e5cfd8d84504d8b7c90dd7fdd228d7cf11d9d7bf7eb3d753c3f4d749a837d69e5019d5caa58dd5be2d13d58f793dd544585fd519e096d5053b33d4c65289d48d31c6d428db12d3f12e28d3ba0645d2c7c583d277431ed271ba71d27030e5d23eabb7d20f18d0d175aa0ed118e234d111535ad0bc3a17d09be3c2cf7791e2cf54f589cefd33afcee4c42bcedaf033ceb7c1d8ce904c00ce16f6e3cd79adfbcd52d7cdcccd458fcb884e68cb78c448cb694c08cb41d630
  | 8, 12 => 0xeee28738eeca28f2eeb98278ee9a4055ee18b783edacebaceda087bded6973f8ed070007ed03ec8bece124ddeccf062fecc677f9ec9f0221ec85e6b5ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebeba476ebe13684eb8687baeb6b0ca8eb5881baeb500845eb406b8feb1c83beeacf38b1eace13c6eab44034eaacf0eceaa4b7c1ea5d0618ea36d74ae9f6ba3be9e3dfc4e9b88a37e9877a69e8f3ed30e892c0b4e78c552be75e7b1ce72b167be725d2a5e6c17bf1e6a45857e6918e0be68136c5e5856fa9e5563db7e50d18f3e44ff14fe4386609e3a3bb46e337d007e2a22ed1e286305de27df1c3e128ecdfe0b0bd65df0b1436de6a2f18de2570bc
  | 8, 13 => 0xff89d50dff652815ff37a300ff257e59ff123350fee73185feceb7ccfe09dc14fdf7bd66fd76da79fd1304b1fcd4c3e5fca8562ffc453af5fbcfa734fbadfa39fb3c38d9fb1f7172fabb6945faa3a2ccfa1e1faef98cef47f9554771f92dd199f8efc2edf8da05a4f8037aa5f7af6be0f779aaaaf7278333f6b00b97f6a010b9f61649e1f601b9b0f5ccb364f5b49804f582bca8f4ed8e48f4da989ff4c886ecf46969daf4643038f3f2f90df3c7c4c5f36e4cfcf2dc4118f24622c7f2084b3af1dccc71f1af9c79f198da04f13196a3f0715766ef2e9b0f
  | 9, 0 => 0xf9554771eab44034c708d5a6c68acfd0c43bc065c0a94172b158ad0fa0e187958ff96af68302b3d662a89ff744efaef6448b58421957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x12a86024600000000603881000001a0031020010c4500a30000000680044080000000304408000001407102000003240e204000006400c40800000000284100000000420810018025412300000004081c4080000000000004000000020083800000080e204000000010020c00000123148100000290011000001825412300000004a804400000010432481000000004208080000000000040021a8a192606000000000001c008c12a03181800000000000600000000000051c354c4029000000000000002c301825412400
  | 1 => 0x6090240800000d0204810000000062882000003040a204000008400c400000010943080000000a207102000003040e20400000208804080000000018410000010262902000004500e200000008202440000000910088100000010621000000010440203000008a01440000000c502881000002888490000000058c1203000002a81c4000000014324800000010203102000004048020000000208044080000100430800000020840902000000280e2000000020004408000000004840c0000212841000000032002204
  | 2 => 0x84004400000011530480c00000820310200000000811040000001024400000000603880c0000000000000000010481204000000b19240600000d101881000000140910000000510c120300000a2192406000009500880c00002020310000000434022030000060980408000010541080c000018a62102000001000620400000a421a40000000c400880000001022010200000354122000000064804408000014c404800000000c0910180000040062040000000000010000010c028800000018a01102000000000e104
  | 3 => 0x6280c408000010532081000001a20110200000450c12030000000014200000010c420800000001001100001183540a3000000062014408000000204880c0000180051020000002012200000000801c40800000060488000000028051000000003812203000006499040800000020388000000000030818000041002200000006201c400000009504880c000002440902000005250c200000006290a408000000000000c00002908010000000450052000000003014408000010c0088000000182011020000034481204
  | 4 => 0x701440000000c4018810000020805100000000540a200000006480c408000009504880000001820510000000404c820400000001902080000108310800000001c0910000000008062040000042814400000008001880000002280690000000000021000000040810400000009501880c00000820110000000314c12040000086024400000000203880c000020880100000000080a20400000a62124000000016020800000010a6290200000521012000000000182208000014443480c000021804100000003140e204
  | 5 => 0x821004000000101020800000020a01101800003250d20300000621804000000081018800000021a031018000030406204000008a192400000005404880000000040310000000320c420000000a019240600000d1100810000028880900000004000a200000008482440000000c40088100000082071020000020012200000002a82440000000c104880c000018a0210200000300022040000080a004000000109018800000010a03102000003100a200000002001c40800000c10208000000212629020000003802200
  | 6 => 0x8020840000000080388000000010821000000042012200000004281c40800000c404880000002908290000000500c920000000a401a40000000c104880000001800310200000405002030000060a0a406000000201880c0000102401000000021412200000006482440000000060088000000228031000000032406203000000400c400000011400880000000120410000000204c42040000000004208000010903880000002188010000000204c02040000084a08400000010c3108000000100071000000045041200
  | 7 => 0x80a184000000148304800000028a04100000001400e20400000000042060000016420800000018201101800000280220000000809824060000109310800000019209101800003108020000000a400a400000000602880000002020710000000405042000000040814400000000202880000001020110200000404022030000086824406000010c2008000000228609000000040412200000000880c40800000c5100810000010260902000004200e200000006080c406000010103880c000021082100000004240a200
  | 8 => 0x8a19240600000d502080000002184090000000404122030000000192208000011502080000002026290200000424c9200001aa6201460000000c940480c00001a809100000003240a200000004000440000001414308000000082051020000034484204000002001440800000d500880c000002809101800004040a20000000688084080000109200800000000086080000002040e2000000040a08400000010131080000001926290200000404062030000080010400000010d4308000000102091000000041481204
  | 9 => 0x20824400000010501880c00000a20110200000454c4203000004080440000000c902080000001aa401000000042402200000008a8044060000006008810000002809100000001040a2000000062980408000010441480c00000a0011020000000012100000006098040000000c900880c000020a071018000005412200000000280c40800000163248000000182011000000021402204000006218a408000008500880000001920110000000250022000000040988400000000a04880c0000102209020000042012203
  | 10 => 0x100200000000041440c00000006008200000000c81000000060814406000000010440c00000008408000000000c410400000000802080000000018400000000060881800000080a2030000000108208000000043440000000006208000000001091000000000102200000000003840c0000000200818000000041104000000501c406000014810480000001920510200000325052030000020810400000005404880c0000202011000000041412203000000280840800000c9320800000022a031018000035508200
  | 11 => 0x60a10406000010800880c0000000428800000030485203000008401c4060000000324400000022805101800000000410400000848044060000094104800000000062881800000000810000000001822000000100018800000000020880000000010d1030000000208206000008500880c000000082880000004150820300000002002060000000404400000000062081800000000e1000000000192206000010801880c000000082080000000010010000000002022060000000214410000000086081800002440e204
  | 12 => 0x82024406000014530480c0000180071020000015002203000006a814400000004001880c000018a051018000000080104000008001c40000000c504880c00002000910000000410062030000000012200000000602880c0000000600800000041402200000002001c40600000c501880c00000aa0110180000434c9203000008a814400000011401880c0000000240800000045402200000000001a20000000800288000000000600818000045002203000008201c40600000110388100000000200800000030509203
  | 13 => 0xa824406000010502880c00002000110000000524c1203000006a80c406000010802880000000aa0910180000420402030000080814406000010001880c0000122031020000005880200000008481c406000008101880c00000820310180000050062030000086814400000008503880c000021082101800001000a203000006a824406000004004880c00002284010000000311002000000062a10406000010402880c000000002880000000008d100000008001c406000008103880c000000002882000001040e203
  | 14 => 0x86a10406000010d00880000001aa011000000052105203000006201c4080000105048800000002a03101800001540a200000008681440600000c110080c000020a05100000005210120300000a421a406000010904880c00000800110180000421002030000084082406000008504880c0000182821018000015402200000004a024400000010400880c00002000510180000424062030000020814406000010004880c000010a0310180000405082030000040824406000004104880c000018a011018000043412200
  | 15 => 0x20440c0000000050818000000109103000000010a206000000042040c00001828010180000304812030000060882406000010000880c0000102011018000010402203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x80412130902022010803c020e008341806058280407048140808038040c050200c0401
  | 5, 1 => 0x3078021d0e00436090d02402050c83022010c01402010b85802070a8040c14028480c06
  | 5, 2 => 0x88002010f824280b090043a1d
  | 6, 0 => 0x198c8623001820142c178b810290e8b4582b150a40c28138981013128901023110841601
  | 6, 1 => 0x1f11c8c45220848642209007e3e008f4160a1e0ec023a030e40238050dc6c350900c6801
  | 6, 2 => 0x2c15cac552a14ca4510494002011293c8601030d49c3726804142d0404c984b250f09248
  | 6, 3 => 0x2c19ccc250e9948e0832124c66230980be59218dc865e2e804101009100025c0216cb459
  | 6, 4 => 0x389c0824d0a810106f3719cda6c350480252359009c0110188d440009a44c01081a0104d
  | 6, 5 => 0x41e4102500840f077009d89e5f081d402080f1d0cc73169c8021e031484a0b0c8046a25
  | 6, 6 => 0x982106250c151042e409a50025331fc680a3f060e07d330b0f8393d8a0203a04100827a
  | 6, 7 => 0x2c84c108a20224ec4a20914c05b21150025503004028843a147e47330050c40429504a84
  | 6, 8 => 0x31a506676018492635278851092078946e911b240ec8447a387c03330051a8c0f0291608
  | 6, 9 => 0x9998a81c128d4ac9b042681013170040699008f826981f1552e2b02a586295009540225
  | 6, 10 => 0x51a68c601232889ea15022d3e0f040044a3e36278629d26a145c0805270b20100a08800e
  | 6, 11 => 0x190c0a4450a0b950034900536220e9f010a70402c90a6040f008591f294085500a906808
  | 6, 12 => 0xc8a47c08550055c6f5690cb6040098802ac04011563c0f1c15469548043c2110894cc12
  | 6, 13 => 0x4d2dcc6012c9980c401082802405b0296a6a3fad09eb35902962b0190b8061100abc7863
  | 6, 14 => 0x5f094e24d198241001040b002045c2f57808042ec80ba04254a46912a387cb9290cc4ab8
  | 6, 15 => 0x62955886a1b025860117894020a6106982a5601200279009e92008042fc0c6600a092a1d
  | 6, 16 => 0x91a45c8b0493c020e389005cc964004907a530940266348b80237279298e80538dd8c42
  | 6, 17 => 0x3114f837009007c4000b38366a00b340ccc0932c10690e8945e40651d4cc083e820100a
  | 6, 18 => 0x4a8913c085a02daac74e9d1a87d2a34c5cd23113c0c420c84080d10099810636833c021e
  | 6, 19 => 0x8a1c10bd2a0044a121baf83ab304020142d0c36128d71280402600881812d6058b9a454
  | 6, 20 => 0x32081401008dc8e0100b1cf8522c93caa373f998b279070209a36090403a6e00805a845
  | 6, 21 => 0x401062010326802101e37176010419810b501b51b6042c8a528da27a0d7a196c9a89a25
  | 6, 22 => 0x2a3509a6f639c128252a25410016fb64f0253498c1025441c1bc48052ace08812b749e18
  | 6, 23 => 0x33a5d04a73821cce572065c6122004cece245b849a1a12aac1059053444a4a700414801
  | 6, 24 => 0xe879143a0084d9aed723b1d6cc0099802e104018065a63ba8701926ac91637470f80c77
  | 6, 25 => 0x52134feef6dac8d2e31781904562c80c244114848c6b8699f0025f382088e3838805dc25
  | 6, 26 => 0x19095e4010e04c025c6d1f052405f3c4ceb804115623e073c0028b0913c100661018b20a
  | 6, 27 => 0x12805e82e160e884ab2c8789ada14804d4823fa68020a2c98d04b8040c89e2f0f005e601
  | 6, 28 => 0x2a019cc330098ccc8326864d28226bdc609a48874a26626a7408f61f2515cf52ca50cc01
  | 6, 29 => 0x1f3edf40f030dcfa8e3e0c0689d7cab02035050104a4a4411d9a767c1c55695009200c37
  | 6, 30 => 0xc9005211008104c401f004c08b3f9a40680331043a81331f80252273f0b20800820fc06
  | 6, 31 => 0x1d005fa086a82016d224150ec663d3c8027b181002c663f90d484d03198261023004c263
  | 6, 32 => 0x19fccc7a2caa03cc1031dcccaf27afd44cb04118d24d14b20085a0c93c0c0866bf82408
  | 6, 33 => 0x5198d4010415820291f2a810cd1e9989e01009fcd41d3310cd4f22a964b2ac00820f8e9
  | 6, 34 => 0x103fdbe2f24094105b040946a6604004b239349a84a7004065ccf5008c802011893d56e0
  | 6, 35 => 0x4100d140a3510180088016c9cb8618100659091c40213018fd2c191c094cc9203095041e
  | 6, 36 => 0x22900823e2007a0408730f85ec10084490254a1144abf6d250243c12c040288552958c6d
  | 6, 37 => 0x3880c26010080556082380514192c80c701e1e3104504091c824d433368169681a6c7003
  | 6, 38 => 0x402820af3e3c89c251290c201e09820dc303f9f04a2e021b20a8b542c482034f384103a
  | 6, 39 => 0x3e37d0e034a0648a0114918023704420d054008ba0e66694187cee1d0dc7440670059615
  | 6, 40 => 0x34347c1a00804cc3386384960a8581010561f004c65b3f8ac030a849d1b0631e02010b2
  | 6, 41 => 0x43698c66751a500192030d8e13259361e0105020243200bf06b0e401a40629339005203
  | 6, 42 => 0x382addc7c31934d8010331c10136e8da1c23389a814dc620d4ff103b0f05c08311981480
  | 6, 43 => 0x39004102900c3c80694000486691f00c3c8400a9cfc013e16c2c4f5000411120937a2213
  | 6, 44 => 0x1b97e2859440e8ac08333504e0123028e81389828100a020a44c8a2687d285b4013c1311
  | 6, 45 => 0x40f8b26c1b4616201178222e5c4c13c3c3d8b13de81e040200803750383a2e0e8062a25
  | 6, 46 => 0x818c4491f268f41e081c0146704164206600b6e340a299f1866e0e80408048ca1c7087
  | 6, 47 => 0x3104e23e734757cf3008c0786901c7068de0c9bccc0800a9ca81d1282a36181b8b04a95
  | 6, 48 => 0x3b0b84a761b9984b0e228789cf43d100140890874aa019047c111e333d95608440983229
  | 6, 49 => 0x268e9f0d291238323701b1c7c0a008653646910043c821904d1e082a0741001040940221
  | 6, 50 => 0x200144a400416c1e8700820260104018c85b0992872886586570e81d9344ae14a0b89c3b
  | 6, 51 => 0x42c85a3e008dd5c5405020ccd22f8903c019248c16b802274c40104005024700820ccc7
  | 6, 52 => 0x874be34381f2505b0c81003273349a4a881f14d2001400216240059fca80110a205235
  | 6, 53 => 0x268197068331f500760ec6d061e239c0032978acccc550081d54663fbc00c7b042696479
  | 6, 54 => 0x1d2223ecf2cb086e257e020c404030a44a74718d8c0213884cb8105a1780c600813c0cf6
  | 6, 55 => 0x4096e126126a20d40e0f09654530081810ee3e108640626029164104088504a00838aa31
  | 6, 56 => 0x5600c16a795908020a3a934c241270911c3661274020e042e1907f2841486d420225c601
  | 6, 57 => 0x260c8ee0e6f09650d1279f9049b041c43ab505095ba80332c4b208801a46cf5009021401
  | 6, 58 => 0x900e91c06050f81408041282608090dc1024098f4cc4e691807c092c97d3a0800aa8ba4f
  | 6, 59 => 0x129525a40091bd36353fcb04a0300a5002034b020e066030208a9410b287c12168b49e3a
  | 6, 60 => 0x748065e881c1f8100a0813dcc302d9d9a21d211d002c11faac76185f8b44b2e190f824b8
  | 6, 61 => 0xea5410b8128e00233030046e550099a364d052455c6633011503f5c92260a7008040c32
  | 6, 62 => 0x2681a2e25092c44a3e302682e604310480e3098283a7d00821045900a3d1c9b009d5fe76
  | 6, 63 => 0x23210800114af94e2d8d921400834378fe379932cd865204c5ba243983c4a091c8a5b89d
  | 6, 64 => 0x2b004020a3f804020b09120741e12ccccc4544050a8390307870a4128047c6b89888b412
  | 6, 65 => 0x228c86323490432c8592209a37339c5880621151920162a500213129386e1e551656b34
  | 6, 66 => 0x300c1435201826e08228dc70439b4b9548a0dcd4c6814dcb59a4180164810643934d461
  | 6, 67 => 0x9667401200dc4a2b00915106100848b2ad318043c409c95116083313d29380f29c1042
  | 6, 68 => 0x331d8123635210103353c7810018fab4104f1a00494a3209000218008644a010b35e2663
  | 6, 69 => 0x71154823400af0903e440c8c2014a02820292799814a4750f402980513dcc4e058952a61
  | 6, 70 => 0x1722cd87e4c37c6a719d99930669c004020147004cc942a00c631b0c3e8d24e1a8041010
  | 6, 71 => 0x26820530e4e3ad8e037d2207c69008f80cd5240f8b259042ac101d041fcb2081a2901488
  | 6, 72 => 0xc1644a321b8d4e8620887470819bb713cdc051000c6c21165a2cd1280c7e87320396ece
  | 6, 73 => 0x3b844101300bb482881d004ccd1050ec94189602a082905100f83f0800d54417a08406c7
  | 6, 74 => 0x730c8b2012696596e910cf8267b9eaa024793301900011a80556418d936783f2b820c629
  | 6, 75 => 0x1799882a76eb928210a0385e4084a384b33f278050090349c09eb14535008012d10db429
  | 6, 76 => 0xf3b49416240c06225170dc021d2000d784d38a9024692010402084116ccc466f16556e4
  | 6, 77 => 0x1a8f8d8574d19a3e0123040864d5584824190480478d50c0f904320200410d4771f06e0a
  | 6, 78 => 0x129d4061e2a120ff280900402671a984022505006843511164323d3d0404a8ba09581025
  | 6, 79 => 0x1a820201d2684c4cec14a20325b1ba1e24030411cec2d08020100633148a4943b0c860c4
  | 6, 80 => 0x332d4033e080e9e60601a6cd4d4202215c6a1f0d4365b2a07822661238c020804020cacd
  | 6, 81 => 0x33164b2880325002133180c9a760502686080418d4e01018f4020a6d004d64604020d4d2
  | 6, 82 => 0x6a020cc0803100d4453739a203e360fc7c0304aac801e558cdb8bb1b2206c011713c8208
  | 6, 83 => 0x8fa51ee57020642c0300a389a087f13c02132c9d4a82e592a92a986cbe052a4551343a01
  | 6, 84 => 0xa291cc60304005c69b240b68841640c81c01408e43a0100c10f41234998f46a2784c0c19
  | 6, 85 => 0x64aa9de084a22966b239040d27407390100b268c87c694a198fee171820b608380d84a13
  | 6, 86 => 0x671a9e412268c870016381956a4268dc2c4600804b60600998a8ed1a82074da090045225
  | 6, 87 => 0x732ac52312000e1e9e178192c08022510e96020404b4696040de031090014e6108c99a25
  | 6, 88 => 0xa6c7c45899f0203e3c8180348228d4101d35101af476f264020110a2dba06008398e06
  | 6, 89 => 0x1ba5562aa148d002043702222320980c3a90471b134662002156ae0f0049f25850201c63
  | 6, 90 => 0x2a164c4720eb98021e5c5105601a48d93b0e0c23ccc080420c807f00819641087074cce1
  | 6, 91 => 0x98043c67032ac083d0ca2c0230180209e602a199c24300b7cb208070943a016a1d8207c
  | 6, 92 => 0x9b69fc2500a9964452a1a402d530804cc4b00900b801491000c0604135dc47080a43272
  | 6, 93 => 0x76c70cc4d20185621009262240100964f461090049e210f019900800bb90f4a3a0b8b64f
  | 6, 94 => 0x3187402735a169548600ac42606080590001009f44a6a6e12954180b804cc4f209f4e0cd
  | 6, 95 => 0x4229c7c259828128a7099fda40136150802f4a2c97c8e3a08802063e209e459081483a66
  | 6, 96 => 0x11a69363e34874029690354fe776a09486480326cb44d4095c22036d135ca55018940808
  | 6, 97 => 0x2a3e09b1b04005f66230028260312879c83f0f0f89e150a840d41e7084824060d020c43e
  | 6, 98 => 0xc8c030080089ca8de041a4c445380b002016e8187a030080480cb128d5ac52440e9a441
  | 6, 99 => 0xec7c0112a7406475882802191080424210331c9e83
  | 7, 0 => 0x98556a836020208083a754ea55109004f63d2680c1150a7d3a614da6010b94b0400da436
  | 7, 1 => 0xad0200359218046c068e998031b39bb8b95763c6d07582e022aee30420c686d539646d56
  | 7, 2 => 0x1b0dac606b1156c2906385ac15f8db1ebcf6abd55555d63806603d01d646d3000d72b67b
  | 7, 3 => 0xb38f6c436a70d8c406a6154f6032010128f421006604a3d806cc0804220da301b252cb64
  | 7, 4 => 0x2c804b2662a1104b50b419ad3554d956b00163d96b203985a1f659afbec02062aa5c8165
  | 7, 5 => 0x2dda24c4002495d13036c6c203bac05ad76400812ca228a591211b01c6ed5643699ac4c7
  | 7, 6 => 0x3699aae060180edf6e00bec027bacdb402e3ac0186d6c045a806c701840da01915b0b27b
  | 7, 7 => 0xb429c081611022bc36095c080062e58eca1600d402550334a58e043358ae008638f46d55
  | 7, 8 => 0x257ae4400b274b80300d88cc6600cc0806600892c4010448c026605a769f7184c6cb95b
  | 7, 9 => 0x4ed7d488338058b201b29b6e7632010003622c8200c3db100c0201b681024163d9ec0266
  | 7, 10 => 0x3dd3eeac73dd76363214dd04404021ec80221480c116fac9a8484e2531cbefbb31c2e012
  | 7, 11 => 0xbc8118f78008d8da031b172e177418caaa6daadd8dc122c90c02f16381ab0063642406f0
  | 7, 12 => 0x2cde98e069731ed60184a0ccd3036806d61298556b43d2e084e35d2d00ed6222cbec1163
  | 7, 13 => 0x26820026dbe5d2f601980202ccf2c998086d2a198da0109b1ec5646399ac8407d9300d6a
  | 7, 14 => 0xb1022f5584a0587a362020eeb58369980375041980c122c936b02200cc0cd7d04544cd30
  | 7, 15 => 0xa70187a083355ef4c711564b3744831df75da5dd2b43d4190c077e2ca0e972a0080c447b
  | 7, 16 => 0x1982a55f00822ab7faa9d8ccc7205cc240802175f67b36848021602004b2fbabd381019
  | 7, 17 => 0xb2bec11622cb1eb5304a546147b921b58e59a6556b2257dde0f67bb5cc2ce060180d2150
  | 7, 18 => 0xa78b2b31ba8172a0aa63da1e4c7331ee9c067dc6ed0402001299301b0046d5904198b206
  | 7, 19 => 0x28426b216200f402402a59c063db2b1d0659b41007b6384dd700366a574b60820576b955
  | 7, 20 => 0x20022ae103ab1c03822e31c0370aa9729d7da69ec7401035641004ace04815e1b18c0968
  | 7, 21 => 0x2060c80082c812de66115aaae402c8040212080f6ae40a6cc2134c2e482b109043484555
  | 7, 22 => 0x8dd32ff0902060cc66018a46c16b25bcda3d3d9669d7a1b01ab0663831e1d847d8f6aa01
  | 7, 23 => 0x68822605955a42c616041b411300b018b2d1bad306c426397044d12e55409091ed5c2c10
  | 7, 24 => 0x3720c60121131cf60104242b3591e820da6c114c0db57ac822b6031e9995440638102c36
  | 7, 25 => 0x41dd4a8080361e27580920eab302017084010231da38684966bb8509022ab7a045458efc
  | 7, 26 => 0xa8d6034597fd658e6d6382106591ed76ca014a972af5f63806a35503240cd5d19e20107b
  | 7, 27 => 0xae8046c663300c660433628b9300199ad78933560036caecc00812b5da05957018cc0c62
  | 7, 28 => 0xa684c02404aa5ece4e4a022e92004591f60819c26b2664d04aa2064a8886d8b12d407b55
  | 7, 29 => 0x408a365924594074d334c0cc6d331b5600401966d4130931cec087dd380c663d81920e3
  | 7, 30 => 0x1e90010221b5a148598d972b0fb01812a1582ca0c1022b2964096bc65c2d05c03556ab51
  | 7, 31 => 0x192002013d84ace59638da68129c13c865c330594866385ec6d64240f40613bd812b008
  | 7, 32 => 0x45a02c362e5f4445c330054965b7da6ac48a731c0d13112707b51110129e3d03005467b
  | 7, 33 => 0x8321ebe2e638058e3620225068a00822db620300cb98e00964118d1b0069c480080cb808
  | 7, 34 => 0x2c80eca362c8f236662e172b436b9dbeac5c84cc03acd0931eaac7033ee98591b5eab04a
  | 7, 35 => 0xabce6c8c741804c612849158e06040f6be06331169aaeaf2b44466b43ec023d04007218f
  | 7, 36 => 0x201715459acdf4026d0455eb8010b566b208081004401985541001008a4b35a204c26006
  | 7, 37 => 0x18f48025ac19802161e8d18f582056008039dd5c24087ddd00266ac80c6d742a018814b
  | 7, 38 => 0x981716aeeab810b365690040240058f722082031c02010200410598dd947b5863deaaafb
  | 7, 39 => 0x41658e0463998ccfb04022a55f41936cb7f2280cb2b51b20d0608040d8075ea6da2c765
  | 7, 40 => 0x8dd97240820100b8011b04802b51102324082c9004b511b0881109ad18aac3d0b3ec0c06
  | 7, 41 => 0x53d758e8b7d878db6801900114daf166d00863970cc6a2e5ac0204a7596fa017d810095f
  | 7, 42 => 0xaf820b358008bec2661b576beababd600c018496408c72cd461c011e998db4f020d9a869
  | 7, 43 => 0x2cdf516fba69652036042410612ae810b83d0422c0201a6820cd6aae888445448320037d
  | 7, 44 => 0xac965066611020c436a8b1eb0904831cb3681ea9c0201040598f6f203726008b7d95f66d
  | 7, 45 => 0x3338c5d5e3680658080b5749e40c98186c48638a00c366380e1208018db2406aadd10709
  | 7, 46 => 0xab021084a0300e6066335880d31a8d640d300b5747a0808588b95c27b55c5562cbed8e6d
  | 7, 47 => 0x34240616abd54f640091b42d584831c3a592e048b955091141003ac888cd95ca0d8cc22
  | 7, 48 => 0x62d44a953030d8b35563964da36a74c0035da63686d562a4240259848180266a60d81174
  | 7, 49 => 0x1dad14f200b1c060400971c201b84fcb9651b3682416ac562be032024044c72ca0d8e66
  | 7, 50 => 0x1e80eaac72ce440c086d0200c36272ae12292c964251b094c1c9636d010245c1b0068016
  | 7, 51 => 0x200102cc763d5eab962cb1c1174b55cc6c832005920014131cccabba1988003045386c82
  | 7, 52 => 0x12b1edf0948006a3682019ab0ab1b5e8034e33102f65c7dd5ea240981669d553358810ab
  | 7, 53 => 0x2e1645969ae966c9972025ccc01ab094b2467d902364dba31c10030931ccd581b2248157
  | 7, 54 => 0x3301a13500188aa07b36818029009b9ccd4e84812b355110d80819419641185331712e06
  | 7, 55 => 0x2e590b957aa80cda834857d8e088d900100400891f640abd300808a888a9c08335463682
  | 7, 56 => 0x2cd380c45afd98105cb3de010662e0c18f5516d980808180d8249001d608162cc0180956
  | 7, 57 => 0x63becb2407db1cb85c01c26bb73ccd4458764806ebb0901d54b9782e168b36f008d8b34c
  | 7, 58 => 0xac8114d009b6ac1200d2c0236b104abc6696d7c6d5833548da06b2900b255ab0f41162
  | 7, 59 => 0x7dd5c060891049dc010213c74220405a4509330d8f74e025bcda6d2e1fccd5d203ed20d2
  | 7, 60 => 0x331c4a1220170b8eecd20c10361157445560231e123da7ae0f7741f010800633006aa08
  | 7, 61 => 0x25c40cfb09648b843419647a972581a98362c848020477012a25933022e95db31ec0967
  | 7, 62 => 0x892be2c030f6999c0b01006162e27410082ce6ea8903331c115d0351521550308ac459
  | 7, 63 => 0x3316520fb01a406c1eb1020b86a45102a3633519aa37503566c803355a8060400d34b216
  | 7, 64 => 0x4180ec801cf00402901b164f44004426de04abd498ec700810cc59ceaa8db50111980c4e
  | 7, 65 => 0xb6a2890083e8d8020400b1ccd98d088881a0b51000201368d8106600d600208cf9026a01
  | 7, 66 => 0x3d8108059b597010fbb819aac121b058f66d63b1ec6403680515512cd7c2c6d026892040
  | 7, 67 => 0xaf00c26362031480013318d8f68b419ae80409102d6400b1caac01035482c011b568cd73
  | 7, 68 => 0x1ebec6c90b45573066410480d4e1e804b38536bec106d3346d074fb1504da7ba78f7467b
  | 7, 69 => 0x3164066d1099aac031b334e5a563b1f49251ed38815dba806b65920558b8590300c1001
  | 7, 70 => 0x40040304025558e7f1093da2162cb1c6d2200901f6547da402da663a42d801ae8498f74
  | 7, 71 => 0x3020060609084f60802004105c0084a604f111710640040234e40045c6be36415e00296
  | 7, 72 => 0x1d347a013355521742e544025cba8202cc763c6c7a36335306c3d330a4cc952cd68b208
  | 7, 73 => 0x381001008009000c031b1a52001acd5640042c804cd63041724178008dad406ad1b40616
  | 7, 74 => 0x356a6008d49ecd4252e0f4b330873e4f6fb12dbcb2124804a1c08638dad466d41000979
  | 7, 75 => 0xb5d3c6d593b0104555018f54a4000d558e08abd4da2361153410082031c816900a0d6266
  | 7, 76 => 0x3dd95f6047db1c10360331e9c040096c075504574cd662cc6cb23036d62606d110044454
  | 7, 77 => 0x2d97101783db1c02c798010b20821018b666ac6aad0cc2001872592c8947008044c2df7e
  | 7, 78 => 0x820da472dd76ae59b98f5574d2e020101eb1554b8662d166614daf5740c57035573059
  | 7, 79 => 0x200058e66008048025035900201d5d4696013d9eebe019119806127dd40da438d900031b
  | 7, 80 => 0x8180c04008f58e011ea406c4002011a8060900cb259293eef4222c858cc031b0050640
  | 7, 81 => 0x1888b392319b2ba590b53806010418e7c083700445622e00cd8121155c6c0833552c459
  | 7, 82 => 0x41b04568350f5a84001bec6c6d331b4076504170cd7a1e821f6404861f596a2e57e6001
  | 7, 83 => 0xcc0254d1b3ec0c08ac022fe2c35556aa5cbc8112e6e202912130019704483a8662fc16
  | 7, 84 => 0x1e9735c019056010837d8f5e5ada6066af3000d76b0597db1ed4ca04010b90904102ea90
  | 7, 85 => 0x1b0210709202400c080099aaa400922aa57dad088f622044c0031b04166603d63bec0606
  | 7, 86 => 0x1e998f6d27d8887a6d2e3ec06fb00bee98360401006232a3ec10662a9eef440b78dae768
  | 7, 87 => 0xb56637b04801a3801040f4b20134a00b9521b5d4807bae9a6e95204004f7afa657c8170
  | 7, 88 => 0x2020c27b17f58cf76d09006ca012a80410830401ac91bb9d34cc4db41ec074e00806ca36
  | 7, 89 => 0x182367653309402221b010da12aab480236abd4c11b2031ec02d20b09f0afb20020f63d
  | 7, 90 => 0x331006d7063c6d8e59da1658f5000900b3501080d8ec700902ae04b42400666b25fd2090
  | 7, 91 => 0x2055c7a9000972ab526399aab53044c36c161258c079ba7006d4160b276b109ae9000db5
  | 7, 92 => 0xbd902f5b7b582808019018d203b1a006367b1158c444063820cc0841d75b67b0519a9b1b
  | 7, 93 => 0xaa902b03698021066d41c3aaf748dbd5a408b78586d55aad398e5c98588744900d900659
  | 7, 94 => 0xbf58844033dd8c10c7848d07afb04004b270639640c36020847b30ab99aad5e04556b036
  | 7, 95 => 0xaad32be08a75c46c0136900033000da424061ed3a60c7b8858c42200cc07b4e0200c0330
  | 7, 96 => 0x919808018481b303d091980204b4022b00471beeba01cc00cf63600d95c6016385b7121
  | 7, 97 => 0xb50491c252e46cbe90b4170100836ee875b91b18880ed2e5bc7a123691481512c8200237
  | 7, 98 => 0x1b0068d650084ab0030417244191b5a2b15d00969f66663866894dac57921653dd918e04
  | 7, 99 => 0x3171216420138da191100c08a7271000859a619aa06db6cc379bb205a29a2253c6d8f57
  | 7, 100 => 0x1ec6d060453dc0b20601c3809683300df6e3acd747a04de88aaa7cb2811f608009a8076f
  | 7, 101 => 0xac172124ac90202cc7330229e082cde86c08aed602c01b1018105ca712802032e198e404
  | 7, 102 => 0xb112845be0b170020301c2698661b5cda804201642d5109240cd30be900807bab900028d
  | 7, 103 => 0x91ec6cc7008200909aecc382081b0058fc00358845a500b1c81703301803753b0047bbf
  | 7, 104 => 0xb1c084d1ae5accc3db7822e8c720018020898576b022ac18c8130acdad8f4cac822bb57
  | 7, 105 => 0xacdd40c013b0da6157008208006045eb864036cc0ec22335d00dc21e822d130ac01260c7
  | 7, 106 => 0x49902b459aadaca8fbb42481001e25d26003afd947b7459dad2001a7004815900a221208
  | 7, 107 => 0xb5888f9591b14811c6e2d652a36ab99ab001a6198021eabd74b2332e596cb6dac31c2d5d
  | 7, 108 => 0xb166d130a8848080402172134da7198cc71032681130a655006d24cb641163024c0cd51
  | 7, 109 => 0x8480d2a7b09100cc08a8d9466087d966d16f01b1c2d53ab00c02ee2cd96ba010202a3604
  | 7, 110 => 0xaa1b6be04009018f5502550cd573b83d8e08071700883203ec244012f1f316834972a16b
  | 7, 111 => 0x1b020245c045758ec7b0888b2fb0200420fb245f4b8a6b8018b2010900c2ca4418d905ba
  | 7, 112 => 0xa75884368e4c25554ce44c00c40332a810ab335650692112d4b2013d9029836a69704509
  | 7, 113 => 0x1b0d8da32b44dc6ccc1b021f757b8021f66600dbdf768419718e223680eb29700805d206
  | 7, 114 => 0x33eea162a7004240100b8cb23d022500216abd3810080331dcc080346c02012f0881109
  | 7, 115 => 0xbd5eaa25cba8e46c593dd3ad56336d7534835b99920a8af0dacc082c8886c06183ec02c7
  | 7, 116 => 0x90f40c047d914b208af058026d025d26076beaead8063685b94c72c8229e01269673004
  | 7, 117 => 0xa8db6ca3600b1e995b009b58e0804574b243ad80c0259030183a4804684b8c72cd880957
  | 7, 118 => 0x3058ccc71b59ea35d419989c665a84a9c6d2e56490c709d55e52204022d46d368046dcb
  | 7, 119 => 0x190010b9008229c483302008593d8b236080215402902400c1750201ec0608018233758
  | 7, 120 => 0x2cb1eb21936820cc66a787aae40acd38b36884d56e158044c08048a8858025c041b79836
  | 7, 121 => 0x2c8a4035e00de4cd592e1b46f64020200866040107a0a45818091b2cd329c3d0f56abac7
  | 7, 122 => 0x7d8587a06a64240cc40f559060133336aa5c3517080908d806f57e11012f34d200580d81
  | 7, 123 => 0x3058b971681644509a833c03cda8170dc06034240201669b4021600d68d2080a8190690
  | 7, 124 => 0x63972fc12120f46ccda75ea3601a89739e59e700d3b4d84810f70045d546d5f021995573
  | 7, 125 => 0x1b004cd74b59732608025900201008182cd8455bc0959639646c063b5f920d61b820cc40
  | 7, 126 => 0x2cf41f45c2cbeccc3d3331eb25c330dccd74190f4035900bee98360099807572e5382556
  | 7, 127 => 0x2c901b909af005075a368040d67ba4c2d690aebedf64101dd00c90b6588083daedd0cd51
  | 7, 128 => 0x2350451b037440266638102401330d88b5730a4007090b1ee36042c9008008043687b51
  | 7, 129 => 0x111718f4da8888114d0931fa7641ef49566da6252af4e4820e601633100f8d4a7566c789
  | 7, 130 => 0x205bc4401ba022ae362cd8880abb43d48151ea6146cda09579c154095b6aa0300d8d8e01
  | 7, 131 => 0x63c6d5608aad3eab7f01b0106828d822ae0155d66af59a800699501b618071b77101f640
  | 7, 132 => 0x36d306d563690240e104121563e8dd7d2001040480216ab8786d1bb6820d3672e531557f
  | 7, 133 => 0x4188acb55ab31ed8222e1b7ab0eb40042d5d41d60cc4000d540d1b20010115072088b240
  | 7, 134 => 0xafd7c034fb51018e54a6089f7741b15009787d8d4cd91b101ad066ab3eeb3634f0206c01
  | 7, 135 => 0x805f6124446eae0a205882cefb5804cc9044088080aeb00e9c01030fc2556018888001
  | 7, 136 => 0x2e31cf60141d3ab6369ec6c085c75dc1f75602011f6122cdd06d3004004606d0b0a40d7d
  | 7, 137 => 0xaf00402011b1b58e08b2bec0801008d98e16793eebb75020201045c480c08ee041700cf2
  | 7, 138 => 0xdd0b35902100da06ac31c065948005d8f20b3ec82012e55ad0082100c446d688d80690
  | 7, 139 => 0x63a406e04a82401036768196a222c8106c40288186ec7638d8db6c481b49b4f1788ab208
  | 7, 140 => 0x23eccc3d2c8f424338ddc0b843200f51d4eaf56002081b1988004040dae0c72c9729843
  | 7, 141 => 0x3353a98042b00698c74b8f559d7a7998b2082181a9cc71e900cc123dde6c9554adaaae40
  | 7, 142 => 0x41820b8590400cd483ace480801330112004af9008440030d907671e821f74e200040204
  | 7, 143 => 0x9172fc6d008202d62330c806fb1e8218e01a75606406945306c08b1562dec73319c0890
  | 7, 144 => 0x2ccb8b35f04170096311006ba66524c002903316403523d9eed60336b1c0859200203c01
  | 7, 145 => 0x8d821f67bb7bdc10081e8204435040e82004455cc063648120b957b9812a3553d8207ac7
  | 7, 146 => 0x20022bd1b1b566995e201715e083d2fc06400446df74cab0daaf5aa7f62c94c2e1646c06
  | 7, 147 => 0x190cb2d4031006c5c560e810032d972ba5c1ed74b85c2e24008590905abac1acd60b401
  | 7, 148 => 0x4102bd1b2c812d54d35048b890638586d7100805a46a035a006590b0d84356aac2403d9
  | 7, 149 => 0x71c6cda59ab8129c16ac222a6bda6d94060102596af6220088b26d33006c75d02172af4d
  | 7, 150 => 0xb5007b60363972c8010b004075a1e8207a122976ab522b85bc0c12acd4ed191aa0d91001
  | 7, 151 => 0xba5318659ee00d063da60d8f76bac562ff6f2c9b4800448555200304102e85ca9d658f75
  | 7, 152 => 0xafc6c6c9801a9801ad46d2e1680848f636a68d98c04b09b4026d02020b206a7595071b
  | 7, 153 => 0xaaa40083e019b520832025e9a0300d32aa96043040c22a8964dd4c09820f77500ad40201
  | 7, 154 => 0x458aad642c96c1151480da1c4063b1c1001ae9b4e50e2a8130a042a1142ddd3525ce25c
  | 7, 155 => 0x11004e43d200887b6b7d81236080090002fb00804e406205608059b98f59a59638046d57
  | 7, 156 => 0x4820c7b7b111a444080377c6d6f035381072a71ec10062a242a20136b8e9a8b2a023bd52
  | 7, 157 => 0xd906d0741903c166ab240115bbc16d063d2008ade832c805a636d2d8c6c0648020cc90
  | 7, 158 => 0xa8818b2010b53a1a661946c0cc736b1c103200d60b83603022c47b63c23c25cab5d12130
  | 7, 159 => 0x980909c6c1a648064077006ba36ac31e187b112513a010516402081ed60da662e5d01130
  | 7, 160 => 0x112430e011ed4e9c12009a8b8122980c6c1202558cd4ef122cdd0f095c48193330200894
  | 7, 161 => 0x8db3130750da600604198b8832e0d98f5500a42d6227d88ae96204088106d368887a40
  | 7, 162 => 0x416aaf111b538b2c73310007091b171f6f9040218e012e4c2c8c7aed580c086d586365c
  | 7, 163 => 0x99872047da406e880b012d06da9100b2069855d5601b2900b21233004b422b88200866
  | 7, 164 => 0xf22418e5900970020300c82c4660931fc753848d810fb38005f76820058025900804f71f
  | 7, 165 => 0x3d80406403d819f6760b537316b368208012045740d1b2e05a9c907d820806618170cc43
  | 7, 166 => 0x1b2a8b364f2901f7684b8da288e41966ba081d0a41153b28f4440400972d636369eeacab
  | 7, 167 => 0x2006e2f4ac1006c06a6198442233170daea33020c40841b1ed47bb6d5e9e5a0300c0240
  | 7, 168 => 0x1c62ae8200deabe2f0180c8130041707a5c639aaba59ab05abb5584bec7b56ae80df616
  | 7, 169 => 0x4c002402797007613520c2c22368b01001b15545859
  | 8, 0 => 0x36fa2db6db9964cc66b179c800800d38b2662cf9810660402236082c8201008b58201066
  | 8, 1 => 0x335c411302c822e208b8164b2087dd58106604022c74cb1820cd52f48582c66035b6a008
  | 8, 2 => 0x199810667dc6c10662c805f71b33164b26dac1b410592c8101175f5534b3ea2c964cd57
  | 8, 3 => 0xaa9641155a6820cc08110880c0804006fb5a36964b362af5541162ba99809681b5941059
  | 8, 4 => 0x416410660410c107b0458c7be904004da40020180d6b0199ad77a045e8cc2204566f406
  | 8, 5 => 0x4164cc66009981066331edf659331b6de4048166f408f559c1008111998e66848d82c36
  | 8, 6 => 0x1b57eaa010458abe08b3d40100833022ce08112400d4f33568cd4f2e164111baf01a9f51
  | 8, 7 => 0x2c998cc0833004b20198020cd6b33022b00833088cc03f3998095f047a010661ef987a43
  | 8, 8 => 0x1b0481059bef9c1155f3820b35fb699ad4082cda1f60833596ea08418201066b8100cc40
  | 8, 9 => 0x2002010592c820cc08ac5aab15533166c49002020b359041998e081b004106604198b36f
  | 8, 10 => 0x335c4075d335c47b56849981066ab16521562c9b403523d818cc5ca95cccc5963d498f52
  | 8, 11 => 0x479df7512cd34b36f20534cc59334c0b36384820105c2c998115a2cd68b371331641008
  | 8, 12 => 0x33164cc082c9647a04045558e59330218e6604022bcfb04590da06485381012f50202408
  | 8, 13 => 0x63d7ccc363d964116d041ec105c009ecb806aa966b167b39641022111650659091641155
  | 8, 14 => 0x2c964cde8337a0816fa699ac608a7538cd5e04020cd5af419a9e080431fd25904164b36b
  | 8, 15 => 0xb8166e60333576a0662cbec106602198db500920ea066f520ccc592c80410592e04ad466
  | 8, 16 => 0xb38066008045c2600863967cd75330218f759831c6c36041641008480041066041ec1170
  | 8, 17 => 0xf98b96bb2d90cc08201648059b2da2ca0898020cc5903006aa082cde8cc66bd0881130
  | 8, 18 => 0x3564cd5721fa0b359aed646c66ae998cc08a73ee997db2020cc66045f4b25cbe972d001
  | 8, 19 => 0x41db41043330201083a79b6e0042c99811553302010080402010592c964da6df3820cc03
  | 8, 20 => 0x457abc662c998b266020218e081b574100133022b2598480ebe0833018cc082e5d41109
  | 8, 21 => 0x33164b81611242c62201820104004240115a04240106604021f763bed44b259a88201151
  | 8, 22 => 0xa6020cc662c820117a20198b203f4967d208ac822ba08f39eccc667d820da6da6823d408
  | 8, 23 => 0xb5822ac080455c0208b39984404a9198116fb15bc1155330200208a60484466a846c1157
  | 8, 24 => 0x1ebee9e7b335cc1066b9d381022f379ab45900806d5682c99ad40604166d408b8d78b866
  | 8, 25 => 0xaf820b208480d806592cd300c7b3319a989033020105904167d573f4535207b09164cc66
  | 8, 26 => 0x3319810590b5beea592ccc01059334c0cd30043ec10fbac4c2e0043300411573355e37e9
  | 8, 27 => 0x2aa3d0455410082c812c8083302011640419acf642c9ec1059
  | 9, 0 => 0x3302010082c99810662c820cc6633164b259
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 4 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 5 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 7 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 8 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 81 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 81 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1515 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 1504 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1515 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 (range_split z6_384 z6_400)) (range_split z6_416 (range_split z6_432 z6_448))) (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split z6_512 (range_split z6_528 z6_544)))) (range_split (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))) (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split z6_704 (range_split z6_720 z6_736)))))) (range_split (range_split (range_split (range_split (range_split z6_752 (range_split z6_768 z6_784)) (range_split z6_800 (range_split z6_816 z6_832))) (range_split (range_split z6_848 (range_split z6_864 z6_880)) (range_split z6_896 (range_split z6_912 z6_928)))) (range_split (range_split (range_split z6_944 (range_split z6_960 z6_976)) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 (range_split z6_1056 z6_1072)) (range_split z6_1088 (range_split z6_1104 z6_1120))))) (range_split (range_split (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split z6_1184 (range_split z6_1200 z6_1216))) (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312)))) (range_split (range_split (range_split z6_1328 (range_split z6_1344 z6_1360)) (range_split z6_1376 (range_split z6_1392 z6_1408))) (range_split (range_split z6_1424 (range_split z6_1440 z6_1456)) (range_split z6_1472 (range_split z6_1488 z6_1504)))))))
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
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2252 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 2240 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2252 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544)))))) (range_split (range_split (range_split (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672))) (range_split (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))))) (range_split (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232))) (range_split (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296)) (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 (range_split z7_1360 z7_1376))))) (range_split (range_split (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440)) (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 (range_split z7_1504 z7_1520)))) (range_split (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 (range_split z7_1648 z7_1664)))))) (range_split (range_split (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 (range_split z7_1792 z7_1808)))) (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872)) (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 (range_split z7_1936 z7_1952))))) (range_split (range_split (range_split (range_split z7_1968 z7_1984) (range_split z7_2000 z7_2016)) (range_split (range_split z7_2032 z7_2048) (range_split z7_2064 (range_split z7_2080 z7_2096)))) (range_split (range_split (range_split z7_2112 z7_2128) (range_split z7_2144 z7_2160)) (range_split (range_split z7_2176 z7_2192) (range_split z7_2208 (range_split z7_2224 z7_2240))))))))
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
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 560 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (14699974171556817578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [11, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128164__k11_aux

theorem PEqualNP.Outside.V_meta_128164__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699974171556817578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699974171556817578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128164__k11_aux.upper, PEqualNP.Outside.V_meta_128164__k11_aux.lower⟩
