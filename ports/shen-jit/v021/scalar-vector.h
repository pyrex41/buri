/* Included by jit.c only for SLJIT_CONFIG_RISCV_64. All vector values
   stay in their native frame homes. No C calls, heap references or RVV.
   R0..R4 are the emitter's scratch registers. */
#define LANE(v,i) SLJIT_MEM1(SLJIT_SP), (sljit_sw)VECTOR_HOMES + 16 * (sljit_sw)(v) + (i)

static void scalar_vector(Emit *e, const uint32_t *p)
{
    struct sljit_compiler *c = e->c;
    uint32_t op = p[0], d = p[1];
    if (op == OP_VEC_LOAD || op == OP_VEC_STORE) {
        Access access = raw_access[op];
        sljit_s32 at = emit_raw_access(e, p, access);
        sljit_emit_op2(c, SLJIT_ADD, R4, SLJIT_EXTRACT_REG(at), 0, SLJIT_EXTRACT_SECOND_REG(at), 0);
        for (int i = 0; i < 16; ++i) {
            if (access.store)
                sljit_emit_op1(c, SLJIT_MOV_U8, SLJIT_MEM1(SLJIT_R4), i, LANE(p[3], i));
            else
                sljit_emit_op1(c, SLJIT_MOV_U8, LANE(d, i), SLJIT_MEM1(SLJIT_R4), i);
        }
        return;
    }
    if (op == OP_VEC_SPLAT) {
        sljit_emit_op1(c, SLJIT_MOV, R0, WORD_OPERAND(e, p[2]));
        for (int i = 0; i < 16; ++i)
            sljit_emit_op1(c, SLJIT_MOV_U8, LANE(d, i), R0);
        return;
    }
    if (op == OP_VEC_MASK) {
        sljit_emit_op1(c, SLJIT_MOV, R2, IMM(0));
        for (int i = 15; i >= 0; --i) {
            sljit_emit_op1(c, SLJIT_MOV_U8, R0, LANE(p[2], i));
            sljit_emit_op2(c, SLJIT_LSHR, R0, R0, IMM(7));
            sljit_emit_op2(c, SLJIT_SHL, R2, R2, IMM(1));
            sljit_emit_op2(c, SLJIT_OR, R2, R2, R0);
        }
        sljit_emit_op1(c, SLJIT_MOV, RAW(e, d), R2);
        return;
    }
    if (op == OP_VEC_LOOKUP) {
        /* Read all indices and table values before committing the result.
           Invalid indices yield zero without an out-of-range load. */
        sljit_get_local_base(c, R4, VECTOR_HOMES + 16 * p[2]);
        for (int i = 0; i < 16; ++i) {
            sljit_emit_op1(c, SLJIT_MOV_U8, R1, LANE(p[3], i));
            sljit_emit_op1(c, SLJIT_MOV, R0, IMM(0));
            struct sljit_jump *skip = sljit_emit_cmp(c, SLJIT_GREATER_EQUAL, R1, IMM(16));
            sljit_emit_op1(c, SLJIT_MOV_U8, R0, SLJIT_MEM2(SLJIT_R4, SLJIT_R1), 0);
            sljit_set_label(skip, sljit_emit_label(c));
            sljit_emit_op1(c, SLJIT_MOV_U8, LANE(VECTOR_REGISTERS, i), R0);
        }
        for (int i = 0; i < 16; ++i)
            sljit_emit_op1(c, SLJIT_MOV_U8, LANE(d, i), LANE(VECTOR_REGISTERS, i));
        return;
    }
    unsigned shift = op == OP_VEC_SHR && (p[3] & OPERAND_CONST)
                         ? (unsigned)(fixval(*operand_cell(e, p[3])) & 7) : 0;
    for (int i = 0; i < 16; ++i) {
        sljit_emit_op1(c, SLJIT_MOV_U8, R0, LANE(p[2], i));
        if (op != OP_VEC_MOVE && op != OP_VEC_SHR)
            sljit_emit_op1(c, SLJIT_MOV_U8, R1, LANE(p[3], i));
        switch (op) {
        case OP_VEC_MOVE: break;
        case OP_VEC_SHR:
            if (shift) sljit_emit_op2(c, SLJIT_LSHR, R0, R0, IMM(shift));
            break;
        case OP_VEC_MIN: case OP_VEC_MAX: {
            struct sljit_jump *keep = sljit_emit_cmp(c, op == OP_VEC_MIN ? SLJIT_LESS : SLJIT_GREATER, R0, R1);
            sljit_emit_op1(c, SLJIT_MOV, R0, R1);
            sljit_set_label(keep, sljit_emit_label(c));
            break;
        }
        case OP_VEC_EQ:
            sljit_emit_op2u(c, SLJIT_SUB | SLJIT_SET_Z, R0, R1);
            sljit_emit_op_flags(c, SLJIT_MOV, R0, SLJIT_EQUAL);
            sljit_emit_op2(c, SLJIT_SUB, R0, IMM(0), R0);
            break;
        case OP_VEC_ANDNOT:
            sljit_emit_op2(c, SLJIT_XOR, R1, R1, IMM(255));
            sljit_emit_op2(c, SLJIT_AND, R0, R0, R1);
            break;
        case OP_VEC_AND: sljit_emit_op2(c, SLJIT_AND, R0, R0, R1); break;
        case OP_VEC_OR:  sljit_emit_op2(c, SLJIT_OR, R0, R0, R1); break;
        case OP_VEC_XOR: sljit_emit_op2(c, SLJIT_XOR, R0, R0, R1); break;
        case OP_VEC_ADD: sljit_emit_op2(c, SLJIT_ADD, R0, R0, R1); break;
        case OP_VEC_SUB: sljit_emit_op2(c, SLJIT_SUB, R0, R0, R1); break;
        default: abort();
        }
        /* A byte store implements modulo-256 arithmetic. */
        sljit_emit_op1(c, SLJIT_MOV_U8, LANE(d, i), R0);
    }
}
#undef LANE
