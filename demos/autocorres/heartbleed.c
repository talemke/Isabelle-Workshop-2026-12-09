/*
 * The TLS heartbeat handler of OpenSSL, before and after the Heartbleed fix.
 * Simplified from tls1_process_heartbeat in ssl/t1_lib.c (OpenSSL 1.0.1f/g)
 * so that the seL4 C parser accepts it:
 *  - the record data is an array inside the record, not a pointer into rbuf;
 *    4096 bytes, because the parser's (32-bit ARM) model allows at most
 *    8191 array elements;
 *  - pointer walking (p++, n2s, s2n) is written as array indexing;
 *  - memcpy is an explicit loop;
 *  - the caller allocates the response buffer (OpenSSL: OPENSSL_malloc);
 *  - no msg_callback, no random padding, no handling of responses; the
 *    function returns the length of the response instead of sending it.
 *
 * Message layout: data[0] type, data[1..2] payload length (big endian),
 * data[3..] payload, then at least 16 bytes of padding.
 */

#define RECORD_BUFFER    4096  /* OpenSSL: SSL3_RT_MAX_PLAIN_LENGTH = 16384 */
#define TLS1_HB_REQUEST  1
#define TLS1_HB_RESPONSE 2

struct record {                         /* SSL3_RECORD                        */
  unsigned int length;                  /* number of bytes received           */
  unsigned char data[RECORD_BUFFER];    /* the received heartbeat message     */
};

struct ssl {                            /* SSL: s->s3->rrec becomes s->rrec   */
  struct record rrec;
};

unsigned int tls1_process_heartbeat(struct ssl *s, unsigned char *buffer)
{
  unsigned short hbtype;
  unsigned int payload, i;
  unsigned int padding = 16;                         /* minimum padding      */

  hbtype = s->rrec.data[0];                          /* hbtype = *p++;       */
  payload = ((unsigned int) s->rrec.data[1] << 8)    /* n2s(p, payload);     */
          | (unsigned int) s->rrec.data[2];          /* pl = p;  (= data+3)  */

  if (hbtype == TLS1_HB_REQUEST) {
    buffer[0] = TLS1_HB_RESPONSE;                    /* *bp++ = ...RESPONSE; */
    buffer[1] = (unsigned char) (payload >> 8);      /* s2n(payload, bp);    */
    buffer[2] = (unsigned char) payload;
    for (i = 0; i < payload; i++)                    /* memcpy(bp, pl,       */
      buffer[3 + i] = s->rrec.data[3 + i];           /*        payload);     */
    return 3 + payload + padding;                    /* ssl3_write_bytes(..) */
  }
  return 0;
}

unsigned int tls1_process_heartbeat2(struct ssl *s, unsigned char *buffer)
{
  unsigned short hbtype;
  unsigned int payload, i;
  unsigned int padding = 16;

  hbtype = s->rrec.data[0];
  payload = ((unsigned int) s->rrec.data[1] << 8)
          | (unsigned int) s->rrec.data[2];

  if (1 + 2 + payload + 16 > RECORD_BUFFER)
    return 0;

  if (hbtype == TLS1_HB_REQUEST) {
    buffer[0] = TLS1_HB_RESPONSE;
    buffer[1] = (unsigned char) (payload >> 8);
    buffer[2] = (unsigned char) payload;
    for (i = 0; i < payload; i++)
      buffer[3 + i] = s->rrec.data[3 + i];
    return 3 + payload + padding;
  }
  return 0;
}

unsigned int tls1_process_heartbeat_fixed(struct ssl *s, unsigned char *buffer)
{
  unsigned short hbtype;
  unsigned int payload, i;
  unsigned int padding = 16;                         /* minimum padding      */

  if (1 + 2 + 16 > s->rrec.length)                   /* NEW                  */
    return 0;
  hbtype = s->rrec.data[0];                          /* hbtype = *p++;       */
  payload = ((unsigned int) s->rrec.data[1] << 8)    /* n2s(p, payload);     */
          | (unsigned int) s->rrec.data[2];

  if (1 + 2 + payload + 16 > s->rrec.length)         /* NEW                  */
    return 0;

  if (hbtype == TLS1_HB_REQUEST) {
    buffer[0] = TLS1_HB_RESPONSE;                    /* *bp++ = ...RESPONSE; */
    buffer[1] = (unsigned char) (payload >> 8);      /* s2n(payload, bp);    */
    buffer[2] = (unsigned char) payload;
    for (i = 0; i < payload; i++)                    /* memcpy(bp, pl,       */
      buffer[3 + i] = s->rrec.data[3 + i];           /*        payload);     */
    return 3 + payload + padding;                    /* ssl3_write_bytes(..) */
  }
  return 0;
}
